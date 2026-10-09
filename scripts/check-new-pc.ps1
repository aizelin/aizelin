# Diagnostic du nouveau PC : lecture seule, ne modifie rien.
# Usage : powershell -ExecutionPolicy Bypass -File scripts\check-new-pc.ps1

$cs  = Get-CimInstance Win32_ComputerSystem
$cpu = Get-CimInstance Win32_Processor | Select-Object -First 1
$os  = Get-CimInstance Win32_OperatingSystem

$ramGB   = [math]::Round($cs.TotalPhysicalMemory / 1GB, 1)
$threads = [int]$cpu.NumberOfLogicalProcessors

Write-Host "== Machine"
Write-Host ("  OS            : {0} (build {1})" -f $os.Caption, $os.BuildNumber)
Write-Host ("  CPU           : {0} ({1} coeurs, {2} threads)" -f $cpu.Name.Trim(), $cpu.NumberOfCores, $threads)
Write-Host ("  RAM           : {0} Go" -f $ramGB)
Write-Host ("  Virtualisation: firmware={0}, hyperviseur actif={1}" -f $cpu.VirtualizationFirmwareEnabled, $cs.HypervisorPresent)

function Get-MediaType($letter) {
  try { (Get-Partition -DriveLetter $letter -ErrorAction Stop | Get-Disk -ErrorAction Stop | Get-PhysicalDisk -ErrorAction Stop).MediaType } catch { 'inconnu' }
}

Write-Host "== Disques fixes (espace libre, type)"
$drives = @()
Get-CimInstance Win32_LogicalDisk -Filter "DriveType=3" | Where-Object { $_.Size -gt 1GB } | ForEach-Object {
  $letter = $_.DeviceID.TrimEnd(':')
  $media  = Get-MediaType $letter
  $free   = [math]::Round($_.FreeSpace / 1GB, 0)
  $drives += [pscustomobject]@{ Name = $letter; Free = $free; Media = $media }
  Write-Host ("  {0}:  {1,4} Go libres sur {2,4} Go  [{3}]  {4}" -f $letter, $free, [math]::Round($_.Size / 1GB), $media, $_.VolumeName)
}
# Meilleur disque = le plus de place parmi les SSD ; a defaut, parmi tous.
$ssd  = @($drives | Where-Object { $_.Media -eq 'SSD' })
$pool = if ($ssd.Count -gt 0) { $ssd } else { $drives }
$best = $pool | Sort-Object Free -Descending | Select-Object -First 1
$bestAny = $drives | Sort-Object Free -Descending | Select-Object -First 1

Write-Host "== Outils"
foreach ($c in 'git', 'python', 'node', 'wsl') {
  $r = Get-Command $c -ErrorAction SilentlyContinue
  if ($r) { Write-Host ("  {0,-8}: present ({1})" -f $c, $r.Source) } else { Write-Host ("  {0,-8}: absent" -f $c) }
}

$wslOk = $false
if (Get-Command wsl -ErrorAction SilentlyContinue) {
  try { & wsl.exe --status *> $null; $wslOk = ($LASTEXITCODE -eq 0) } catch { $wslOk = $false }
}
if ($wslOk) { Write-Host "  WSL     : installe (voir wsl -l -v)" } else { Write-Host "  WSL     : non installe -> docs/setup-wsl.md, etape 1 (droits admin + redemarrage)" }

Write-Host "== Verdict"
if ($ramGB -lt 12)  { Write-Host "  ! RAM < 12 Go : les builds Rocq de bedrock2 risquent de poser probleme. A signaler avant J0." }
if ($best -and $best.Free -lt 60) {
  Write-Host ("  ! Moins de 60 Go libres sur le meilleur SSD ({0}: {1} Go) : serre pour opam + Rocq + bedrock2 + CompCert + outils (estimation)." -f $best.Name, $best.Free)
  if ($bestAny -and $bestAny.Name -ne $best.Name -and $bestAny.Free -ge 60) {
    Write-Host ("    Alternative : {0}: a {1} Go libres mais n'est pas confirme SSD (type detecte : {2}). Si c'est un disque dur, les builds Rocq (milliers de petits fichiers) y seront beaucoup plus lents ; le reserver au stockage (archives, caches), ou l'accepter en connaissance de cause." -f $bestAny.Name, $bestAny.Free, $bestAny.Media)
  }
}
if (-not $cpu.VirtualizationFirmwareEnabled -and -not $cs.HypervisorPresent) { Write-Host "  ! Virtualisation desactivee : l'activer dans le BIOS/UEFI (SVM sur AMD, VT-x sur Intel) avant WSL2." }
if ($ramGB -ge 12 -and $best -and $best.Free -ge 60) { Write-Host "  Ressources suffisantes pour le plan tel quel." }

$memGB = [math]::Max(4, [math]::Floor($ramGB * 0.7))
$proc  = [math]::Max(2, $threads - 2)
$swap  = [math]::Min(8, [math]::Max(2, [math]::Floor($ramGB / 2)))
$disk  = if ($best) { $best.Name } else { 'D' }
Write-Host "== .wslconfig suggere (a copier dans $env:USERPROFILE\.wslconfig)"
Write-Host "[wsl2]"
Write-Host ("memory={0}GB" -f $memGB)
Write-Host ("processors={0}" -f $proc)
Write-Host ("swap={0}GB" -f $swap)
Write-Host "autoMemoryReclaim=gradual"
Write-Host ("swapfile={0}:\\WSL\\swap.vhdx" -f $disk)
Write-Host ""
Write-Host ("Adapter aussi les chemins D:\WSL de docs/setup-wsl.md si la distribution doit aller sur {0}: (type {1})" -f $disk, $best.Media)
