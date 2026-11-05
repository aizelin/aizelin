# J9 : DRC de Magic sur une tuile (hw/asic/drc/tile_gds.py). Variables d'environnement : TILE_GDS, TILE_I, TILE_J, CORE (µm).
# Sortie : lignes « V <règle> | x1 y1 x2 y2 » (unités internes de Magic, 200 par µm) pour les erreurs dont le centre est dans le cœur
# de la tuile ; les autres (halo) sont comptées dans « HALO <n> » et laissées aux tuiles voisines.
tech load $env(SKY130A)/libs.tech/magic/sky130A.tech
drc off
gds readonly true
gds read $env(TILE_GDS)
load win
drc style drc(full)
drc on
select top cell
drc check
drc catchup
set u 200
set x0 [expr {$env(TILE_I) * $env(CORE) * $u}]
set y0 [expr {$env(TILE_J) * $env(CORE) * $u}]
set x1 [expr {$x0 + $env(CORE) * $u}]
set y1 [expr {$y0 + $env(CORE) * $u}]
set n 0; set h 0
foreach {why rects} [drc listall why] {
  foreach r $rects {
    lassign $r a b c d
    set cx [expr {($a + $c) / 2.0}]; set cy [expr {($b + $d) / 2.0}]
    if {$cx >= $x0 && $cx < $x1 && $cy >= $y0 && $cy < $y1} {
      incr n; puts "V $why | $a $b $c $d"
    } else { incr h }
  }
}
puts "TILE $env(TILE_I) $env(TILE_J) CORE $n HALO $h"
quit -noprompt
