// Aizelin Lab, vue 3D : la carte ECP5-5G Evaluation Board simplifiée et la puce, en CSS 3D (aucune bibliothèque).  Trois modes :
//  - Explorer : chaque élément se clique et s'explique ;
//  - Temps réel : les blocs du processeur s'allument quand ils travaillent (règles de p4mm relevées dans le Verilog,
//    accès au bus, retraits, caractères), cycle par cycle ;
//  - Suivre une instruction : un jeton parcourt le trajet réel d'une instruction, avec ses valeurs et ses cycles.
// Tout vient de la trace chargée (S.T, lab.js) ; rien n'est inventé : là où la trace ne dit rien (hors de la fenêtre
// du pipeline), la page le dit.
"use strict";

const V3 = (() => {
  const st = { mode: "explorer", level: "board", sel: null, rotX: 56, rotZ: -24, zoom: 1, playing: false, rate: 12,
    acc: 0, last: 0, follow: null, fstep: -1, fgen: 0, anim: null, tour: null, tourPending: false, focus: null,
    tile: null, lut: null, lutIn: [0, 0, 0, 0], cmosIn: 1, cmosAnim: false, siTimer: 0 };

  // ------------------------------------------------------------------------------------------------------------
  // Contenu : ce qu'est chaque élément, comment il marche, ce qu'il fait dans Aizelin, ce qui est prouvé.
  const PARTS = {
    fpga: { t: "Le FPGA Lattice ECP5", one: "Une puce dont on dessine les circuits : ici, elle devient le processeur d'Aizelin et sa mémoire.",
      how: "Un FPGA contient des dizaines de milliers de petites tables logiques et de bascules que l'on relie entre elles en chargeant un fichier de configuration. Une fois configuré, il se comporte exactement comme le circuit décrit, au rythme de l'horloge.",
      aiz: "Le Verilog produit depuis le modèle Kami du processeur, avec la RAM et les périphériques de system.v, occupe environ 50 000 tables logiques (LUT4) de cet ECP5-85F, à 5,8 MHz au plus après placement-routage. Cliquez dessus, ou sur « Entrer dans la puce », pour voir l'intérieur.",
      proof: "Le processeur décrit en Kami est prouvé (KamiPrivEnd.p4mm_priv_sound) ; le passage Kami → Verilog → portes → FPGA ne l'est pas (écarts T3, T4, T5 de docs/tcb.md), mais chaque étage du Verilog engendré est vérifié formellement contre l'ISA et les règles de Kami (T3 atténué, docs/t3-m-formel.md).", enter: true },
    osc: { t: "Le quartz 12 MHz", one: "Le métronome de la carte : il bat 12 millions de fois par seconde.",
      how: "Un cristal de quartz vibre à une fréquence très stable ; le circuit autour en fait un signal carré, l'horloge. À chaque front d'horloge, toutes les bascules du FPGA prennent leur nouvelle valeur en même temps : c'est un « cycle ». Sur cette carte, c'est la puce USB qui transmet les 12 MHz de son quartz au FPGA (broche A10, cavalier JP2 fermé).",
      aiz: "hw/rtl/ecp5_top.v divise l'horloge par 8 (1,5 MHz), car le système ne tient que 5,8 MHz après placement-routage. Dans la vue « Temps réel », un pas = un cycle de cette horloge.",
      proof: "Hors modèle : horloge, alimentation et aléas physiques (écart T10, accepté)." },
    ftdi: { t: "La puce USB FT2232H", one: "Elle relie la carte au PC : programmation du FPGA et liaison série.",
      how: "Elle a deux voies. La voie A programme le FPGA (JTAG). La voie B peut recevoir la liaison série : le FPGA envoie les caractères bit par bit sur un seul fil (UART), la puce les regroupe et les transmet au PC par l'USB, où un terminal les affiche.",
      aiz: "Avec l'émetteur série (fix-system-ram.py, UART=1), chaque caractère écrit par le processeur sur le port 0x1001200c part sur cette liaison : c'est ainsi que « Hello from CompCert » arrive sur l'écran du PC. À la livraison, la voie B n'est pas reliée au FPGA : il faut déplacer deux résistances (broche P3), ou brancher un adaptateur USB-série sur le connecteur PMOD (hw/fpga/README.fr.md).",
      proof: "Le théorème de sortie (KHwOut.hw_output) dit que le port ne reçoit qu'un préfixe du message répété ; l'émetteur série lui-même est écrit à la main, et vérifié formellement par SymbiYosys : il produit la trame 8N1 (T6 atténué, docs/t6-system-formel.md)." },
    usb: { t: "Le connecteur mini-USB", one: "Le câble vers le PC : programmation du FPGA et liaison série.",
      how: "Le même câble charge la configuration du FPGA (le « bitstream ») et transporte les caractères envoyés par le processeur.",
      aiz: "scripts/fpga-demo.sh est prêt à programmer la carte et à lire la liaison série ; aucun essai sur carte n'a encore été fait (la carte manque).", proof: "" },
    pc: { t: "Le PC et son terminal", one: "Là où l'on lit ce que le système écrit.",
      how: "Un programme de terminal ouvre le port série et affiche chaque caractère reçu.",
      aiz: "Sur la carte, on y lirait « Hello from CompCert » répété. Ici, le terminal affiche les caractères que la simulation du Verilog a écrits sur le port, au cycle où ils ont été écrits.",
      proof: "KHwOut.hw_output : rien d'autre qu'un préfixe du message répété ; KHwProg.hw_output_progress : la suite finit toujours par venir." },
    leds: { t: "Les huit LED", one: "Des voyants pilotés par le système.",
      how: "Chaque LED est reliée à une sortie du FPGA : 1 l'allume, 0 l'éteint.",
      aiz: "Dans system.v, les LED 0 à 5 affichent en binaire l'inverse d'un compteur des écritures sur le port de sortie (elles changent à chaque caractère), la LED 6 est éteinte, la LED 7 est l'inverse du bit 23 de la dernière écriture sur le port.",
      proof: "" },
    bulb: { t: "L'ampoule", one: "La « lightbulb » de la démonstration d'origine de bedrock2.",
      how: "Une sortie du FPGA commande un relais qui allume ou éteint une vraie ampoule.",
      aiz: "Elle prend la valeur du bit 23 de chaque écriture sur le port 0x1001200c. Les caractères ASCII ont ce bit à 0 : avec « Hello from CompCert », elle reste éteinte. Le théorème d'origine du MIT, end2end_lightbulb, porte sur un programme qui la pilote.",
      proof: "end2end_lightbulb, prouvé avec 3 axiomes standard (docs/tcb.md)." },
    gpio: { t: "Le connecteur d'extension", one: "Des broches pour brancher des montages extérieurs.",
      how: "Chaque broche est reliée à une patte du FPGA, configurable en entrée ou en sortie.",
      aiz: "Le bus SPI (spi_clk, spi_mosi, spi_csn, spi_miso) et la commande de l'ampoule sortent sur des broches du FPGA (F1, G1, J5, K3 et K5 dans ecp5evn.lpf de bedrock2).", proof: "" },
    flash: { t: "La mémoire flash SPI", one: "Elle garde la configuration du FPGA quand la carte est éteinte.",
      how: "Au démarrage, le FPGA relit sa configuration dans cette mémoire.", aiz: "Le flux binaire d'Aizelin y serait écrit ; il n'a pas encore été généré ni essayé sur une carte.", proof: "" },
    pmod: { t: "Le connecteur PMOD", one: "Huit broches au format PMOD, pour de petits modules extérieurs.",
      how: "Chaque broche est reliée à une patte du FPGA ; le connecteur fournit aussi la masse et la tension du banc 0 (VCCIO0).",
      aiz: "Sans modifier la carte, la liaison série peut sortir sur sa broche 1 (C6) vers un adaptateur USB-série 3,3 V : UART_PIN=C6 dans scripts/fpga-demo.sh.", proof: "" },
    pwr: { t: "L'alimentation 12 V", one: "La prise du bloc secteur fourni avec la carte.", how: "", aiz: "", proof: "", unused: true },
    sma: { t: "Les connecteurs SMA (non utilisés)", one: "Les liaisons très rapides (SERDES) de l'ECP5-5G, que le système d'Aizelin n'utilise pas.",
      how: "", aiz: "Aizelin n'utilise que la logique et la mémoire internes du FPGA : 32 Kio de RAM et la mémoire programme tiennent dans la puce.", proof: "", unused: true },
    // --- intérieur de la puce
    pc_: { t: "Le compteur ordinal et la prédiction (m10)", one: "Il sait où est la prochaine instruction.",
      how: "Le compteur ordinal (pc) contient l'adresse de l'instruction à lire. Sans attendre de savoir si un saut aura lieu, le processeur parie sur l'adresse suivante (prédiction) ; s'il s'est trompé, la règle modifyPc corrige l'adresse plus tard et les instructions lues entre-temps sont jetées.",
      aiz: "Module m10 de p4mm : règles instFetchRq (demande), instFetchRs (réponse), modifyPc (correction), et pgmInit* au démarrage. Registre proc_m10_pc dans le Verilog.",
      proof: "Le pipeline entier raffine la spécification de l'ISA (KamiPrivEnd.p4mm_priv_sound) ; chaque règle est simulée par un pas de la spécification proc (KamiPipeRelD.p4mm_step_rel)." },
    imem: { t: "La mémoire programme", one: "Une copie des instructions, d'où le processeur les lit.",
      how: "Au démarrage, les règles pgmInit copient les 4 096 premiers mots de la RAM dans cette mémoire interne (≈ 4 100 cycles), puis le processeur y lit une instruction par cycle.",
      aiz: "Bloc RAM du FPGA, rempli par pgmInitRq/pgmInitRs ; 2^12 mots dans le Verilog des tests, 2^10 dans la démo de carte.",
      proof: "La mémoire initialisée avec l'image du système est celle du théorème final (KHwMem.img_vec, KOutQD12.hw_system_Q_out_D)." },
    f2d: { t: "La file f2d (lecture → décodage)", one: "Une petite salle d'attente entre deux étages.",
      how: "Les étages du pipeline travaillent en même temps sur des instructions différentes ; une file de deux places découple l'étage qui lit de celui qui décode.",
      aiz: "proc_m3_pff_rv dans le Verilog : l'instruction, son adresse et son époque (pour reconnaître le mauvais chemin).", proof: "" },
    dec: { t: "Le décodage (m11)", one: "Il comprend ce que demande l'instruction et va chercher ses opérandes.",
      how: "Le décodeur découpe le mot de 32 bits : opération, registres sources, registre destination, constante. Il lit les registres sources dans le banc de registres.",
      aiz: "Règles decodeNm, decodeLd, decodeSt du module m11 (instruction ordinaire, chargement, rangement).", proof: "Décodeur de Kami prouvé conforme au décodeur de riscv-coq (T-user, T-priv)." },
    rf: { t: "Le banc de registres", one: "32 cases de 32 bits : la mémoire de travail immédiate du processeur.",
      how: "Les instructions lisent leurs opérandes dans les registres x1 à x31 (x0 vaut toujours 0) et y rangent leur résultat.",
      aiz: "proc_m4_rf dans le Verilog (1 024 bits). La carte « Registres » du Laboratoire détaillé en montre le contenu.", proof: "" },
    d2e: { t: "La file d2e (décodage → exécution)", one: "Salle d'attente avant l'exécution.", how: "", aiz: "proc_m6_pff_rv dans le Verilog.", proof: "" },
    exe: { t: "L'exécution (m12) : ALU, multiplication, division", one: "Là où le calcul se fait.",
      how: "L'unité arithmétique et logique (ALU) additionne, compare, décale ; l'unité M multiplie et divise (en un cycle, ce qui limite la fréquence). Pour un saut, c'est ici que se calcule l'adresse de destination ; pour un accès mémoire, l'adresse.",
      aiz: "Règles execNm et execBypass (opérande pris en court-circuit d'une instruction précédente) du module m12.",
      proof: "Extension M prouvée (J3a) ; T-user et T-priv." },
    csr: { t: "L'état privilégié : CSR, traps, PMP", one: "Les registres de contrôle du processeur, et la protection de la mémoire.",
      how: "Les CSR (mstatus, mtvec, mepc, mcause…) décident du mode (machine ou utilisateur) et de ce qui se passe lors d'un trap. La PMP vérifie, pour chaque accès du mode utilisateur (et, quand mstatus.MPRV vaut 1 avec MPP = U, pour les chargements et rangements du mode machine), que l'adresse est permise ; sinon elle déclenche un trap. Le noyau vérifié garde MPRV à 0 (invariant prouvé, hw_okM).",
      aiz: "rv32PrivStr dans Kami : quatre entrées PMP TOR, vérifiées sur les données et sur le fetch ; misa = 0x40101100.",
      proof: "KHwIso.hw_system_iso (machine de spécification) : aucun processus n'écrit dans la RAM de l'autre ; KernelUSys.user_store_confined." },
    e2w: { t: "La file e2w (exécution → écriture)", one: "Salle d'attente avant le retrait.", how: "", aiz: "proc_m9_pff_rv dans le Verilog.", proof: "" },
    wb: { t: "L'écriture et la mémoire (m13)", one: "L'étage où l'instruction se termine (« retrait »).",
      how: "Une instruction ordinaire écrit son résultat dans le banc de registres ; un chargement ou un rangement envoie sa requête au bus et attend la réponse ; un trap change le mode et le pc. Une instruction lue sur un mauvais chemin est jetée ici (wrongEpoch).",
      aiz: "Règles wbNm, wbNmZ, reqLd, reqSt, repLd, repSt, reqLdF, reqStF, wrongEpoch du module m13.",
      proof: "Chaque retrait correspond à un pas de la machine de spécification (KamiPrivEnd.p4mm_priv_sound) ; règle de proc : KamiPipeRelD.PipeRS_table." },
    bus: { t: "Le bus mémoire", one: "Le chemin entre le processeur et la mémoire ou les périphériques.",
      how: "Le processeur envoie une adresse (et une donnée pour une écriture) ; selon l'adresse, la requête va à la RAM ou à un périphérique.",
      aiz: "Interface obtain_rq / mem_rq de system.v ; chaque requête est une ligne « M » de la trace.", proof: "Écrit à la main (T6), mais vérifié formellement par SymbiYosys : le décodage ne répond qu'à la RAM et aux registres connus, et la RAM équivaut à la mémoire de Kami pour toute suite de requêtes (T6 atténué, T13 fermé)." },
    ram: { t: "La RAM de 32 Kio", one: "La mémoire du système : code, données, piles.",
      how: "8 192 mots de 32 bits, en blocs RAM du FPGA.",
      aiz: "Contient l'image : amorçage, noyau, deux programmes CompCert, leurs piles (carte « Mémoire » du Laboratoire détaillé).", proof: "KHwIso.hw_system_iso ; KSafeImg.ksafe_img." },
    port: { t: "Le port de sortie 0x1001200c", one: "L'adresse où écrire un caractère.",
      how: "Écrire à cette adresse ne range rien en mémoire : le circuit réagit (LED, ampoule, liaison série).",
      aiz: "Le caractère est dans les bits 23..16 de la donnée écrite ; system.v en tire l'ampoule (bit 23), la LED 7 et le compteur des LED 0 à 5.",
      proof: "KHwOut.hw_output : le port ne reçoit qu'un préfixe de « Hello from CompCert » répété, et rien d'autre ; KHwProg.hw_output_progress : toute trace se prolonge en une trace qui en écrit autant qu'on veut." },
    clint: { t: "Le CLINT (minuterie)", one: "L'horloge du temps réel et ses interruptions.",
      how: "Un compteur qui avance tout seul et un comparateur : quand le compteur dépasse la valeur programmée, une interruption est signalée au processeur.",
      aiz: "Le fil d'interruption est un oracle dans la spécification ; la règle irqSample de p4mm l'échantillonne à chaque cycle. Le système vérifié garde les interruptions masquées.", proof: "Écrit à la main, vérifié formellement contre sa spécification (mtip = mtime ≥ mtimecmp, registres aux adresses de SiFive ; SymbiYosys, T6 atténué)." },
    spi: { t: "Le contrôleur SPI", one: "Une liaison série vers un composant extérieur.", how: "", aiz: "Registres 0x10024048 (envoi), 0x1002404c (réception), 0x10024018 (sélection) dans system.v.", proof: "" },
  };
  // Les mêmes fiches en anglais (champs remplacés quand LANG vaut "en").
  const PARTS_EN = {
    fpga: { t: "The Lattice ECP5 FPGA", one: "A chip whose circuits you draw yourself: here it becomes Aizelin's processor and its memory.",
      how: "An FPGA holds tens of thousands of small logic tables and flip-flops that are wired together by loading a configuration file. Once configured, it behaves exactly like the circuit described, at the pace of the clock.",
      aiz: "The Verilog produced from the Kami model of the processor, with the RAM and peripherals of system.v, takes about 50,000 logic tables (LUT4) of this ECP5-85F, at 5.8 MHz at most after place and route. Click it, or “Enter the chip”, to see inside.",
      proof: "The processor described in Kami is proved (KamiPrivEnd.p4mm_priv_sound); the path Kami → Verilog → gates → FPGA is not (gaps T3, T4, T5 of docs/tcb.md), but every stage of the generated Verilog is formally verified against the ISA and Kami's rules (T3 mitigated, docs/t3-m-formel.md)." },
    osc: { t: "The 12 MHz crystal", one: "The board's metronome: it beats 12 million times a second.",
      how: "A quartz crystal vibrates at a very stable frequency; the circuit around it turns that into a square signal, the clock. At every clock edge, all the flip-flops of the FPGA take their new value at the same time: that is a “cycle”. On this board, the USB chip passes the 12 MHz of its crystal on to the FPGA (ball A10, jumper JP2 closed).",
      aiz: "hw/rtl/ecp5_top.v divides the clock by 8 (1.5 MHz), because the system only meets 5.8 MHz after place and route. In the “Real time” view, one step = one cycle of this clock.",
      proof: "Outside the model: clock, power supply and physical hazards (gap T10, accepted)." },
    ftdi: { t: "The FT2232H USB chip", one: "It links the board to the PC: FPGA programming and serial line.",
      how: "It has two channels. Channel A programs the FPGA (JTAG). Channel B can take the serial line: the FPGA sends characters bit by bit over a single wire (UART), the chip gathers them and passes them to the PC over USB, where a terminal displays them.",
      aiz: "With the serial transmitter (fix-system-ram.py, UART=1), every character the processor writes to the port 0x1001200c goes out on this line: that is how “Hello from CompCert” reaches the PC's screen. As shipped, channel B is not connected to the FPGA: two resistors must be moved (ball P3), or a USB-serial adapter plugged into the PMOD connector (hw/fpga/README.md).",
      proof: "The output theorem (KHwOut.hw_output) says the port only receives a prefix of the repeated message; the serial transmitter itself is written by hand, and formally verified with SymbiYosys: it produces the 8N1 frame (T6 mitigated, docs/t6-system-formel.md)." },
    usb: { t: "The mini-USB connector", one: "The cable to the PC: FPGA programming and serial line.",
      how: "The same cable loads the FPGA's configuration (the “bitstream”) and carries the characters sent by the processor.",
      aiz: "scripts/fpga-demo.sh is ready to program the board and read the serial line; no test on a board has been done yet (the board is missing)." },
    pc: { t: "The PC and its terminal", one: "Where you read what the system writes.",
      how: "A terminal program opens the serial port and displays every character received.",
      aiz: "On the board, you would read “Hello from CompCert” repeated. Here, the terminal shows the characters the simulation of the Verilog wrote to the port, at the cycle they were written.",
      proof: "KHwOut.hw_output: nothing but a prefix of the repeated message; KHwProg.hw_output_progress: the rest always eventually comes." },
    leds: { t: "The eight LEDs", one: "Indicator lights driven by the system.",
      how: "Each LED is wired to an output of the FPGA: 1 turns it on, 0 turns it off.",
      aiz: "In system.v, LEDs 0 to 5 show in binary the inverse of a counter of the writes to the output port (they change with every character), LED 6 is off, LED 7 is the inverse of bit 23 of the last write to the port." },
    bulb: { t: "The light bulb", one: "The “lightbulb” of bedrock2's original demonstration.",
      how: "An output of the FPGA drives a relay that turns a real bulb on or off.",
      aiz: "It takes the value of bit 23 of every write to the port 0x1001200c. ASCII characters have this bit at 0: with “Hello from CompCert”, it stays off. MIT's original theorem, end2end_lightbulb, is about a program that drives it.",
      proof: "end2end_lightbulb, proved with 3 standard axioms (docs/tcb.md)." },
    gpio: { t: "The expansion header", one: "Pins to connect external circuits.",
      how: "Each pin is wired to a pin of the FPGA, configurable as input or output.",
      aiz: "The SPI bus (spi_clk, spi_mosi, spi_csn, spi_miso) and the bulb's control come out on balls of the FPGA (F1, G1, J5, K3 and K5 in bedrock2's ecp5evn.lpf)." },
    flash: { t: "The SPI flash memory", one: "It keeps the FPGA's configuration when the board is off.",
      how: "At power-on, the FPGA reads its configuration back from this memory.", aiz: "Aizelin's bitstream would be written here; it has not been generated nor tried on a board yet." },
    pmod: { t: "The PMOD connector", one: "Eight pins in the PMOD format, for small external modules.",
      how: "Each pin is wired to a pin of the FPGA; the connector also provides ground and the voltage of bank 0 (VCCIO0).",
      aiz: "Without modifying the board, the serial line can come out on its pin 1 (C6) to a 3.3 V USB-serial adapter: UART_PIN=C6 in scripts/fpga-demo.sh." },
    pwr: { t: "The 12 V power input", one: "The socket for the mains adapter supplied with the board." },
    sma: { t: "The SMA connectors (unused)", one: "The very fast links (SERDES) of the ECP5-5G, which Aizelin's system does not use.",
      aiz: "Aizelin only uses the FPGA's internal logic and memory: 32 KiB of RAM and the program memory fit in the chip." },
    pc_: { t: "The program counter and prediction (m10)", one: "It knows where the next instruction is.",
      how: "The program counter (pc) holds the address of the instruction to fetch. Without waiting to know whether a jump will happen, the processor bets on the next address (prediction); if it was wrong, the rule modifyPc corrects the address later and the instructions fetched in between are dropped.",
      aiz: "Module m10 of p4mm: rules instFetchRq (request), instFetchRs (response), modifyPc (correction), and pgmInit* at power-on. Register proc_m10_pc in the Verilog.",
      proof: "The whole pipeline refines the ISA specification (KamiPrivEnd.p4mm_priv_sound); every rule is simulated by a step of the specification proc (KamiPipeRelD.p4mm_step_rel)." },
    imem: { t: "The program memory", one: "A copy of the instructions, from which the processor fetches them.",
      how: "At power-on, the pgmInit rules copy the first 4,096 words of the RAM into this internal memory (≈ 4,100 cycles), then the processor fetches one instruction per cycle from it.",
      aiz: "A RAM block of the FPGA, filled by pgmInitRq/pgmInitRs; 2^12 words in the Verilog of the tests, 2^10 in the board demo.",
      proof: "The memory initialised with the system's image is the one of the final theorem (KHwMem.img_vec, KOutQD12.hw_system_Q_out_D)." },
    f2d: { t: "The f2d queue (fetch → decode)", one: "A small waiting room between two stages.",
      how: "The stages of the pipeline work at the same time on different instructions; a two-slot queue decouples the stage that fetches from the one that decodes.",
      aiz: "proc_m3_pff_rv in the Verilog: the instruction, its address and its epoch (to recognise the wrong path)." },
    dec: { t: "Decode (m11)", one: "It works out what the instruction asks for and fetches its operands.",
      how: "The decoder splits the 32-bit word: operation, source registers, destination register, constant. It reads the source registers in the register file.",
      aiz: "Rules decodeNm, decodeLd, decodeSt of module m11 (ordinary instruction, load, store).", proof: "Kami's decoder proved to match riscv-coq's decoder (T-user, T-priv)." },
    rf: { t: "The register file", one: "32 slots of 32 bits: the processor's immediate working memory.",
      how: "Instructions read their operands in registers x1 to x31 (x0 is always 0) and put their result there.",
      aiz: "proc_m4_rf in the Verilog (1,024 bits). The “Registers” card of the detailed lab shows its contents." },
    d2e: { t: "The d2e queue (decode → execute)", one: "Waiting room before execution.", aiz: "proc_m6_pff_rv in the Verilog." },
    exe: { t: "Execute (m12): ALU, multiplication, division", one: "Where the computation happens.",
      how: "The arithmetic and logic unit (ALU) adds, compares, shifts; the M unit multiplies and divides (in one cycle, which limits the frequency). For a jump, the destination address is computed here; for a memory access, the address.",
      aiz: "Rules execNm and execBypass (operand taken through a bypass from a previous instruction) of module m12.",
      proof: "M extension proved (J3a); T-user and T-priv." },
    csr: { t: "Privileged state: CSRs, traps, PMP", one: "The processor's control registers, and memory protection.",
      how: "The CSRs (mstatus, mtvec, mepc, mcause…) decide the mode (machine or user) and what happens on a trap. The PMP checks, for every access in user mode (and, when mstatus.MPRV is 1 with MPP = U, for the loads and stores of machine mode), that the address is allowed; otherwise it raises a trap. The verified kernel keeps MPRV at 0 (proved invariant, hw_okM).",
      aiz: "rv32PrivStr in Kami: four PMP TOR entries, checked on data and on fetch; misa = 0x40101100.",
      proof: "KHwIso.hw_system_iso (specification machine): no process writes into the other's RAM; KernelUSys.user_store_confined." },
    e2w: { t: "The e2w queue (execute → write-back)", one: "Waiting room before retirement.", aiz: "proc_m9_pff_rv in the Verilog." },
    wb: { t: "Write-back and memory (m13)", one: "The stage where the instruction ends (“retirement”).",
      how: "An ordinary instruction writes its result into the register file; a load or a store sends its request to the bus and waits for the response; a trap changes the mode and the pc. An instruction fetched on a wrong path is dropped here (wrongEpoch).",
      aiz: "Rules wbNm, wbNmZ, reqLd, reqSt, repLd, repSt, reqLdF, reqStF, wrongEpoch of module m13.",
      proof: "Every retirement corresponds to a step of the specification machine (KamiPrivEnd.p4mm_priv_sound); rule of proc: KamiPipeRelD.PipeRS_table." },
    bus: { t: "The memory bus", one: "The path between the processor and the memory or the peripherals.",
      how: "The processor sends an address (and data for a write); depending on the address, the request goes to the RAM or to a peripheral.",
      aiz: "Interface obtain_rq / mem_rq of system.v; every request is an “M” line of the trace.", proof: "Written by hand (T6), but formally verified with SymbiYosys: the decoding only answers the RAM and the known registers, and the RAM is equivalent to Kami's memory for any sequence of requests (T6 mitigated, T13 closed)." },
    ram: { t: "The 32 KiB RAM", one: "The system's memory: code, data, stacks.",
      how: "8,192 words of 32 bits, in RAM blocks of the FPGA.",
      aiz: "Holds the image: boot code, kernel, two CompCert programs, their stacks (“Memory” card of the detailed lab).", proof: "KHwIso.hw_system_iso; KSafeImg.ksafe_img." },
    port: { t: "The output port 0x1001200c", one: "The address where a character is written.",
      how: "Writing to this address stores nothing in memory: the circuit reacts (LEDs, bulb, serial line).",
      aiz: "The character is in bits 23..16 of the data written; system.v derives the bulb (bit 23), LED 7 and the counter of LEDs 0 to 5 from it.",
      proof: "KHwOut.hw_output: the port only receives a prefix of “Hello from CompCert” repeated, and nothing else; KHwProg.hw_output_progress: every trace extends to a trace that writes as much of it as one wants." },
    clint: { t: "The CLINT (timer)", one: "The real-time clock and its interrupts.",
      how: "A counter that advances by itself and a comparator: when the counter passes the programmed value, an interrupt is signalled to the processor.",
      aiz: "The interrupt wire is an oracle in the specification; the rule irqSample of p4mm samples it every cycle. The verified system keeps interrupts masked.", proof: "Written by hand, formally verified against its specification (mtip = mtime ≥ mtimecmp, registers at SiFive's addresses; SymbiYosys, T6 mitigated)." },
    spi: { t: "The SPI controller", one: "A serial link to an external component.", aiz: "Registers 0x10024048 (send), 0x1002404c (receive), 0x10024018 (select) in system.v." },
  };
  if (LANG === "en") for (const id in PARTS_EN) Object.assign(PARTS[id], PARTS_EN[id]);

  // Disposition de la carte (unités de la scène) : x, y, largeur, profondeur, hauteur d'extrusion.
  const BOARD = { w: 900, h: 520 };
  const BOARD_PARTS = [
    { id: "fpga", x: 330, y: 160, w: 190, d: 190, z: 9, cls: "chip", label: "ECP5-5G", sub: "LFE5UM5G-85F" },
    { id: "flash", x: 600, y: 290, w: 62, d: 42, z: 6, cls: "chip", label: "flash" },
    { id: "osc", x: 214, y: 296, w: 36, d: 22, z: 7, cls: "metal", label: "12 MHz" },
    { id: "ftdi", x: 130, y: 238, w: 72, d: 72, z: 6, cls: "chip", label: "FT2232H", sub: L("USB · JTAG · série", "USB · JTAG · serial") },
    { id: "usb", x: 14, y: 252, w: 76, d: 46, z: 18, cls: "metal", label: "mini-USB" },
    { id: "pwr", x: 14, y: 120, w: 70, d: 54, z: 20, cls: "metal dim", label: "12 V" },
    { id: "gpio", x: 300, y: 26, w: 440, d: 26, z: 14, cls: "header", label: "" },
    { id: "pmod", x: 770, y: 300, w: 96, d: 34, z: 14, cls: "metal", label: "PMOD" },
    { id: "sma", x: 790, y: 150, w: 70, d: 90, z: 14, cls: "metal dim", label: "SMA", sub: "SERDES" },
  ];
  // Intérieur de la puce.
  const DIE = { w: 1000, h: 600 };
  const DIE_BLOCKS = [
    { id: "pc_", x: 30, y: 60, w: 120, d: 80, z: 14, cls: "fetch", label: L("pc et prédiction", "pc and prediction"), sub: "m10" },
    { id: "imem", x: 30, y: 210, w: 120, d: 110, z: 14, cls: "mem", label: L("mémoire programme", "program memory"), sub: L("4 096 mots", "4,096 words") },
    { id: "f2d", x: 186, y: 76, w: 64, d: 48, z: 10, cls: "fifo", label: "f2d" },
    { id: "dec", x: 284, y: 60, w: 130, d: 80, z: 14, cls: "dec", label: L("décodage", "decode"), sub: "m11" },
    { id: "rf", x: 284, y: 210, w: 130, d: 110, z: 14, cls: "regs", label: L("registres", "registers"), sub: "x0 … x31" },
    { id: "d2e", x: 448, y: 76, w: 64, d: 48, z: 10, cls: "fifo", label: "d2e" },
    { id: "exe", x: 546, y: 60, w: 140, d: 80, z: 14, cls: "exe", label: L("exécution", "execute"), sub: "m12 · ALU · ×÷" },
    { id: "csr", x: 546, y: 210, w: 140, d: 110, z: 14, cls: "priv", label: "CSR · traps · PMP", sub: L("état privilégié", "privileged state") },
    { id: "e2w", x: 720, y: 76, w: 64, d: 48, z: 10, cls: "fifo", label: "e2w" },
    { id: "wb", x: 818, y: 60, w: 152, d: 80, z: 14, cls: "wb", label: L("écriture · mémoire", "write-back · memory"), sub: "m13" },
    { id: "bus", x: 560, y: 382, w: 410, d: 36, z: 8, cls: "bus", label: L("bus mémoire (system.v)", "memory bus (system.v)") },
    { id: "ram", x: 560, y: 460, w: 150, d: 100, z: 14, cls: "mem", label: "RAM", sub: "32 Kio" },
    { id: "port", x: 730, y: 460, w: 110, d: 100, z: 14, cls: "io", label: "port", sub: "0x1001200c" },
    { id: "spi", x: 860, y: 460, w: 110, d: 46, z: 12, cls: "io", label: "SPI" },
    { id: "clint", x: 860, y: 514, w: 110, d: 46, z: 12, cls: "io", label: "CLINT" },
  ];
  const WIRES = [["pc_", "imem"], ["imem", "f2d"], ["pc_", "f2d"], ["f2d", "dec"], ["rf", "dec"], ["dec", "d2e"], ["d2e", "exe"],
    ["csr", "exe"], ["exe", "e2w"], ["e2w", "wb"], ["wb", "rf"], ["wb", "csr"], ["wb", "bus"], ["bus", "ram"], ["bus", "port"],
    ["bus", "spi"], ["bus", "clint"], ["exe", "pc_"], ["ram", "imem"]];

  // Blocs qui affichent leurs données à chaque cycle (dieData), en plus du banc de registres.
  const DATA_BLOCKS = ["pc_", "imem", "dec", "exe", "csr", "wb", "bus", "ram", "port"];
  // blocs qui ont une vue « bits » (renderBits)
  const BITS_BLOCKS = ["rf", "f2d", "d2e", "e2w", "wb", "pc_", "exe"];

  // Règles de p4mm (bit du masque des lignes P, voir verif/lab/tb_lab.v) → blocs qui travaillent.
  const RULE_BLOCKS = [["pc_", "imem"], ["imem", "f2d", "pc_"], ["pc_"], ["pc_"], ["imem", "bus", "ram"], ["imem"], ["imem"], ["imem"],
    ["f2d", "dec", "rf", "d2e"], ["f2d", "dec", "rf", "d2e"], ["f2d", "dec", "rf", "d2e"], ["d2e", "exe", "e2w", "rf"], ["d2e", "exe", "e2w"],
    ["e2w", "wb", "csr", "bus"], ["e2w", "wb", "csr", "bus"], ["e2w", "wb", "csr", "pc_"], ["e2w", "wb", "csr", "pc_"],
    ["wb", "rf"], ["wb"], ["wb"], ["e2w", "wb", "rf"], ["e2w", "wb"], ["e2w", "wb"], []];

  // ------------------------------------------------------------------------------------------------------------
  // Construction de la scène.
  const el = (tag, cls, attrs) => { const e = document.createElement(tag); if (cls) e.className = cls; if (attrs) Object.assign(e, attrs); return e; };
  function box(p, isButton) {
    const b = el(isButton ? "button" : "div", "v3-box " + (p.cls || ""));
    b.style.left = p.x + "px"; b.style.top = p.y + "px"; b.style.width = p.w + "px"; b.style.height = p.d + "px";
    b.style.setProperty("--h", (p.z || 8) + "px");
    if (isButton) { b.type = "button"; b.dataset.part = p.id; b.setAttribute("aria-label", (PARTS[p.id] || {}).t || p.label); }
    const top = el("span", "f t");
    if (p.label) top.innerHTML = `<b>${p.label}</b>${p.sub ? `<small>${p.sub}</small>` : ""}`;
    b.append(top, el("span", "f s"), el("span", "f e"), el("span", "glow"));
    return b;
  }
  function buildBoard(world) {
    world.innerHTML = "";
    const pcb = el("div", "v3-pcb"); pcb.style.width = BOARD.w + "px"; pcb.style.height = BOARD.h + "px";
    world.appendChild(pcb);
    // câbles : carte → ampoule, carte → PC (sous les composants)
    const ns = "http://www.w3.org/2000/svg", svg = document.createElementNS(ns, "svg");
    svg.setAttribute("class", "v3-cables"); svg.setAttribute("viewBox", "-300 -200 1500 900"); svg.setAttribute("aria-hidden", "true");   // câbles décoratifs
    svg.style.left = "-300px"; svg.style.top = "-200px"; svg.style.width = "1500px"; svg.style.height = "900px";
    // pistes de cuivre (FPGA → puce USB, LED, connecteur ; quartz → puce USB, qui transmet l'horloge au FPGA) puis câbles
    svg.innerHTML = `<g class="trace"><path d="M330 262 L202 274"/><path d="M90 275 L130 274"/><path d="M480 350 L600 432"/>` +
      `<path d="M470 160 L520 52"/><path d="M214 307 L202 300"/></g>` +
      `<path d="M740 40 C 820 30, 900 10, 965 0"/><path d="M14 275 C -40 300, -50 520, 40 600"/>`;
    world.appendChild(svg);
    world.appendChild(tokLayer(-300, -200, 1500, 900));
    for (const p of BOARD_PARTS) world.appendChild(box(p, true));
    // broches du connecteur d'extension
    const pins = el("div", "v3-pins"); for (let i = 0; i < 44; i++) pins.appendChild(el("i"));
    world.querySelector('[data-part="gpio"] .t').appendChild(pins);
    // LED
    const leds = el("button", "v3-leds", { type: "button" }); leds.dataset.part = "leds"; leds.setAttribute("aria-label", PARTS.leds.t);
    for (let i = 7; i >= 0; i--) { const l = el("span", "v3-led"); l.dataset.i = i; l.title = "LED " + i; leds.appendChild(l); }
    leds.style.left = "600px"; leds.style.top = "420px"; world.appendChild(leds);
    // ampoule et PC, hors de la carte
    const bulb = el("button", "v3-bulb", { type: "button" }); bulb.dataset.part = "bulb"; bulb.setAttribute("aria-label", PARTS.bulb.t);
    bulb.innerHTML = `<span class="b"></span><span class="lbl">${L("ampoule", "bulb")}</span>`; bulb.style.left = "920px"; bulb.style.top = "-70px";
    world.appendChild(bulb);
    const pc = el("button", "v3-pc", { type: "button" }); pc.dataset.part = "pc"; pc.setAttribute("aria-label", PARTS.pc.t);
    pc.innerHTML = `<span class="base"></span><span class="screen"><span class="term" id="v3-term"></span></span><span class="lbl">PC (terminal)</span>`;
    pc.style.left = "-30px"; pc.style.top = "560px"; world.appendChild(pc);
    // ligne série (émetteur de scripts/add-uart.py) : la trame en cours, bit par bit (renderBoard)
    const ser = el("div", "v3-serial"); ser.style.left = "40px"; ser.style.top = "360px"; world.appendChild(ser);
    const lbl = el("div", "v3-boardlbl"); lbl.textContent = L("ECP5-5G Evaluation Board (schéma simplifié)", "ECP5-5G Evaluation Board (simplified diagram)"); lbl.style.left = "24px"; lbl.style.top = (BOARD.h - 34) + "px";
    world.appendChild(lbl);
  }
  function buildDie(world) {
    world.innerHTML = "";
    const die = el("div", "v3-die"); die.style.width = DIE.w + "px"; die.style.height = DIE.h + "px"; world.appendChild(die);
    const ns = "http://www.w3.org/2000/svg", svg = document.createElementNS(ns, "svg");
    svg.setAttribute("class", "v3-wires"); svg.setAttribute("viewBox", `0 0 ${DIE.w} ${DIE.h}`);
    svg.style.width = DIE.w + "px"; svg.style.height = DIE.h + "px";
    let paths = "";
    for (const [a, b] of WIRES) {
      const A = center(a), B = center(b);
      paths += `<path data-w="${a}-${b}" d="M${A.x} ${A.y} L${B.x} ${B.y}"/>`;
    }
    svg.innerHTML = `<g class="w">${paths}</g>`;
    world.appendChild(svg);
    world.appendChild(tokLayer(0, 0, DIE.w, DIE.h));
    for (const p of DIE_BLOCKS) {
      const b = box(p, true), top = b.querySelector(".t");
      if (["f2d", "d2e", "e2w", "wb"].includes(p.id)) top.appendChild(el("span", "slot"));
      // données du bloc à ce cycle (renderDie) : les 32 registres, ou une ligne de texte
      if (p.id === "rf") {
        const g = el("span", "regs32");
        for (let r = 0; r < 32; r++) { const c = el("i"); c.dataset.r = r; g.appendChild(c); }
        top.appendChild(g);
      } else if (DATA_BLOCKS.includes(p.id)) top.appendChild(el("span", "dinfo"));
      world.appendChild(b);
    }
    const lbl = el("div", "v3-boardlbl"); lbl.textContent = L("intérieur du FPGA : le processeur p4mm et system.v", "inside the FPGA: the processor p4mm and system.v"); lbl.style.left = "30px"; lbl.style.top = "560px";
    world.appendChild(lbl);
  }
  // Couche du jeton de « Suivre une instruction », au-dessus des blocs, dans les coordonnées de la scène.
  function tokLayer(x, y, w, h) {
    const svg = document.createElementNS("http://www.w3.org/2000/svg", "svg");
    svg.setAttribute("class", "v3-toklayer"); svg.setAttribute("viewBox", `${x} ${y} ${w} ${h}`); svg.setAttribute("aria-hidden", "true");   // jetons animés, décrits ailleurs en texte
    Object.assign(svg.style, { left: x + "px", top: y + "px", width: w + "px", height: h + "px" });
    svg.innerHTML = `<g class="tok"></g>`;
    return svg;
  }
  function center(id) {
    const p = DIE_BLOCKS.find((b) => b.id === id);
    return p ? { x: p.x + p.w / 2, y: p.y + p.d / 2 } : { x: 0, y: 0 };
  }
  // Chemin du jeton entre deux étapes : en ligne droite sur la puce ; sur la carte, le long des pistes et des câbles.
  const BOARD_PT = { fpga: { x: 425, y: 255 }, ftdi: { x: 166, y: 274 }, usb: { x: 52, y: 275 }, leds: { x: 724, y: 432 },
    pc: { x: 40, y: 600 }, bulb: { x: 975, y: -30 } };
  function bezier(p0, p1, p2, p3, n) {
    const out = [];
    for (let k = 1; k <= n; k++) {
      const u = k / n, v = 1 - u;
      out.push({ x: v * v * v * p0.x + 3 * v * v * u * p1.x + 3 * v * u * u * p2.x + u * u * u * p3.x,
        y: v * v * v * p0.y + 3 * v * v * u * p1.y + 3 * v * u * u * p2.y + u * u * u * p3.y });
    }
    return out;
  }
  function route(a, b, level) {
    if (level === "die") return [center(a), center(b)];
    const P = BOARD_PT;
    if (b === "pc") return [P.ftdi, P.usb, { x: 14, y: 275 }, ...bezier({ x: 14, y: 275 }, { x: -40, y: 300 }, { x: -50, y: 520 }, P.pc, 16)];
    if (b === "bulb") return [P.fpga, { x: 520, y: 52 }, { x: 740, y: 40 }, ...bezier({ x: 740, y: 40 }, { x: 820, y: 30 }, { x: 900, y: 10 }, { x: 965, y: 0 }, 10), P.bulb];
    return [P.fpga, P[b] || P.fpga];
  }

  // ------------------------------------------------------------------------------------------------------------
  // Caméra : rotation à la souris ou au doigt, zoom par boutons ou molette.
  function applyCamera(animate) {
    const w = $("v3-world"), W = LEVELS[st.level];
    w.classList.toggle("anim", !!animate);
    w.style.width = W.w + "px"; w.style.height = W.h + "px";
    // pivot au centre de l'ensemble affiché (la carte, le PC devant elle et l'ampoule à droite), ou sur le
    // composant double-cliqué (st.focus, coordonnées de la scène)
    const shift = st.focus ? `translate(${W.w / 2 - st.focus.x}px, ${W.h / 2 - st.focus.y}px)` :
      st.level === "board" ? "translate(20px, -60px)" : "";
    w.style.transform = `translate(-50%, -50%) scale(${st.zoom * fit()}) rotateX(${st.rotX}deg) rotateZ(${st.rotZ}deg) ${shift}`;
  }
  function fit() {
    // largeur utile de la scène : carte et ce qui l'entoure (PC devant, ampoule à droite), ou la puce
    const s = $("v3-stage");
    if (st.level === "board" || st.level === "die") {
      const W = st.level === "board" ? 1300 : DIE.w + 160;
      return Math.min(1.3, Math.max(0.3, Math.min((s.clientWidth - 20) / W, (s.clientHeight - 20) / (W * 0.62))));
    }
    // planches vues de dessus : toute la planche dans la scène, sous le fil d'Ariane
    const LV = LEVELS[st.level];
    return Math.min(1.4, Math.max(0.25, Math.min((s.clientWidth - 24) / LV.w, (s.clientHeight - 70) / LV.h)));
  }
  function camera() {
    const s = $("v3-stage");
    let drag = null;
    s.addEventListener("pointerdown", (e) => { if (e.target.closest("button")) return; drag = { x: e.clientX, y: e.clientY, rx: st.rotX, rz: st.rotZ }; s.setPointerCapture(e.pointerId); });
    s.addEventListener("pointermove", (e) => {
      if (!drag) return;
      st.rotZ = drag.rz + (e.clientX - drag.x) * 0.3;
      st.rotX = Math.max(0, Math.min(75, drag.rx - (e.clientY - drag.y) * 0.25));
      applyCamera(false);
    });
    s.addEventListener("pointerup", () => { drag = null; });
    s.addEventListener("wheel", (e) => { if (!e.ctrlKey && !e.altKey) return; e.preventDefault(); st.zoom = Math.max(0.5, Math.min(2.5, st.zoom * (e.deltaY < 0 ? 1.1 : 0.9))); applyCamera(false); }, { passive: false });
    window.addEventListener("resize", () => applyCamera(false));
  }

  // ------------------------------------------------------------------------------------------------------------
  // Niveau affiché (carte ou puce) et sélection.
  // Niveaux de la vue, du plus grand au plus petit : fil d'Ariane et cartouche de la planche (feuille, échelle,
  // source de ce qui est dessiné).
  // Deux branches : physique (carte → FPGA → tuile → LUT → transistors → silicium) et logique (carte → processeur
  // → bits d'un bloc).  w, h : taille de la planche ; cam : inclinaison et rotation par défaut.
  const LEVELS = {
    board: { name: "Carte ECP5-5G EVN", scale: "carte", src: "schéma", w: 900, h: 520, cam: [56, -24] },
    fpga: { name: "FPGA ECP5", scale: "tuiles", src: "nextpnr", w: 1024, h: 784, cam: [0, 0] },
    tile: { name: "Tuile", scale: "tranches", src: "nextpnr", w: 900, h: 620, cam: [0, 0] },
    lut: { name: "LUT", scale: "porte", src: "nextpnr", w: 900, h: 620, cam: [0, 0] },
    cmos: { name: "Transistors", scale: "transistors", src: "illustratif", w: 900, h: 600, cam: [0, 0] },
    si: { name: "Silicium", scale: "coupe", src: "illustratif", w: 900, h: 560, cam: [0, 0] },
    die: { name: "Processeur p4mm", scale: "blocs", src: "Verilator", w: 1000, h: 600, cam: [56, -24] },
    bits: { name: "Bits", scale: "bascules", src: "Verilator", w: 900, h: 640, cam: [0, 0] },
  };
  if (LANG === "en") Object.entries({ board: ["ECP5-5G EVN board", "board", "diagram"], fpga: ["ECP5 FPGA", "tiles"], tile: ["Tile", "slices"],
    lut: ["LUT", "gate"], cmos: ["Transistors", "transistors", "illustrative"], si: ["Silicon", "cross-section", "illustrative"],
    die: ["Processor p4mm", "blocks"], bits: ["Bits", "flip-flops"] }).forEach(([k, [n, sc, src]]) => Object.assign(LEVELS[k], { name: n, scale: sc }, src ? { src } : {}));
  const PARENT = { fpga: "board", tile: "fpga", lut: "tile", cmos: "lut", si: "cmos", die: "board", bits: "die" };
  function chainOf(l) { const c = [l]; while (PARENT[c[0]]) c.unshift(PARENT[c[0]]); return c; }
  function renderSheet() {
    const c = chainOf(st.level), LV = LEVELS[st.level];
    $("v3-crumb").innerHTML = c.map((l, i) => i < c.length - 1 ?
      `<button type="button" data-lvl="${l}">${LEVELS[l].name}</button><span aria-hidden="true">›</span>` : `<b>${levelTitle(l)}</b>`).join("");
    $("v3-cart").innerHTML = `<div>${LANG === "en" ? "Level" : "Niveau"}<b>${c.length}</b></div><div>${LANG === "en" ? "Scale" : "Échelle"}<b>${LV.scale}</b></div><div>Source<b>${LV.src}</b></div>`;
  }
  function levelTitle(l) {
    if (l === "tile" && st.tile) return `${L("Tuile", "Tile")} R${st.tile.r}C${st.tile.c}`;
    if (l === "lut" && st.lut) return `LUT ${"ABCD"[st.lut.s]}.K${st.lut.k}`;
    if (l === "bits" && st.sel) return `Bits · ${(PARTS[st.sel] || {}).t || st.sel}`;
    return LEVELS[l].name;
  }
  // Centre d'un composant dans les coordonnées de la scène (zoom par double-clic).
  function partCenter(id) {
    if (st.level === "die") return DIE_BLOCKS.some((b) => b.id === id) ? center(id) : null;
    const p = BOARD_PARTS.find((b) => b.id === id);
    if (p) return { x: p.x + p.w / 2, y: p.y + p.d / 2 };
    return { leds: { x: 724, y: 432 }, bulb: { x: 975, y: -30 }, pc: { x: 90, y: 600 } }[id] || null;
  }
  function setLevel(level) {
    if (st.level === level) return;
    const w = $("v3-world");
    w.classList.add("leaving");
    const was = st.level;
    st.level = level; st.focus = null;
    // inclinaison par défaut du niveau, sauf entre la carte et la puce (on garde celle de l'utilisateur)
    if (!((was === "board" || was === "die") && (level === "board" || level === "die"))) {
      [st.rotX, st.rotZ] = LEVELS[level].cam; st.zoom = 1;
    }
    setTimeout(() => {
      ({ board: buildBoard, die: buildDie, fpga: buildFpga, tile: buildTile, lut: buildLut, cmos: buildCmos, si: buildSi, bits: buildBits })[level](w);
      w.classList.remove("leaving");
      $("v3-level").textContent = level === "board" ? L("Entrer dans la puce", "Enter the chip") : L("Revenir à la carte", "Back to the board");
      renderSheet();
      applyCamera(true); render();
      if (!["board", "die"].includes(level) && st.mode === "explorer") showLevelInfo(level);
    }, 260);
  }
  function select(id) {
    st.sel = id;
    document.querySelectorAll("#v3-world [data-part]").forEach((b) => b.classList.toggle("sel", b.dataset.part === id));
    if (st.mode === "explorer" || st.mode === "live") showInfo(id);
  }
  // Fidélité de ce qu'affiche la vue : m = mesuré (lu dans la simulation du Verilog), c = calculé (reconstruit
  // exactement à partir du mesuré), i = illustratif (schéma, ou déduit sans observation).
  const FID = { m: ["mesuré", "lu dans la simulation du Verilog"], c: ["calculé", "reconstruit exactement à partir de ce qui est mesuré"],
    i: ["illustratif", "schéma, ou déduit sans observation"],
    r: ["configuration", "lu dans la configuration du FPGA écrite par nextpnr (le placement-routage)"] };
  if (LANG === "en") Object.assign(FID, { m: ["measured", "read in the Verilog simulation"], c: ["computed", "rebuilt exactly from what is measured"],
    i: ["illustrative", "diagram, or inferred without observation"], r: ["configuration", "read in the FPGA configuration written by nextpnr (place and route)"] });
  const fid = (k) => `<span class="fid fid-${k}" title="${FID[k][1]}">${FID[k][0]}</span>`;
  // Ce que la vue montre de chaque composant, et d'où cela vient.
  const PART_FID = {
    fpga: ["i", "Le boîtier est dessiné ; ce qu'il contient, le processeur et system.v, est simulé (entrez dans la puce)."],
    osc: ["i", "Non simulé : la simulation avance d'un cycle d'horloge à la fois, sans fréquence."],
    ftdi: ["c", "La puce USB n'est pas simulée. La trame série affichée est calculée à partir de l'octet écrit sur le port (27 cycles par bit, comme l'émetteur du system.v simulé ; sur la carte, 13 cycles à 1,5 MHz pour 115 200 bauds)."],
    usb: ["i", "Dessiné : le câble et la prise ne sont pas simulés."],
    pc: ["c", "Le PC n'est pas simulé. Le texte est décodé (UTF-8) à partir des octets écrits sur le port, qui eux sont mesurés."],
    leds: ["c", "État calculé à partir des écritures sur le port, selon la logique de system.v (compteur, bit 23)."],
    bulb: ["c", "État calculé à partir du bit 23 de la dernière écriture sur le port, selon system.v."],
    gpio: ["i", "Non utilisé par Aizelin : dessiné pour situer la carte."], flash: ["i", "Non utilisée : dessinée."],
    pmod: ["i", "Dessiné : aucun programme ne s'en sert ; il peut porter la liaison série (UART_PIN=C6)."],
    pwr: ["i", "Dessinée."], sma: ["i", "Non utilisés : dessinés."],
    rf: ["c", "Valeurs rejouées à partir des écritures enregistrées au retrait ; les registres lus (en bleu) sont déduits de l'instruction décodée."],
    bus: ["m", "Chaque requête (adresse, donnée, lecture ou écriture) est enregistrée à son cycle sur le bus de system.v."],
    ram: ["m", "Accès enregistrés sur le bus ; le contenu de la RAM est rejoué à partir des écritures."],
    port: ["m", "Écritures enregistrées sur le bus à l'adresse 0x1001200c."],
    spi: ["m", "Accès enregistrés sur le bus (aucun dans les programmes fournis)."], clint: ["m", "Accès enregistrés sur le bus."],
  };
  if (LANG === "en") Object.assign(PART_FID, {
    fpga: ["i", "The package is drawn; what it contains, the processor and system.v, is simulated (enter the chip)."],
    osc: ["i", "Not simulated: the simulation advances one clock cycle at a time, without a frequency."],
    ftdi: ["c", "The USB chip is not simulated. The serial frame shown is computed from the byte written to the port (27 cycles per bit, like the transmitter of the simulated system.v; on the board, 13 cycles at 1.5 MHz for 115,200 baud)."],
    usb: ["i", "Drawn: the cable and socket are not simulated."],
    pc: ["c", "The PC is not simulated. The text is decoded (UTF-8) from the bytes written to the port, which are measured."],
    leds: ["c", "State computed from the writes to the port, following the logic of system.v (counter, bit 23)."],
    bulb: ["c", "State computed from bit 23 of the last write to the port, following system.v."],
    gpio: ["i", "Not used by Aizelin: drawn to place the board."], flash: ["i", "Not used: drawn."],
    pmod: ["i", "Drawn: no program uses it; it can carry the serial line (UART_PIN=C6)."],
    pwr: ["i", "Drawn."], sma: ["i", "Not used: drawn."],
    rf: ["c", "Values replayed from the writes recorded at retirement; the registers read (in blue) are inferred from the decoded instruction."],
    bus: ["m", "Every request (address, data, read or write) is recorded at its cycle on the bus of system.v."],
    ram: ["m", "Accesses recorded on the bus; the contents of the RAM are replayed from the writes."],
    port: ["m", "Writes recorded on the bus at address 0x1001200c."],
    spi: ["m", "Accesses recorded on the bus (none in the programs provided)."], clint: ["m", "Accesses recorded on the bus."] });
  const DIE_FID = ["m", L("Ce bloc s'allume quand une règle de p4mm qui le concerne tire à ce cycle, lue dans le Verilog simulé ; ce qu'il affiche vient des files et des retraits enregistrés. La disposition des blocs, elle, est un schéma.",
    "This block lights up when a rule of p4mm that concerns it fires at this cycle, read in the simulated Verilog; what it shows comes from the recorded queues and retirements. The layout of the blocks, however, is a diagram.")];
  function showInfo(id) {
    const p = PARTS[id];
    if (!p) return;
    let h = `<h3>${p.t}</h3><p class="one">${p.one}</p>`;
    const pf = PART_FID[id] || (DIE_BLOCKS.some((b) => b.id === id) ? DIE_FID : null);
    if (pf) h += `<h4>${L("Ce que montre la vue", "What the view shows")}</h4><p>${fid(pf[0])} ${pf[1]}</p>`;
    if (p.how) h += `<h4>${L("Comment ça marche", "How it works")}</h4><p>${p.how}</p>`;
    if (p.aiz) h += `<h4>${L("Dans Aizelin", "In Aizelin")}</h4><p>${linkProofs(escapeHtml(p.aiz))}</p>`;
    if (p.proof) h += `<h4>${L("Prouvé ou non", "Proved or not")}</h4><p class="prf">${linkProofs(escapeHtml(p.proof))}</p>`;
    if (p.enter) h += `<p class="v3-fbtns"><button type="button" class="primary" data-go="die">${L("Entrer : le processeur", "Enter: the processor")}</button> <button type="button" data-lvl-go="fpga">${L("Le FPGA de l'intérieur", "The FPGA from inside")}</button></p>`;
    if (BITS_BLOCKS.includes(id) && st.level === "die") h += `<p><button type="button" data-lvl-go="bits">${L("Descendre : ses bits", "Go down: its bits")}</button></p>`;
    $("v3-info").innerHTML = h;
  }

  // ------------------------------------------------------------------------------------------------------------
  // Activité au cycle c, tirée de la trace : règles (fenêtre du pipeline), retraits, accès au bus, caractères.
  function at(arr, c) { const i = lowerBound(arr, c); return i < arr.length && arr[i] === c ? i : -1; }
  function activity(T, c) {
    const on = {}, notes = [];
    const add = (ids, v) => { for (const id of ids) on[id] = Math.max(on[id] || 0, v); };
    const i = T.P.cyc.length ? c - T.P.cyc[0] : -1;
    const inWin = i >= 0 && i < T.P.cyc.length && T.P.cyc[i] === c;
    if (inWin && T.P.rules[i] >= 0) {
      const m = T.P.rules[i];
      for (let b = 0; b < RULE_BLOCKS.length; b++) if (m >> b & 1) { add(RULE_BLOCKS[b], 1); if (b !== 23) notes.push(RULES[b][0]); }
    }
    for (let r = lowerBound(T.R.cyc, c); r < T.n && T.R.cyc[r] === c; r++) {
      const kd = T.R.kind[r];
      add(kd >= 5 ? ["wb", "csr", "pc_"] : T.R.rd[r] > 0 ? ["wb", "rf"] : ["wb"], 1);
      if (!inWin) notes.push(KIND_RULE[kd]);
    }
    const busHit = (a, w) => {
      add(["bus"], 1);
      if (a < RAM_BYTES) add(["ram"], 1);
      else if (a === 0x1001200c) add(["port"], 1);
      else if (a >= 0x10024000 && a < 0x10025000) add(["spi"], 1);
      else if (a >= 0x02000000 && a < 0x02010000) add(["clint"], 1);
      if (c < 4120 && !w && a < RAM_BYTES) add(["imem"], 0.8);
    };
    let j = at(T.W.cyc, c); if (j >= 0) for (; j < T.W.cyc.length && T.W.cyc[j] === c; j++) busHit(T.W.addr[j], true);
    j = at(T.Rd.cyc, c); if (j >= 0) for (; j < T.Rd.cyc.length && T.Rd.cyc[j] === c; j++) busHit(T.Rd.addr[j], false);
    if (at(T.C.cyc, c) >= 0) notes.push("caractère");
    if (at(T.D.cyc, c) >= 0) on.wrong = 1;
    return { on, notes, inWin, i };
  }
  function glowAt(T, t) {
    const g = {};
    for (let d = 0; d < 4; d++) {
      if (t - d < 0) break;
      const a = activity(T, t - d), f = Math.pow(0.45, d);
      for (const id in a.on) g[id] = Math.max(g[id] || 0, a.on[id] * f);
    }
    return g;
  }

  // ------------------------------------------------------------------------------------------------------------
  // Rendu.
  function render() {
    const T = S.T; if (!T || $("v3").hidden) return;
    const t = S.cyc !== null ? S.cyc : timeOf(T, S.k);
    $("v3-cyc").textContent = nf(t);
    renderCode(T, t);
    if (st.level === "board") renderBoard(T, t); else if (st.level === "die") renderDie(T, t); else if (st.level === "bits") renderBits(T, t);
    if (st.mode === "live") renderLive(T, t);
    if (st.mode === "follow" && !st.follow) startFollow();
  }
  // Code en mémoire (image chargée au démarrage) autour de l'instruction courante : dans la fenêtre du pipeline,
  // chaque instruction en vol porte le nom de son étage ; ailleurs, la dernière instruction terminée est marquée.
  function renderCode(T, t) {
    const i = T.P.cyc.length ? t - T.P.cyc[0] : -1, inWin = i >= 0 && i < T.P.cyc.length && T.P.cyc[i] === t;
    const tags = new Map(), tag = (pc, s) => { if (!tags.has(pc)) tags.set(pc, []); tags.get(pc).push(s); };
    const k = S.k, last = k > 0 ? T.R.pc[k - 1] : 0;
    let center = last;
    if (inWin) {
      tag(T.P.fpc[i], L("adresse lue", "fetch address"));
      L(["dans f2d", "dans d2e", "dans e2w", "attend la mémoire"], ["in f2d", "in d2e", "in e2w", "waits for memory"]).forEach((s, q) => { const e = T.P.slots[i][q]; if (e) tag(e.pc, s); });
      const e = T.P.slots[i][2] || T.P.slots[i][1]; if (e) center = e.pc;
    }
    if (k > 0) tag(last, L("terminée", "done"));
    const lo = Math.max(0, (center >>> 2) - 4) * 4;
    let h = "";
    for (let a = lo; a < lo + 36 && a < RAM_BYTES; a += 4) {
      const w = T.img[a >>> 2], lab = T.labels.get(a), tg = tags.get(a) || [];
      if (lab) h += `<li class="lab">${escapeHtml(lab)} :</li>`;
      const r = regionOf(a), num = r && CLASS_ORDER.includes(r.cls) ? `${L("n°", "no.")} ${((a - r.lo) >>> 2) + 1}` : hex(a, 4);
      const txtc = !w ? "—" : S.beginner ? plain(decode(w, a), null, plainCtx(T)) : decode(w, a).text;
      h += `<li class="${tg.length ? "on" : ""}${a === last && k > 0 ? " last" : ""}"><span class="a">${S.beginner ? num : hex(a, 4)}</span>` +
        `<code${S.beginner ? ' class="plain"' : ""}>${escapeHtml(txtc)}</code>${tg.map((s) => `<span class="tg">${s}</span>`).join("")}</li>`;
    }
    $("v3-codelist").innerHTML = h;
    $("v3-codesub").textContent = (T.prog ? `${T.source || T.prog.name} · ` : L("image vérifiée · ", "verified image · ")) +
      (inWin ? L("les étiquettes donnent l'étage de chaque instruction à ce cycle", "the tags give the stage of each instruction at this cycle") :
        L("dernière instruction terminée en surbrillance", "last finished instruction highlighted"));
  }
  function lastPortWrite(T, t) {
    let j = upperBound(T.W.cyc, t) - 1;
    for (; j >= 0; j--) if (T.W.addr[j] === 0x1001200c) return { j, data: T.W.data[j] };
    return null;
  }
  // Trame série 8N1 de l'octet écrit au cycle wc : bit de départ (0), 8 bits de poids faible d'abord, bit d'arrêt
  // (1), 27 cycles par bit (scripts/add-uart.py) ; un octet écrit pendant une trame serait perdu sur la carte.
  function renderSerial(T, t, pw) {
    const ser = document.querySelector("#v3-world .v3-serial"); if (!ser) return;
    const dt = pw ? t - T.W.cyc[pw.j] : -1;
    if (pw && dt >= 0 && dt < 270) {
      const ch = (pw.data >>> 16) & 0xff, cur = Math.floor(dt / 27);
      const bits = [0]; for (let k = 0; k < 8; k++) bits.push((ch >> k) & 1); bits.push(1);
      ser.innerHTML = `<b>UART</b><span>0x${hex(ch, 2)}${ch >= 32 && ch < 127 ? ` « ${escapeHtml(String.fromCharCode(ch))} »` : ""}</span>` +
        `<span class="bits">${bits.map((b, k) => `<i class="${k === cur ? "now" : ""}${k === 0 || k === 9 ? " fr" : ""}">${b}</i>`).join("")}</span>` +
        `<span class="muted">bit ${cur + 1}/10</span>`;
      ser.classList.add("on");
    } else { ser.innerHTML = `<b>UART</b><span>${L("ligne au repos (niveau 1)", "line idle (level 1)")}</span>`; ser.classList.remove("on"); }
  }
  function renderBoard(T, t) {
    const pw = lastPortWrite(T, t);
    renderSerial(T, t, pw);
    let cnt = 0;
    if (pw) { for (let j = 0; j <= pw.j; j++) if (T.W.addr[j] === 0x1001200c) cnt++; }
    const led = [];
    for (let b = 0; b < 6; b++) led[b] = !((cnt >> b) & 1);
    led[6] = false; led[7] = pw ? !((pw.data >>> 23) & 1) : true;
    document.querySelectorAll("#v3-world .v3-led").forEach((l) => l.classList.toggle("on", led[+l.dataset.i]));
    const bulbOn = pw ? !!((pw.data >>> 23) & 1) : false;
    const bulb = document.querySelector("#v3-world .v3-bulb"); if (bulb) bulb.classList.toggle("on", bulbOn);
    // terminal du PC : les octets reçus jusqu'au cycle t, lus en UTF-8 ; les octets de commande ne s'affichent pas
    const n = upperBound(T.C.cyc, t);
    const s = bytesText(T.C.code, Math.max(0, n - 160), n);
    const term = $("v3-term"); if (term) term.textContent = s.split("\n").slice(-4).join("\n");
    const recent = n > 0 && t - T.C.cyc[n - 1] < 60;
    document.querySelectorAll('#v3-world [data-part="ftdi"], #v3-world [data-part="usb"]').forEach((b) => b.classList.toggle("act", recent));
    const f = document.querySelector('#v3-world [data-part="fpga"]'); if (f) f.classList.toggle("act", st.mode === "live");
  }
  function renderDie(T, t) {
    const g = st.mode === "live" ? glowAt(T, t) : {};
    document.querySelectorAll("#v3-world .v3-box[data-part]").forEach((b) => {
      const v = g[b.dataset.part] || 0;
      b.style.setProperty("--glow", v.toFixed(2)); b.classList.toggle("act", v > 0.3);
    });
    document.querySelectorAll("#v3-world .v3-wires path[data-w]").forEach((p) => {
      const [a, b] = p.dataset.w.split("-");
      p.classList.toggle("hot", (g[a] || 0) > 0.3 && (g[b] || 0) > 0.3);
    });
    // contenu des files dans la fenêtre du pipeline
    const i = T.P.cyc.length ? t - T.P.cyc[0] : -1, inWin = i >= 0 && i < T.P.cyc.length && T.P.cyc[i] === t;
    const slots = inWin ? T.P.slots[i] : [null, null, null, null];
    ["f2d", "d2e", "e2w", "wb"].forEach((id, s) => {
      const sl = document.querySelector(`#v3-world [data-part="${id}"] .slot`); if (!sl) return;
      const e = slots[s];
      sl.textContent = e ? decode(e.inst, e.pc).text.split(" ")[0] + " @" + hex(e.pc, 3) : "";
      sl.dataset.pc = e ? e.pc : "";
    });
    // ce que chaque bloc manipule à ce cycle
    const D = dieData(T, t, inWin ? i : -1);
    for (const id of DATA_BLOCKS) {
      const s = document.querySelector(`#v3-world [data-part="${id}"] .dinfo`); if (s) s.textContent = D.txt[id] || "";
    }
    const regs = regsAt(T, S.k);
    document.querySelectorAll("#v3-world .regs32 i").forEach((c) => {
      const r = +c.dataset.r;
      c.classList.toggle("w", D.rfW.has(r)); c.classList.toggle("r", D.rfR.has(r) && !D.rfW.has(r));
      c.title = `x${r} ${ABI[r]} = 0x${hex(regs[r])}`;
    });
  }
  // Données manipulées au cycle t, lues dans la trace : adresse lue (pc), instruction décodée et exécutée (files
  // f2d et d2e quand leur règle tire), registres lus au décodage et écrits au retrait, dernier accès au bus (sur
  // 40 cycles), octet envoyé au port.  Hors de la fenêtre du pipeline (pi = -1), seuls retraits et bus sont connus.
  function dieData(T, t, pi) {
    const txt = {}, rfW = new Set(), rfR = new Set(), sh = (e) => decode(e.inst, e.pc).text;
    // débutant : lieux et nombres en mots ; expert : hexadécimal
    const num = (v) => S.beginner ? dec(v) : `0x${hex(v)}`;
    const short = (a) => {
      if (!S.beginner) return `0x${hex(a)}`;
      if (a === 0x1001200c) return "port";
      const r = regionOf(a);
      if (r && CLASS_ORDER.includes(r.cls)) return `instr. ${L("n°", "no.")} ${((a - r.lo) >>> 2) + 1}`;
      if (r && r.stack) return `${L("pile", "stack")} −${r.hi - a}`;
      return r ? `${r.name} +${a - r.lo}` : dec(a);
    };
    if (pi >= 0) {
      const m = T.P.rules[pi] >= 0 ? T.P.rules[pi] : 0, sl = T.P.slots[pi];
      txt.pc_ = S.beginner ? short(T.P.fpc[pi]) : L(`adresse 0x${hex(T.P.fpc[pi], 4)}`, `address 0x${hex(T.P.fpc[pi], 4)}`);
      if (m & 0xf0) txt.imem = L("copie du programme depuis la RAM", "copy of the program from the RAM");
      else if (m & 1) txt.imem = S.beginner ? `${L("lit", "reads")} ${short(T.P.fpc[pi])}` : `${L("lecture", "fetch")} 0x${hex(T.P.fpc[pi], 4)}`;
      if ((m >> 8) & 7 && sl[0]) { const d = decode(sl[0].inst, sl[0].pc); txt.dec = sh(sl[0]); d.uses.forEach((r) => r > 0 && rfR.add(r)); }
      if ((m >> 11) & 3 && sl[1]) txt.exe = sh(sl[1]);
    }
    for (let r = lowerBound(T.R.cyc, t); r < T.n && T.R.cyc[r] === t; r++) {
      if (T.R.irq[r]) { txt.wb = L("remplacée par une interruption", "replaced by an interrupt"); txt.csr = L("interruption : vers le gestionnaire", "interrupt: to the handler"); continue; }
      if (T.R.rd[r] > 0) { rfW.add(T.R.rd[r]); txt.wb = `${ABI[T.R.rd[r]]} ← ${num(T.R.val[r])}`; }
      else txt.wb = `${decode(T.R.inst[r], T.R.pc[r]).text.split(" ")[0]} ${L("terminé", "done")}`;
      const d = decode(T.R.inst[r], T.R.pc[r]);
      if (T.R.kind[r] >= 5) txt.csr = L("accès refusé : trap", "access refused: trap");
      else if (d.cls === "csr" || d.cls === "system") txt.csr = d.text;
    }
    // dernier accès au bus dans les 40 derniers cycles
    const w = upperBound(T.W.cyc, t) - 1, rd = upperBound(T.Rd.cyc, t) - 1;
    const wt = w >= 0 ? T.W.cyc[w] : -1, rt = rd >= 0 ? T.Rd.cyc[rd] : -1;
    if (Math.max(wt, rt) > t - 40 && Math.max(wt, rt) >= 0) {
      const isW = wt >= rt, a = isW ? T.W.addr[w] : T.Rd.addr[rd];
      txt.bus = isW ? `${L("écrit", "writes")} ${short(a)} ← ${num(T.W.data[w])}` : `${L("lit", "reads")} ${short(a)}`;
      if (a < RAM_BYTES) txt.ram = isW ? `${short(a)} ← ${num(T.W.data[w])}` : `${L("lit", "reads")} ${short(a)}`;
      else if (a === 0x1001200c && isW) { const ch = (T.W.data[w] >>> 16) & 0xff; txt.port = `${L("octet", "byte")} 0x${hex(ch, 2)}` + (ch >= 32 && ch < 127 ? L(` « ${String.fromCharCode(ch)} »`, ` “${String.fromCharCode(ch)}”`) : ""); }
    }
    return { txt, rfW, rfR };
  }
  function renderLive(T, t) {
    const a = activity(T, t);
    const names = a.notes.length ? [...new Set(a.notes)].map((r) => {
      const k = RULES.findIndex((x) => x[0] === r);
      return k >= 0 ? `<li><code>${r}</code> <span class="muted">${RULES[k][1]}</span></li>` : `<li>${escapeHtml(r === "caractère" ? L("un caractère part sur le port de sortie", "a character goes out on the output port") : r)}</li>`;
    }).join("") : `<li class="muted">${L("aucune règle visible à ce cycle", "no rule visible at this cycle")}${a.inWin ? "" : L(" (hors de la fenêtre du pipeline, seuls les retraits, les accès au bus et les caractères sont enregistrés)", " (outside the pipeline window, only retirements, bus accesses and characters are recorded)")}</li>`;
    $("v3-livelist").innerHTML = names;
    $("v3-livewin").textContent = a.inWin ? L("dans la fenêtre du pipeline : toutes les règles du cycle sont enregistrées", "inside the pipeline window: all the rules of the cycle are recorded") :
      T.P.cyc.length ? L(`hors de la fenêtre du pipeline (cycles ${nf(T.P.cyc[0])} à ${nf(T.P.cyc[T.P.cyc.length - 1])})`, `outside the pipeline window (cycles ${nf(T.P.cyc[0])} to ${nf(T.P.cyc[T.P.cyc.length - 1])})`) :
        L("cette trace n'enregistre pas le pipeline", "this trace does not record the pipeline");
  }

  // ------------------------------------------------------------------------------------------------------------
  // Lecture cycle par cycle (mode Temps réel).
  function tick(ts) {
    if (st.playing && S.T) {
      const dt = st.last ? (ts - st.last) / 1000 : 0; st.acc += dt * st.rate;
      const n = Math.floor(st.acc); st.acc -= n;
      if (n > 0) {
        const t0 = S.cyc !== null ? S.cyc : timeOf(S.T, S.k);
        let t = t0 + n;
        // arrêts demandés : premier caractère émis ou première entrée en trap dans ]t0, t]
        const stopAt = nextStop(S.T, t0, t);
        if (stopAt >= 0) { t = stopAt; livePlay(false); }
        if (t >= S.T.cycles) livePlay(false); else seekCycle(t);
      }
    }
    st.last = ts;
    if (st.playing) requestAnimationFrame(tick);
  }
  // Cycle du premier événement demandé dans ]a, b] (cases « s'arrêter sur… »), ou -1.  Trap : retrait à l'entrée
  // du gestionnaire, trap_entry (0x100) dans l'image vérifiée, l'adresse écrite dans mtvec pour un programme nu.
  function nextStop(T, a, b) {
    let best = -1;
    if ($("v3-stopc").checked) { const i = upperBound(T.C.cyc, a); if (i < T.C.cyc.length && T.C.cyc[i] <= b) best = T.C.cyc[i]; }
    if ($("v3-stopt").checked) {
      const at = T.prog ? T.mtvec : 0x100;
      for (let j = upperBound(T.R.cyc, a); j < T.n && T.R.cyc[j] <= b; j++)
        if (T.R.pc[j] === at) { if (best < 0 || T.R.cyc[j] < best) best = T.R.cyc[j]; break; }
    }
    return best;
  }
  function livePlay(on) {
    st.playing = on; st.last = 0; st.acc = 0;
    $("v3-play").textContent = on ? "⏸ pause" : L("▶ lecture cycle par cycle", "▶ play cycle by cycle");
    if (on) { stop(); requestAnimationFrame(tick); }
  }

  // ------------------------------------------------------------------------------------------------------------
  // Suivre une instruction : trajet reconstruit depuis la trace.
  function interval(T, stage, pc, inst, before) {
    // dernière occupation de l'étage par (pc, inst) avant le cycle `before`, dans la fenêtre du pipeline
    const P = T.P; if (!P.cyc.length) return null;
    let c = Math.min(before, P.cyc[P.cyc.length - 1]);
    const lo = Math.max(P.cyc[0], before - 120);
    const match = (cc) => { const e = P.slots[cc - P.cyc[0]][stage]; return e && e.pc === pc && e.inst === inst; };
    while (c >= lo && !match(c)) c--;
    if (c < lo) return null;
    let a = c; while (a - 1 >= lo && match(a - 1)) a--;
    return { a, b: c };
  }
  function journey(T, j) { if (LANG === "en") return journeyEn(T, j);
    const pc = T.R.pc[j], inst = T.R.inst[j], rc = T.R.cyc[j], kind = T.R.kind[j], d = decode(inst, pc);
    const regs = regsAt(T, j), cy = (x) => x ? (x.a === x.b ? `cycle ${x.a.toLocaleString("fr-FR")}` : `cycles ${x.a.toLocaleString("fr-FR")} à ${x.b.toLocaleString("fr-FR")}`) : "";
    const st2 = interval(T, 3, pc, inst, rc), e2w = interval(T, 2, pc, inst, st2 ? st2.a : rc);
    const d2e = e2w ? interval(T, 1, pc, inst, e2w.a - 1) : null, f2d = d2e ? interval(T, 0, pc, inst, d2e.a - 1) : null;
    const steps = [];
    // fidélité de chaque étape (fid) : m = cycle ou valeur lus dans la trace, c = reconstruit exactement à partir de
    // la trace (rejeu des registres, décodage d'un octet), i = déduit du type de l'instruction, sans observation
    const S_ = (id, title, text, when, fd) => steps.push({ id, title, text, when, fid: fd || (when ? "m" : "c") });
    // débutant : lieux, nombres en décimal, instruction dite en français ; expert : hexadécimal et assembleur
    const B = S.beginner, ctx = plainCtx(T), VA = (v) => B ? decv(v) : `0x${hex(v)}`;
    const A_ = (a) => B ? aLieu(placeOf(T, a)) : `à 0x${hex(a)}`, D_ = (a) => B ? deLieu(placeOf(T, a)) : `de 0x${hex(a)}`;
    S_("pc_", "Adresse", B ? `Le compteur ordinal désigne ${placeOf(T, pc)} et en demande le contenu à la mémoire programme.` :
      `Le compteur ordinal envoie l'adresse 0x${hex(pc)} à la mémoire programme.`, f2d ? `cycle ${(f2d.a - 1).toLocaleString("fr-FR")}` : "");
    S_("imem", "Lecture", B ? `La mémoire programme rend l'instruction : « ${plain(d, null, ctx)} » (en assembleur : ${d.text}).` :
      `La mémoire programme rend le mot 0x${hex(inst)} : c'est l'instruction « ${d.text} ».`, f2d ? `cycle ${f2d.a.toLocaleString("fr-FR")}` : "");
    if (f2d) S_("f2d", "Attente", "Le mot attend son tour dans la file f2d.", cy(f2d));
    const ops = d.uses.filter((r) => r > 0).map((r) => `${ABI[r]} = ${VA(regs[r])}`);
    S_("dec", "Décodage", `Le décodeur reconnaît « ${d.mn || d.text} »` + (ops.length ? ` et lit ${ops.join(", ")} dans le banc de registres.` : "."), d2e ? `${cy(d2e)} (dans d2e)` : "");
    if (ops.length) S_("rf", "Opérandes", `Les registres ${d.uses.filter((r) => r > 0).map((r) => ABI[r]).join(", ")} sont lus.`, "", "c");
    S_("exe", "Exécution", B ? plain(d, regs, ctx).replace(/^./, (c) => c.toUpperCase()) + "." : explain(d, regs), e2w ? `${cy(e2w)} (dans e2w)` : "");
    const mem = d.cls === "load" || d.cls === "store";
    if (mem || kind >= 5) {
      const addr = (regs[d.rs1] + (d.imm | 0)) >>> 0;
      S_("csr", "Protection", kind >= 5 ? `La PMP refuse l'accès ${A_(addr)} : trap, le processeur part au gestionnaire (mtvec), le noyau reprend la main.` :
        `La PMP vérifie que l'accès ${A_(addr)} est permis.`, "", kind >= 5 ? "m" : "i");
      if (kind < 5) {
        const lo = e2w ? e2w.a : rc - 40, arr = d.cls === "store" ? T.W : T.Rd;
        let m = -1; for (let q = lowerBound(arr.cyc, lo); q < arr.cyc.length && arr.cyc[q] <= rc; q++) if (arr.addr[q] === addr) { m = q; break; }
        const when = m >= 0 ? `cycle ${arr.cyc[m].toLocaleString("fr-FR")}` : "";
        S_("bus", "Bus", B ? (d.cls === "store" ? `Le processeur demande au bus d'écrire ${addr === 0x1001200c ? "vers le port de sortie" : `${dec(regs[d.rs2])} dans ${placeOf(T, addr)}`}.` : `Le processeur demande au bus de lire ${placeOf(T, addr)}.`) :
          d.cls === "store" ? `Requête d'écriture sur le bus : adresse 0x${hex(addr)}, donnée 0x${hex(regs[d.rs2])}.` : `Requête de lecture sur le bus : adresse 0x${hex(addr)}.`, when);
        if (addr === 0x1001200c) {
          const ch = (regs[d.rs2] >>> 16) & 0xff;
          let cnt = 0; if (m >= 0) for (let q = 0; q <= m; q++) if (T.W.addr[q] === 0x1001200c) cnt++;
          // ce que le terminal (UTF-8) fait de l'octet : caractère, retour à la ligne, morceau d'accent, rien
          const prev = cnt >= 2 ? T.C.code[cnt - 2] : 0, ox = `0x${hex(ch, 2)}`;
          const term = ch === 10 ? "Le terminal du PC passe à la ligne." :
            ch >= 32 && ch < 127 ? `Le terminal du PC affiche « ${String.fromCharCode(ch)} ».` :
            ch >= 0xc2 && ch <= 0xf4 ? `Le terminal du PC reçoit ${ox}, premier octet d'un caractère accentué (UTF-8) : il l'affichera avec l'octet suivant.` :
            ch >= 0x80 && ch < 0xc0 && prev >= 0xc2 && prev <= 0xdf ? `Le terminal du PC complète le caractère « ${new TextDecoder().decode(new Uint8Array([prev, ch]))} » (deux octets en UTF-8).` :
            `L'octet ${ox} n'est pas un caractère : le terminal du PC n'affiche rien.`;
          S_("port", "Port", `Le port de sortie reçoit l'octet ${ox}${ch >= 32 && ch < 127 ? ` (« ${String.fromCharCode(ch)} »)` : ""} dans les bits 23..16.`, when, "m");
          S_("ftdi", "Liaison série", `Sur la carte, system.v envoie l'octet bit par bit sur la ligne série vers la puce USB FT2232H.`, "");
          S_("pc", "PC", term, "");
          // même écriture : LED et ampoule (system.v : ampoule = bit 23, LED 7 = son inverse, LED 0 à 5 = compteur inversé)
          const b23 = (regs[d.rs2] >>> 23) & 1, bits = (~cnt & 63).toString(2).padStart(6, "0");
          S_("leds", "LED", `La même écriture fait avancer le compteur des LED : ${cnt} écriture${cnt > 1 ? "s" : ""} sur le port` +
            (cnt >= 64 ? ` (compteur sur 6 bits : ${cnt} mod 64 = ${cnt & 63})` : "") + `, les LED 5 à 0 montrent son inverse (${bits}). ` +
            `Le bit 23 de la donnée vaut ${b23} : LED 7 ${b23 ? "éteinte" : "allumée"}.`, "");
          S_("bulb", "Ampoule", `L'ampoule suit le bit 23 : ${b23 ? "allumée" : "éteinte"}.`, "");
        } else S_(addr < RAM_BYTES ? "ram" : "bus", "Mémoire", d.cls === "store" ? `La RAM range la donnée ${B ? "dans " + placeOf(T, addr) : "à 0x" + hex(addr)}.` : `La RAM rend la donnée ${D_(addr)}.`, when);
      }
    }
    if ((d.cls === "csr" || d.cls === "system") && !T.R.irq[j]) S_("csr", "État privilégié", d.cls === "csr" ? "L'instruction lit ou écrit une CSR (registre de contrôle)." : "L'instruction change l'état privilégié (trap, retour de trap).", "", "i");
    const after = T.R.rd[j] > 0 ? (B ? `${ABI[T.R.rd[j]]} (${regRole(T.R.rd[j])}) reçoit ${dec(T.R.val[j])}` : `${ABI[T.R.rd[j]]} ← 0x${hex(T.R.val[j])}`) : "";
    if (T.R.irq[j]) S_("wb", "Retrait", `L'instruction est remplacée par une interruption (règle ${KIND_RULE[kind]}) : elle ne s'exécute pas et les registres ne changent pas ; le gestionnaire (mtvec) prend la main en mode M, avec mepc = 0x${hex(pc)}.`, `cycle ${rc.toLocaleString("fr-FR")}`);
    else if (!(addrIsPort(d, regs))) {
      S_("wb", "Retrait", `L'instruction se termine (règle ${KIND_RULE[kind]})` + (after ? ` : ${after}.` : "."), `cycle ${rc.toLocaleString("fr-FR")}`);
      if (after) S_("rf", "Résultat", B ? `Dans le banc de registres, ${after}.` : `Le banc de registres reçoit ${after}.`, "", "m");
    } else {
      steps.splice(steps.findIndex((s) => s.id === "port") + 1, 0, { id: "wb", title: "Retrait", text: `Le rangement est acquitté (règle ${KIND_RULE[kind]}).`, when: `cycle ${rc.toLocaleString("fr-FR")}`, fid: "m" });
    }
    // les étapes de la carte (liaison série, PC, LED, ampoule) se jouent au niveau « board »
    for (const s of steps) s.level = ["ftdi", "pc", "leds", "bulb"].includes(s.id) ? "board" : "die";
    return { j, pc, d, steps, inWin: !!(e2w || d2e || f2d) };
  }
  // le même trajet, en anglais
  function journeyEn(T, j) {
    const pc = T.R.pc[j], inst = T.R.inst[j], rc = T.R.cyc[j], kind = T.R.kind[j], d = decode(inst, pc);
    const regs = regsAt(T, j), cy = (x) => x ? (x.a === x.b ? `cycle ${nf(x.a)}` : `cycles ${nf(x.a)} to ${nf(x.b)}`) : "";
    const st2 = interval(T, 3, pc, inst, rc), e2w = interval(T, 2, pc, inst, st2 ? st2.a : rc);
    const d2e = e2w ? interval(T, 1, pc, inst, e2w.a - 1) : null, f2d = d2e ? interval(T, 0, pc, inst, d2e.a - 1) : null;
    const steps = [];
    const S_ = (id, title, text, when, fd) => steps.push({ id, title, text, when, fid: fd || (when ? "m" : "c") });
    const B = S.beginner, ctx = plainCtx(T), VA = (v) => B ? decv(v) : `0x${hex(v)}`;
    const P_ = (a) => B ? placeOf(T, a) : `0x${hex(a)}`;
    S_("pc_", "Address", B ? `The program counter points to ${placeOf(T, pc)} and asks the program memory for its contents.` :
      `The program counter sends the address 0x${hex(pc)} to the program memory.`, f2d ? `cycle ${nf(f2d.a - 1)}` : "");
    S_("imem", "Fetch", B ? `The program memory returns the instruction: “${plain(d, null, ctx)}” (in assembly: ${d.text}).` :
      `The program memory returns the word 0x${hex(inst)}: it is the instruction “${d.text}”.`, f2d ? `cycle ${nf(f2d.a)}` : "");
    if (f2d) S_("f2d", "Waiting", "The word waits for its turn in the f2d queue.", cy(f2d));
    const ops = d.uses.filter((r) => r > 0).map((r) => `${ABI[r]} = ${VA(regs[r])}`);
    S_("dec", "Decode", `The decoder recognises “${d.mn || d.text}”` + (ops.length ? ` and reads ${ops.join(", ")} in the register file.` : "."), d2e ? `${cy(d2e)} (in d2e)` : "");
    const rd = d.uses.filter((r) => r > 0).map((r) => ABI[r]);
    if (ops.length) S_("rf", "Operands", rd.length > 1 ? `The registers ${rd.join(" and ")} are read.` : `The register ${rd[0]} is read.`, "", "c");
    S_("exe", "Execute", B ? plain(d, regs, ctx).replace(/^./, (c) => c.toUpperCase()) + "." : explain(d, regs), e2w ? `${cy(e2w)} (in e2w)` : "");
    const mem = d.cls === "load" || d.cls === "store";
    if (mem || kind >= 5) {
      const addr = (regs[d.rs1] + (d.imm | 0)) >>> 0;
      S_("csr", "Protection", kind >= 5 ? `The PMP refuses the access to ${P_(addr)}: trap, the processor goes to the handler (mtvec), the kernel takes over.` :
        `The PMP checks that the access to ${P_(addr)} is allowed.`, "", kind >= 5 ? "m" : "i");
      if (kind < 5) {
        const lo = e2w ? e2w.a : rc - 40, arr = d.cls === "store" ? T.W : T.Rd;
        let m = -1; for (let q = lowerBound(arr.cyc, lo); q < arr.cyc.length && arr.cyc[q] <= rc; q++) if (arr.addr[q] === addr) { m = q; break; }
        const when = m >= 0 ? `cycle ${nf(arr.cyc[m])}` : "";
        S_("bus", "Bus", B ? (d.cls === "store" ? `The processor asks the bus to write ${addr === 0x1001200c ? "to the output port" : `${dec(regs[d.rs2])} into ${placeOf(T, addr)}`}.` : `The processor asks the bus to read ${placeOf(T, addr)}.`) :
          d.cls === "store" ? `Write request on the bus: address 0x${hex(addr)}, data 0x${hex(regs[d.rs2])}.` : `Read request on the bus: address 0x${hex(addr)}.`, when);
        if (addr === 0x1001200c) {
          const ch = (regs[d.rs2] >>> 16) & 0xff;
          let cnt = 0; if (m >= 0) for (let q = 0; q <= m; q++) if (T.W.addr[q] === 0x1001200c) cnt++;
          const prev = cnt >= 2 ? T.C.code[cnt - 2] : 0, ox = `0x${hex(ch, 2)}`;
          const term = ch === 10 ? "The PC's terminal moves to a new line." :
            ch >= 32 && ch < 127 ? `The PC's terminal displays “${String.fromCharCode(ch)}”.` :
            ch >= 0xc2 && ch <= 0xf4 ? `The PC's terminal receives ${ox}, first byte of an accented character (UTF-8): it will display it with the next byte.` :
            ch >= 0x80 && ch < 0xc0 && prev >= 0xc2 && prev <= 0xdf ? `The PC's terminal completes the character “${new TextDecoder().decode(new Uint8Array([prev, ch]))}” (two bytes in UTF-8).` :
            `The byte ${ox} is not a character: the PC's terminal displays nothing.`;
          S_("port", "Port", `The output port receives the byte ${ox}${ch >= 32 && ch < 127 ? ` (“${String.fromCharCode(ch)}”)` : ""} in bits 23..16.`, when, "m");
          S_("ftdi", "Serial line", `On the board, system.v sends the byte bit by bit on the serial line to the FT2232H USB chip.`, "");
          S_("pc", "PC", term, "");
          const b23 = (regs[d.rs2] >>> 23) & 1, bits = (~cnt & 63).toString(2).padStart(6, "0");
          S_("leds", "LEDs", `The same write advances the LED counter: ${cnt} write${cnt > 1 ? "s" : ""} to the port` +
            (cnt >= 64 ? ` (6-bit counter: ${cnt} mod 64 = ${cnt & 63})` : "") + `, LEDs 5 to 0 show its inverse (${bits}). ` +
            `Bit 23 of the data is ${b23}: LED 7 ${b23 ? "off" : "on"}.`, "");
          S_("bulb", "Bulb", `The bulb follows bit 23: ${b23 ? "on" : "off"}.`, "");
        } else S_(addr < RAM_BYTES ? "ram" : "bus", "Memory", d.cls === "store" ? `The RAM stores the data ${B ? "in " + placeOf(T, addr) : "at 0x" + hex(addr)}.` : `The RAM returns the data from ${P_(addr)}.`, when);
      }
    }
    if ((d.cls === "csr" || d.cls === "system") && !T.R.irq[j]) S_("csr", "Privileged state", d.cls === "csr" ? "The instruction reads or writes a CSR (control register)." : "The instruction changes the privileged state (trap, return from trap).", "", "i");
    const after = T.R.rd[j] > 0 ? (B ? `${ABI[T.R.rd[j]]} (${regRole(T.R.rd[j])}) receives ${dec(T.R.val[j])}` : `${ABI[T.R.rd[j]]} ← 0x${hex(T.R.val[j])}`) : "";
    if (T.R.irq[j]) S_("wb", "Retirement", `The instruction is replaced by an interrupt (rule ${KIND_RULE[kind]}): it does not run and the registers do not change; the handler (mtvec) takes over in M mode, with mepc = 0x${hex(pc)}.`, `cycle ${nf(rc)}`);
    else if (!(addrIsPort(d, regs))) {
      S_("wb", "Retirement", `The instruction ends (rule ${KIND_RULE[kind]})` + (after ? `: ${after}.` : "."), `cycle ${nf(rc)}`);
      if (after) S_("rf", "Result", B ? `In the register file, ${after}.` : `The register file receives ${after}.`, "", "m");
    } else {
      steps.splice(steps.findIndex((s) => s.id === "port") + 1, 0, { id: "wb", title: "Retirement", text: `The store is acknowledged (rule ${KIND_RULE[kind]}).`, when: `cycle ${nf(rc)}`, fid: "m" });
    }
    for (const s of steps) s.level = ["ftdi", "pc", "leds", "bulb"].includes(s.id) ? "board" : "die";
    return { j, pc, d, steps, inWin: !!(e2w || d2e || f2d) };
  }
  function addrIsPort(d, regs) { return d.cls === "store" && ((regs[d.rs1] + (d.imm | 0)) >>> 0) === 0x1001200c; }
  function startFollow(j) {
    const T = S.T; if (!T || T.n === 0) return;
    if (j === undefined) j = Math.max(0, S.k - 1);
    st.follow = journey(T, j); st.fstep = -1;
    const f = st.follow;
    const what = escapeHtml(S.beginner ? plain(f.d, null, plainCtx(T)) : f.d.text), wher = S.beginner ? escapeHtml(placeOf(T, f.pc)) + ` (${escapeHtml(f.d.text)})` : L("adresse", "address") + ` 0x${hex(f.pc)}`;
    let h = L(`<h3>Suivre « ${what} »</h3><p class="muted small">${nf(j + 1)}ᵉ instruction exécutée, ${wher}` +
      (f.inWin ? " ; cycles lus dans la fenêtre du pipeline" : " ; hors de la fenêtre du pipeline : seul le cycle du retrait est connu, le trajet est celui de son type d'instruction"),
      `<h3>Follow “${what}”</h3><p class="muted small">instruction no. ${nf(j + 1)} executed, ${wher}` +
      (f.inWin ? "; cycles read in the pipeline window" : "; outside the pipeline window: only the cycle of the retirement is known, the path is the one of its type of instruction")) + "</p><ol class=\"v3-steps\">";
    f.steps.forEach((s, i) => { h += `<li data-i="${i}"><b>${s.title}</b> ${fid(s.fid)}${s.when ? ` <span class="when">${s.when}</span>` : ""}<br><span>${escapeHtml(s.text)}</span></li>`; });
    h += L(`</ol><p class="v3-fbtns"><button type="button" id="v3-freplay" class="primary">▶ rejouer le trajet</button> <button type="button" id="v3-fcur">suivre l'instruction courante</button></p>` +
      `<p class="muted small">Chaque étape est lue dans la trace (valeurs des registres, requêtes du bus, cycles). Le Verilog qui produit cette trace vient du modèle Kami prouvé ; le trajet affiché est observé, l'énoncé qui le couvre (KamiPrivEnd.p4mm_priv_sound) vaut pour toutes les exécutions.</p>`,
      `</ol><p class="v3-fbtns"><button type="button" id="v3-freplay" class="primary">▶ replay the path</button> <button type="button" id="v3-fcur">follow the current instruction</button></p>` +
      `<p class="muted small">Every step is read in the trace (register values, bus requests, cycles). The Verilog that produces this trace comes from the proved Kami model; the path shown is observed, the statement that covers it (KamiPrivEnd.p4mm_priv_sound) holds for every execution.</p>`);
    $("v3-info").innerHTML = linkProofs(h);
    playFollow();
  }
  function playFollow(from) {
    const f = st.follow; if (!f) return;
    cancelAnimationFrame(st.anim);
    const gen = ++st.fgen, alive = () => gen === st.fgen && st.follow === f && st.mode === "follow";
    let i = from === undefined ? 0 : from;
    const go = () => {
      if (!alive() || i >= f.steps.length) return;
      showStep(i);
      const cur = f.steps[i], nxt = f.steps[i + 1]; if (!nxt) return;
      const travel = () => { if (alive()) moveToken(route(cur.id, nxt.id, nxt.level), cur.id === nxt.id ? 500 : 750, () => { if (alive()) { i++; go(); } }); };
      // changement de niveau : on montre l'étape un instant, puis on sort de la puce (ou on y entre)
      if (nxt.level !== st.level) setTimeout(() => { if (!alive()) return; setLevel(nxt.level); setTimeout(travel, 360); }, 600);
      else travel();
    };
    if (f.steps[i].level !== st.level) { setLevel(f.steps[i].level); setTimeout(go, 360); } else go();
  }
  function showStep(i) {
    st.fstep = i;
    const s = st.follow.steps[i];
    document.querySelectorAll("#v3-info .v3-steps li").forEach((li) => li.classList.toggle("now", +li.dataset.i === i));
    // garder l'étape courante visible dans le panneau (sans faire défiler la page)
    const li = document.querySelector("#v3-info .v3-steps li.now"), pan = $("v3-info").parentElement;
    if (li && pan.scrollHeight > pan.clientHeight) {
      const r = li.getBoundingClientRect(), pr = pan.getBoundingClientRect();
      if (r.top < pr.top || r.bottom > pr.bottom) pan.scrollTo({ top: pan.scrollTop + r.top - pr.top - pr.height / 3, behavior: "smooth" });
    }
    document.querySelectorAll("#v3-world [data-part]").forEach((b) => b.classList.toggle("sel", b.dataset.part === s.id));
  }
  function moveToken(pts, ms, done) {
    const g = document.querySelector("#v3-world .tok"); if (!g) { setTimeout(done, ms); return; }
    // position le long de la ligne brisée, à vitesse constante
    const len = [0]; for (let k = 1; k < pts.length; k++) len.push(len[k - 1] + Math.hypot(pts[k].x - pts[k - 1].x, pts[k].y - pts[k - 1].y));
    const Ltot = len[len.length - 1];
    const at = (s) => { let k = 1; while (k < pts.length - 1 && len[k] < s) k++; const a = pts[k - 1], b = pts[k] || a, w = len[k] - len[k - 1] || 1, u = (s - len[k - 1]) / w; return { x: a.x + (b.x - a.x) * u, y: a.y + (b.y - a.y) * u }; };
    const big = st.level === "board";
    g.innerHTML = `<circle r="${big ? 28 : 18}" class="halo"/><circle r="${big ? 12 : 8}" class="core"/>`;
    const t0 = performance.now();
    const step = (now) => {
      const u = Math.min(1, (now - t0) / ms), e = u < 0.5 ? 2 * u * u : 1 - Math.pow(-2 * u + 2, 2) / 2;
      const p = Ltot ? at(e * Ltot) : pts[0];
      g.querySelectorAll("circle").forEach((c) => { c.setAttribute("cx", p.x); c.setAttribute("cy", p.y); });
      if (u < 1) st.anim = requestAnimationFrame(step); else done();
    };
    st.anim = requestAnimationFrame(step);
  }

  // ------------------------------------------------------------------------------------------------------------
  // Modes.
  function setMode(m) {
    st.mode = m; st.follow = null; cancelAnimationFrame(st.anim); if (m !== "live") livePlay(false);
    document.querySelectorAll("#v3 .seg button").forEach((b) => b.setAttribute("aria-pressed", b.dataset.mode === m));
    $("v3-livebox").hidden = m !== "live";
    $("v3-stage").classList.toggle("live", m === "live");
    const tok = document.querySelector("#v3-world .tok"); if (tok) tok.innerHTML = "";
    if (m === "explorer") $("v3-info").innerHTML = INTRO;
    if (m === "live") { if (st.level !== "die") setLevel("die"); $("v3-info").innerHTML = liveIntro(S.T); }
    if (m === "follow") { const away = st.level !== "die"; if (away) setLevel("die"); setTimeout(() => startFollow(), away ? 300 : 0); }
    render();
  }
  const INTRO = LANG === "en" ? `<h3>Explore the board</h3><p class="one">Click a component to find out what it is, how it works and what it does in Aizelin.</p>
    <p>Above the scene, choose the program loaded at power-on: the verified image (kernel and two processes) or a small bare program (text, bulb, arithmetic, sort, exceptions). Everything that lights up here comes from the simulation of that program on the processor's Verilog.</p>
    <p>Drag the background to rotate the view; Ctrl + wheel to zoom; double-click a component to see it close up (“3D view” brings back the whole). The large component in the centre, marked ECP5, is the FPGA: <b>click it to enter the chip</b> and see the processor.</p>
    <p class="muted small">The LEDs, the bulb and the PC's terminal follow the loaded trace: move the playback slider at the top to see them change.</p>` : `<h3>Explorer la carte</h3><p class="one">Cliquez sur un composant pour savoir ce que c'est, comment il marche et ce qu'il fait dans Aizelin.</p>
    <p>Au-dessus de la scène, choisissez le programme chargé au démarrage : l'image vérifiée (noyau et deux processus) ou un petit programme nu (texte, ampoule, calcul, tri, exceptions). Tout ce qui s'allume ici vient de la simulation de ce programme sur le Verilog du processeur.</p>
    <p>Faites glisser le fond pour tourner la vue ; Ctrl + molette pour zoomer ; double-cliquez sur un composant pour le voir de près (« Vue 3D » ramène à l'ensemble). Le grand composant au centre, marqué ECP5, est le FPGA : <b>cliquez dessus pour entrer dans la puce</b> et voir le processeur.</p>
    <p class="muted small">Les LED, l'ampoule et le terminal du PC suivent la trace chargée : déplacez le curseur de lecture en haut pour les voir changer.</p>`;
  const fullWin = (T) => T.P.cyc.length > 0 && T.P.cyc[0] <= 1 && T.P.cyc[T.P.cyc.length - 1] >= T.cycles - 1;
  const liveIntro = (T) => LANG === "en" ? `<h3>Real time</h3><p class="one">Each block lights up when it works, cycle by cycle.</p>
    <p>${T && fullWin(T) ? "The pipeline is recorded over the whole simulation: at every cycle, you see all the rules of the processor and what each queue holds." :
      `Inside the pipeline window (≈ ${T && T.P.cyc.length ? nf(Math.round(T.P.cyc.length / 1000)) + ",000" : "8,000"} cycles recorded), you see all the rules of the processor and what each queue holds; elsewhere, the retirements, the bus accesses and the characters.`}
    Each block writes what it handles: fetch address, instruction decoded or executed, value written, memory access, byte sent to the port. The register file shows its 32 registers: in blue those the decoder reads, in magenta the one that receives a result; hover over a cell for its value.
    Click a block for its explanation, a queue to follow the instruction it holds. Below the scene, the code shows where each instruction in flight is.</p>
    <p class="small">${fid("m")} rules that fire, contents of the queues, retirements, bus accesses; ${fid("c")} register values and registers read; ${fid("i")} layout of the blocks and wires.</p>` : `<h3>Temps réel</h3><p class="one">Chaque bloc s'allume quand il travaille, cycle par cycle.</p>
    <p>${T && fullWin(T) ? "Le pipeline est enregistré sur toute la simulation : à chaque cycle, on voit toutes les règles du processeur et ce que contient chaque file." :
      `Dans la fenêtre du pipeline (≈ ${T && T.P.cyc.length ? nf(Math.round(T.P.cyc.length / 1000)) + " 000" : "8 000"} cycles enregistrés), on voit toutes les règles du processeur et ce que contient chaque file ; ailleurs, les retraits, les accès au bus et les caractères.`}
    Chaque bloc écrit ce qu'il manipule : adresse lue, instruction décodée ou exécutée, valeur écrite, accès à la mémoire, octet envoyé au port. Le banc de registres montre ses 32 registres : en bleu ceux que le décodeur lit, en magenta celui qui reçoit un résultat ; survolez une case pour sa valeur.
    Cliquez sur un bloc pour l'explication, sur une file pour suivre l'instruction qu'elle contient. Sous la scène, le code montre où se trouve chaque instruction en vol.</p>
    <p class="small">${fid("m")} règles qui tirent, contenu des files, retraits, accès au bus ; ${fid("c")} valeurs des registres et registres lus ; ${fid("i")} disposition des blocs et des fils.</p>`;

  function init() {
    if (!$("v3")) return;
    const world = $("v3-world");
    buildBoard(world); applyCamera(false); camera(); renderSheet();
    $("v3-crumb").addEventListener("click", (e) => { const b = e.target.closest("button[data-lvl]"); if (b) setLevel(b.dataset.lvl); });
    $("v3-info").innerHTML = INTRO;
    world.addEventListener("click", (e) => {
      // niveaux du FPGA : tuile, LUT, entrées de la LUT, entrée de l'inverseur
      const tl = e.target.closest("[data-tile]");
      if (tl) { st.tile = plcTile(+tl.dataset.tile); setLevel("tile"); return; }
      const lu = e.target.closest("[data-lut]");
      if (lu) { const [s2, k] = lu.dataset.lut.split(",").map(Number); st.lut = { s: s2, k, init: st.tile.inits[2 * s2 + k] }; st.lutIn = [0, 0, 0, 0]; setLevel("lut"); return; }
      const ib = e.target.closest("[data-in]");
      if (ib) { st.lutIn[+ib.dataset.in] ^= 1; buildLut(world); return; }
      const cb = e.target.closest("[data-cin]");
      if (cb) { st.cmosIn ^= 1; st.cmosAnim = true; buildCmos(world); return; }
      const b = e.target.closest("[data-part]"); if (!b) return;
      const id = b.dataset.part;
      if (id === "fpga" && st.mode === "explorer" && st.sel === "fpga") { setLevel("die"); return; }
      if (st.mode === "live" && ["f2d", "d2e", "e2w", "wb"].includes(id)) {
        const pc = b.querySelector(".slot") && b.querySelector(".slot").dataset.pc;
        if (pc !== "" && pc !== undefined && S.T) {
          const t = S.cyc !== null ? S.cyc : timeOf(S.T, S.k);
          for (let j = lowerBound(S.T.R.cyc, t); j < S.T.n && S.T.R.cyc[j] < t + 200; j++) if (S.T.R.pc[j] === +pc) { setMode("follow"); startFollow(j); return; }
        }
      }
      select(id);
    });
    $("v3-info").addEventListener("click", (e) => {
      if (e.target.closest("[data-go=die]")) setLevel("die");
      const lg = e.target.closest("[data-lvl-go]");
      if (lg) {
        const to = lg.dataset.lvlGo;
        // vers les transistors : l'entrée de l'inverseur est la sortie de la LUT ouverte
        if (to === "cmos" && st.lut) { const ix = st.lutIn[0] | st.lutIn[1] << 1 | st.lutIn[2] << 2 | st.lutIn[3] << 3; st.cmosIn = (st.lut.init >> ix) & 1; st.cmosAnim = true; }
        setLevel(to);
      }
      if (e.target.id === "v3-freplay") playFollow();
      if (e.target.id === "v3-fcur") startFollow();
      const li = e.target.closest(".v3-steps li"); if (li && st.follow) { cancelAnimationFrame(st.anim); st.fgen++; const s = st.follow.steps[+li.dataset.i]; if (s.level !== st.level) setLevel(s.level); showStep(+li.dataset.i); }
    });
    $("v3-level").onclick = () => setLevel(st.level === "board" ? "die" : "board");
    $("v3-reset").onclick = () => { st.rotX = 56; st.rotZ = -24; st.zoom = 1; st.focus = null; applyCamera(true); };
    // double-clic : la caméra se centre sur le composant et le grossit (le FPGA, lui, s'ouvre au clic)
    // survol d'une tuile du FPGA : son contenu, en bas de la scène
    world.addEventListener("mouseover", (e) => {
      const tl = e.target.closest("[data-tile]"), hv = $("v3-hover");
      if (!tl) { hv.textContent = ""; return; }
      const T0 = plcTile(+tl.dataset.tile), n = T0.inits.filter((x) => x).length;
      let f = 0; for (let k = 0; k < 8; k++) f += (T0.ff >> k) & 1;
      const kinds = [...new Set(T0.modes.replace(/-/g, ""))].map((m) => (LANG === "en" ? { L: "logic", C: "carry", D: "RAM", W: "RAM" } : { L: "logique", C: "retenue", D: "RAM", W: "RAM" })[m] || m);
      hv.textContent = L(`tuile R${T0.r}C${T0.c} · ${n} LUT · ${f} bascule${f > 1 ? "s" : ""} · ${kinds.join(", ")}`, `tile R${T0.r}C${T0.c} · ${n} LUT · ${f} flip-flop${f > 1 ? "s" : ""} · ${kinds.join(", ")}`);
    });
    world.addEventListener("dblclick", (e) => {
      const b = e.target.closest("[data-part]"); if (!b || b.dataset.part === "fpga") return;
      const c = partCenter(b.dataset.part); if (!c) return;
      st.focus = c; st.zoom = Math.max(st.zoom, 2.2); applyCamera(true);
    });
    $("v3-top").onclick = () => { st.rotX = 0; st.rotZ = 0; applyCamera(true); };
    $("v3-zin").onclick = () => { st.zoom = Math.min(2.5, st.zoom * 1.2); applyCamera(true); };
    $("v3-zout").onclick = () => { st.zoom = Math.max(0.5, st.zoom / 1.2); applyCamera(true); };
    document.querySelectorAll("#v3 .seg button").forEach((b) => { b.onclick = () => setMode(b.dataset.mode); });
    $("v3-play").onclick = () => livePlay(!st.playing);
    $("v3-cprev").onclick = () => { livePlay(false); if (S.T) seekCycle((S.cyc !== null ? S.cyc : timeOf(S.T, S.k)) - 1); };
    $("v3-cnext").onclick = () => { livePlay(false); if (S.T) seekCycle((S.cyc !== null ? S.cyc : timeOf(S.T, S.k)) + 1); };
    $("v3-gowin").onclick = () => { if (S.T && S.T.P.cyc.length) { livePlay(false); seekCycle(S.T.P.cyc[0] + 440); } };
    $("v3-rate").oninput = (e) => { st.rate = Math.round(Math.pow(10, +e.target.value)); $("v3-ratev").textContent = nf(st.rate) + " cycles/s"; };
    $("v3-rate").oninput({ target: $("v3-rate") });
    $("v3-tourbtn").onclick = startTour;
    $("v3-tourx").onclick = endTour;
    $("v3-tourprev").onclick = () => { if (st.tour && st.tour.i > 0) tourGo(st.tour.i - 1); };
    $("v3-tournext").onclick = () => { if (!st.tour) return; if (st.tour.i < st.tour.steps.length - 1) tourGo(st.tour.i + 1); else endTour(); };
    // onglets
    const tabs = [["tab-3d", "v3"], ["tab-lab", "lab-grid"]];
    tabs.forEach(([tb, panel]) => { $(tb).onclick = () => {
      tabs.forEach(([t2, p2]) => { $(t2).setAttribute("aria-selected", t2 === tb); $(p2).hidden = t2 !== tb; });
      if (tb === "tab-3d") { applyCamera(false); render(); } else { livePlay(false); if (window.drawTimeline && S.T) drawTimeline(); }
    }; });
  }
  document.addEventListener("DOMContentLoaded", init);
  // ------------------------------------------------------------------------------------------------------------
  // Visite guidée : huit étapes sur la démonstration (image vérifiée), de la mise sous tension au premier
  // caractère affiché ; les instants sont cherchés dans la trace (premier retrait, premier passage en mode U,
  // premier ecall, première instruction du noyau, premier caractère), les cycles cités sont donc ceux de la trace.
  const TOUR_TRACE = "traces/demo.trace";
  function tourSteps(T) {
    const R = T.R, n = T.n, fr = nf;
    const find = (p, from) => { for (let j = from || 0; j < n; j++) if (p(j)) return j; return -1; };
    const jUser = find((j) => isUser(R.cls[j]));
    const jCall = find((j) => isUser(R.cls[j]) && R.inst[j] === 0x00000073, jUser);
    const jKern = find((j) => R.cls[j] === 2, jCall);
    let jSt = lowerBound(R.cyc, T.C.cyc[0]);
    for (let k = jSt; k < jSt + 6 && k < n; k++) if (decode(R.inst[k], R.pc[k]).cls === "store") { jSt = k; break; }
    const line = Math.min(T.C.cyc.length - 1, MSG.length - 1);
    if (LANG === "en") return [
      { t: "The board", mode: "explorer", level: "board", part: "fpga", k: 0,
        p: `<p>An ECP5-5G Evaluation Board, as a diagram (the board chosen for the test). The large black component is the <b>FPGA</b>, a chip whose circuits you draw yourself: Aizelin's processor was placed in it, written and proved in Rocq, then translated into Verilog and logic gates.</p><p>Around it: the crystal that sets the pace, the USB chip linked to the PC, eight LEDs and a bulb. Everything that lights up during the tour comes from a simulation of the real Verilog: nothing is made up.</p>` },
      { t: "Power-on", mode: "live", part: "imem", cyc: 300,
        p: `<p>We enter the chip. At power-on, the processor copies the program, word by word, from the RAM into its instruction memory (rules <code>pgmInit</code>, about 4,100 cycles): the program memory, the bus and the RAM light up. Nothing runs yet.</p>` },
      { t: "Boot", mode: "live", part: "csr", cyc: R.cyc[0],
        p: `<p>Cycle ${fr(R.cyc[0])}: first instruction, at address 0, in <b>machine mode</b> (all rights). It is <code>boot.s</code>: it sets up memory protection (PMP), the address of the trap handler (<code>mtvec</code>) and the contexts of the two programs.</p><p class="small">Proved: KernelBoot.boot_correct.</p>` },
      { t: "The producer starts", mode: "live", part: "csr", cyc: R.cyc[jUser],
        p: `<p>Cycle ${fr(R.cyc[jUser])}: the instruction <code>mret</code> switches the processor to <b>user mode</b>, and the first program, the producer, starts. From now on the PMP locks it in: it writes only into its own stack, and can neither read nor execute the other program's code.</p><p class="small">Proved on the specification machine: KernelUSys.user_store_confined, KHwIso.hw_system_iso.</p>` },
      { t: "A system call", mode: "live", part: "pc_", cyc: R.cyc[jCall],
        p: `<p>Cycle ${fr(R.cyc[jCall])}: the producer wants to send a letter and executes <code>ecall</code>. The processor discards the instructions it had already started (“wrong path”), keeps the address of the call in <code>mepc</code> and jumps to the handler, which saves the 31 registers.</p><p class="small">Proved: KernelMT2.trap_entry_RT.</p>` },
      { t: "The kernel decides", mode: "live", part: "exe", cyc: R.cyc[jKern],
        p: `<p>Cycle ${fr(R.cyc[jKern])}: the microkernel, written in bedrock2 and compiled by a proved compiler, reads the request in the saved registers, puts the letter in a queue, then hands over to the other program, the consumer.</p><p class="small">Proved: Kernel.kernel_trap_ok, AbsKernel.step. Every pass through the kernel in this trace is also checked against this statement: ${T.ks.filter((p) => p.ok).length} out of ${T.ks.filter((p) => p.ok !== undefined).length} conform.</p>` },
      { t: "“H” leaves the board", mode: "follow", k: jSt + 1,
        p: `<p>Cycle ${fr(T.C.cyc[0])}: the consumer received the letter and writes it to the output port. Follow it: from the program counter to the memory, then out of the chip, to the PC's terminal, the LEDs and the bulb. The detail of each step appears below; click a step to go back to it.</p>` },
      { t: "Proved, or observed?", mode: "explorer", level: "board", part: "pc", cyc: T.C.cyc[line],
        p: `<p>What you saw is <b>one</b> execution, observed. What is proved holds for <b>all</b> of them: the port only receives a prefix of “Hello from CompCert” repeated (KHwOut.hw_output), the output always moves forward (KHwProg.p4mm_output_progress), no program writes into the other's memory (KHwIso.hw_system_iso, on the specification machine).</p><p>Outside the proofs: the translation into Verilog, synthesis, and time. To go further: the other programs, above the scene, and the detailed lab, second tab.</p>` },
    ];
    return [
      { t: "La carte", mode: "explorer", level: "board", part: "fpga", k: 0,
        p: `<p>Une carte ECP5-5G Evaluation Board, schématisée (la carte choisie pour l'essai). Le grand composant noir est le <b>FPGA</b>, une puce dont on dessine soi-même les circuits : on y a placé le processeur d'Aizelin, écrit et prouvé en Rocq, puis traduit en Verilog et en portes logiques.</p><p>Autour : le quartz qui donne la cadence, la puce USB reliée au PC, huit LED et une ampoule. Tout ce qui s'allume pendant la visite vient d'une simulation du vrai Verilog : rien n'est inventé.</p>` },
      { t: "Mise sous tension", mode: "live", part: "imem", cyc: 300,
        p: `<p>On entre dans la puce. Au démarrage, le processeur recopie le programme, mot par mot, de la RAM vers sa mémoire d'instructions (règles <code>pgmInit</code>, environ 4 100 cycles) : la mémoire programme, le bus et la RAM s'allument. Rien n'est encore exécuté.</p>` },
      { t: "Amorçage", mode: "live", part: "csr", cyc: R.cyc[0],
        p: `<p>Cycle ${fr(R.cyc[0])} : première instruction, à l'adresse 0, en <b>mode machine</b> (tous les droits). C'est <code>boot.s</code> : il règle la protection mémoire (PMP), l'adresse du gestionnaire de traps (<code>mtvec</code>) et les contextes des deux programmes.</p><p class="small">Prouvé : KernelBoot.boot_correct.</p>` },
      { t: "Le producteur démarre", mode: "live", part: "csr", cyc: R.cyc[jUser],
        p: `<p>Cycle ${fr(R.cyc[jUser])} : l'instruction <code>mret</code> fait passer le processeur en <b>mode utilisateur</b>, et le premier programme, le producteur, commence. Désormais la PMP l'enferme : il n'écrit que dans sa propre pile, et ne peut ni lire ni exécuter le code de l'autre programme.</p><p class="small">Prouvé sur la machine de spécification : KernelUSys.user_store_confined, KHwIso.hw_system_iso.</p>` },
      { t: "Un appel système", mode: "live", part: "pc_", cyc: R.cyc[jCall],
        p: `<p>Cycle ${fr(R.cyc[jCall])} : le producteur veut envoyer une lettre et exécute <code>ecall</code>. Le processeur écarte les instructions qu'il avait déjà commencées (« mauvais chemin »), garde l'adresse de l'appel dans <code>mepc</code> et saute au gestionnaire, qui sauve les 31 registres.</p><p class="small">Prouvé : KernelMT2.trap_entry_RT.</p>` },
      { t: "Le noyau décide", mode: "live", part: "exe", cyc: R.cyc[jKern],
        p: `<p>Cycle ${fr(R.cyc[jKern])} : le micronoyau, écrit en bedrock2 et compilé par un compilateur prouvé, lit la demande dans les registres sauvés, range la lettre dans une file, puis donne la main à l'autre programme, le consommateur.</p><p class="small">Prouvé : Kernel.kernel_trap_ok, AbsKernel.step. Chaque passage dans le noyau de cette trace est aussi confronté à cet énoncé : ${T.ks.filter((p) => p.ok).length} sur ${T.ks.filter((p) => p.ok !== undefined).length} conformes.</p>` },
      { t: "« H » sort de la carte", mode: "follow", k: jSt + 1,
        p: `<p>Cycle ${fr(T.C.cyc[0])} : le consommateur a reçu la lettre et l'écrit sur le port de sortie. Suivez-la : du compteur ordinal à la mémoire, puis hors de la puce, jusqu'au terminal du PC, aux LED et à l'ampoule. Le détail de chaque étape s'affiche en dessous ; cliquez sur une étape pour y revenir.</p>` },
      { t: "Prouvé, ou observé ?", mode: "explorer", level: "board", part: "pc", cyc: T.C.cyc[line],
        p: `<p>Ce que vous avez vu est <b>une</b> exécution, observée. Ce qui est démontré vaut pour <b>toutes</b> : le port ne reçoit qu'un préfixe de « Hello from CompCert » répété (KHwOut.hw_output), la sortie avance toujours (KHwProg.p4mm_output_progress), aucun programme n'écrit dans la mémoire de l'autre (KHwIso.hw_system_iso, sur la machine de spécification).</p><p>Hors des preuves : la traduction en Verilog, la synthèse, et le temps. Pour aller plus loin : les autres programmes, au-dessus de la scène, et le laboratoire détaillé, second onglet.</p>` },
    ];
  }
  function startTour() {
    if (S.name !== TOUR_TRACE || !S.T) {
      st.tourPending = true;
      $("tracesel").value = TOUR_TRACE; $("tracesel").dispatchEvent(new Event("change"));
      return;
    }
    st.tour = { i: 0, steps: tourSteps(S.T) };
    tourGo(0);
  }
  function endTour() { st.tour = null; $("v3-tour").hidden = true; livePlay(false); }
  function tourGo(i) {
    const tour = st.tour; if (!tour) return;
    const s = tour.steps[i]; tour.i = i;
    livePlay(false);
    if (s.k !== undefined) seek(s.k); else seekCycle(s.cyc);
    const before = st.level;
    setMode(s.mode);
    const lvl = s.level || (s.mode === "explorer" ? st.level : "die");
    // sélection et lecture une fois la scène reconstruite (setLevel la refait après un fondu)
    const after = () => { if (st.tour !== tour || tour.i !== i) return; if (s.part) select(s.part); if (s.mode === "live") livePlay(true); };
    if (s.mode !== "follow") {
      if (lvl !== st.level) setLevel(lvl);
      if (st.level !== before) setTimeout(after, 340); else after();
    }
    $("v3-tour").hidden = false;
    $("v3-tourn").textContent = `${L("Visite guidée", "Guided tour")} · ${i + 1} / ${tour.steps.length}`;
    $("v3-tourt").textContent = s.t;
    $("v3-tourp").innerHTML = linkProofs(s.p);
    $("v3-tourprev").disabled = i === 0;
    $("v3-tournext").textContent = i === tour.steps.length - 1 ? L("terminer", "finish") : L("suivant ▶", "next ▶");
  }

  // ------------------------------------------------------------------------------------------------------------
  // Descendre jusqu'au silicium.  Branche physique : le FPGA tel que nextpnr l'a configuré (lab/fpga-data.js,
  // scripts/lab-fpga.py), une tuile, une LUT avec sa table de vérité réelle, puis les transistors et la coupe du
  // silicium (génériques : la disposition interne de l'ECP5 n'est pas publique).  Branche logique : les bits d'un
  // bloc du processeur, valeurs lues dans la trace.
  const NS = "http://www.w3.org/2000/svg";
  function plate(world, w, h, svg) {
    world.innerHTML = "";
    const p = el("div", "v3-plate"); p.style.width = w + "px"; p.style.height = h + "px";
    p.innerHTML = `<svg class="v3-sheet" xmlns="${NS}" viewBox="0 0 ${w} ${h}" width="${w}" height="${h}">${svg}</svg>`;
    world.appendChild(p);
    return p;
  }
  // tuile logique n° i de FPGA_DATA.plc : « r,c,modes,inits,ff »
  function plcTile(i) {
    const [r, c, modes, inits, ff] = FPGA_DATA.plc[i].split(",");
    return { i, r: +r, c: +c, modes, inits: Array.from({ length: 8 }, (_, k) => parseInt(inits.slice(4 * k, 4 * k + 4), 16)), ff: parseInt(ff, 16) };
  }
  const MODE_TXT = LANG === "en" ? { L: "logic (2 LUTs)", C: "2-bit adder", D: "distributed RAM", W: "RAM write", "-": "unused" } :
    { L: "logique (2 LUT)", C: "additionneur 2 bits", D: "RAM distribuée", W: "écriture de RAM", "-": "inutilisée" };

  function buildFpga(world) {
    const D = typeof FPGA_DATA !== "undefined" ? FPGA_DATA : null, LV = LEVELS.fpga, s = 8, ox = 24, oy = 24;
    if (!D) { plate(world, LV.w, LV.h, L(`<text x="40" y="60" class="lbl">Données du FPGA absentes (lab/fpga-data.js).</text>`, `<text x="40" y="60" class="lbl">FPGA data missing (lab/fpga-data.js).</text>`)); return; }
    let g = `<rect class="chip" x="${ox - 8}" y="${oy - 8}" width="${D.cols * s + 16}" height="${D.rows * s + 16}"/>`;
    for (let c = 0; c < D.cols; c += 10) g += `<text class="ruler" x="${ox + c * s}" y="${oy - 12}">C${c}</text>`;
    for (let r = 0; r < D.rows; r += 10) g += `<text class="ruler" x="${ox - 12}" y="${oy + r * s + 6}" text-anchor="end">R${r}</text>`;
    D.plc.forEach((p, i) => {
      const [r, c, modes, inits] = p.split(",");
      let n = 0; for (let k = 0; k < 8; k++) if (inits.slice(4 * k, 4 * k + 4) !== "0000") n++;
      const cls = /C/.test(modes) ? "carry" : /[DW]/.test(modes) ? "ram" : "logic";
      g += `<rect class="pl ${cls}" data-tile="${i}" x="${ox + c * s}" y="${oy + r * s}" width="${s - 1}" height="${s - 1}" style="opacity:${(0.35 + 0.65 * n / 8).toFixed(2)}"/>`;
    });
    for (const [r, c] of D.ebr) g += `<rect class="ebr" x="${ox + c * s - 1}" y="${oy + r * s - 1}" width="${s + 1}" height="${s + 1}"/>`;
    for (const [r, c] of D.dsp) g += `<rect class="dsp" x="${ox + c * s - 1}" y="${oy + r * s - 1}" width="${s + 1}" height="${s + 1}"/>`;
    plate(world, LV.w, LV.h, `<g>${g}</g>`);
  }
  function buildTile(world) {
    const T0 = st.tile, LV = LEVELS.tile;
    let g = `<rect class="frame" x="20" y="20" width="${LV.w - 40}" height="${LV.h - 40}"/>` +
      `<text class="h" x="40" y="54">${L(`TUILE R${T0.r}C${T0.c} · rangée ${T0.r}, colonne ${T0.c} du FPGA`, `TILE R${T0.r}C${T0.c} · row ${T0.r}, column ${T0.c} of the FPGA`)}</text>`;
    for (let sl = 0; sl < 4; sl++) {
      const y = 80 + sl * 130, mode = T0.modes[sl];
      g += `<rect class="slice${mode === "C" ? " carry" : ""}" x="40" y="${y}" width="${LV.w - 80}" height="114"/>` +
        `<text class="h2" x="56" y="${y + 22}">${L("TRANCHE", "SLICE")} ${"ABCD"[sl]}</text><text class="lbl" x="56" y="${y + 40}">${MODE_TXT[mode] || mode}</text>`;
      for (let k = 0; k < 2; k++) {
        const init = T0.inits[2 * sl + k], x = 300 + k * 230, used = init !== 0 || mode !== "-";
        g += `<g class="lutbox${used ? "" : " off"}" data-lut="${sl},${k}"><rect x="${x}" y="${y + 14}" width="200" height="86"/>` +
          `<text class="h2" x="${x + 12}" y="${y + 34}">LUT K${k}</text><text class="mono" x="${x + 12}" y="${y + 52}">INIT 0x${init.toString(16).padStart(4, "0")}</text>`;
        for (let b = 0; b < 16; b++) g += `<rect class="bit${(init >> (15 - b)) & 1 ? " one" : ""}" x="${x + 12 + b * 11}" y="${y + 64}" width="9" height="12"/>`;
        g += `<text class="tiny" x="${x + 12}" y="${y + 92}">bit 15 … bit 0 · ${L("cliquer pour l'ouvrir", "click to open it")}</text></g>`;
      }
      for (let k = 0; k < 2; k++) {
        const on = (T0.ff >> (2 * sl + k)) & 1, x = 770, yy = y + 14 + k * 46;
        g += `<rect class="ff${on ? " on" : ""}" x="${x}" y="${yy}" width="70" height="38"/><text class="mono" x="${x + 10}" y="${yy + 24}">FF${k}${on ? "" : " –"}</text>`;
      }
      if (mode === "C" && sl < 3 && T0.modes[sl + 1] === "C") g += `<path class="carryarrow" d="M60 ${y + 114} V${y + 130}"/><text class="tiny" x="66" y="${y + 126}">${L("retenue", "carry")}</text>`;
    }
    plate(world, LV.w, LV.h, g);
  }
  // LUT à 4 entrées : 16 bits de mémoire (la table de vérité) et un arbre de multiplexeurs 2 → 1 piloté par les
  // entrées A (premier niveau) … D (dernier) ; le bit choisi est celui d'indice D·8 + C·4 + B·2 + A.
  function lutFunction(init) {
    const deps = [0, 1, 2, 3].filter((v) => { for (let x = 0; x < 16; x++) if (((init >> x) & 1) !== ((init >> (x ^ (1 << v))) & 1)) return true; return false; });
    const N = "ABCD";
    if (init === 0) return L("toujours 0", "always 0"); if (init === 0xffff) return L("toujours 1", "always 1");
    if (deps.length === 1) { const v = deps[0]; return ((init >> (1 << v)) & 1) ? L(`copie de l'entrée ${N[v]}`, `copy of input ${N[v]}`) : L(`inverse de l'entrée ${N[v]} (porte NON)`, `inverse of input ${N[v]} (NOT gate)`); }
    if (deps.length === 2) {
      const [a, b] = deps, t = [0, 1, 2, 3].map((x) => (init >> (((x & 1) << a) | (((x >> 1) & 1) << b))) & 1).join("");
      const name = (LANG === "en" ? { "0001": "AND", "0111": "OR", "0110": "XOR", "1110": "NAND", "1000": "NOR", "1001": "equality (XNOR)" } :
        { "0001": "ET", "0111": "OU", "0110": "OU exclusif", "1110": "NON-ET", "1000": "NON-OU", "1001": "égalité (NON-OU exclusif)" })[t];
      return name ? L(`${name} de ${N[a]} et ${N[b]}`, `${name} of ${N[a]} and ${N[b]}`) : L(`fonction de ${N[a]} et ${N[b]}`, `function of ${N[a]} and ${N[b]}`);
    }
    return L(`fonction de ${deps.length} entrées (${deps.map((v) => N[v]).join(", ")})`, `function of ${deps.length} inputs (${deps.map((v) => N[v]).join(", ")})`);
  }
  function buildLut(world) {
    const LV = LEVELS.lut, init = st.lut.init, inp = st.lutIn, idx = inp[0] | (inp[1] << 1) | (inp[2] << 2) | (inp[3] << 3);
    let g = `<rect class="frame" x="20" y="20" width="${LV.w - 40}" height="${LV.h - 40}"/>` +
      `<text class="h" x="40" y="54">LUT ${"ABCD"[st.lut.s]}.K${st.lut.k} ${L("de la tuile", "of tile")} R${st.tile.r}C${st.tile.c} · INIT 0x${init.toString(16).padStart(4, "0")} · ${lutFunction(init)}</text>`;
    // 16 cellules mémoire, à gauche
    for (let b = 0; b < 16; b++) {
      const y = 80 + b * 31, v = (init >> b) & 1, sel = b === idx;
      g += `<rect class="sram${v ? " one" : ""}${sel ? " sel" : ""}" x="60" y="${y}" width="44" height="24"/><text class="mono" x="72" y="${y + 17}">${v}</text>` +
        `<text class="tiny" x="112" y="${y + 16}">bit ${b} · DCBA = ${b.toString(2).padStart(4, "0")}</text>`;
    }
    // arbre de multiplexeurs : 8, 4, 2, 1 ; le chemin choisi par les entrées en magenta
    let ys = Array.from({ length: 16 }, (_, b) => 92 + b * 31), x0 = 250;
    for (let lev = 0; lev < 4; lev++) {
      const nys = [], x = x0 + lev * 140, bitsel = inp[lev];
      for (let m = 0; m < ys.length / 2; m++) {
        // seul le fil de l'entrée choisie (bit lev de l'indice) mène à la sortie
        const y = (ys[2 * m] + ys[2 * m + 1]) / 2, onPath = (idx >> (lev + 1)) === m, pick = (idx >> lev) & 1;
        g += `<path class="wire${onPath && !pick ? " hot" : ""}" d="M${x - 70} ${ys[2 * m]} H${x - 20} V${y - 8} H${x}"/><path class="wire${onPath && pick ? " hot" : ""}" d="M${x - 70} ${ys[2 * m + 1]} H${x - 20} V${y + 8} H${x}"/>` +
          `<path class="mux${onPath ? " hot" : ""}" d="M${x} ${y - 18} L${x + 30} ${y - 8} L${x + 30} ${y + 8} L${x} ${y + 18} Z"/>` +
          `<text class="tiny" x="${x + 6}" y="${y + 4}">${bitsel}</text>`;
        nys.push(y);
      }
      ys = nys; g += `<text class="h2" x="${x - 6}" y="${LV.h - 40}">${LANG === "en" ? "input" : "entrée"} ${"ABCD"[lev]}</text>`;
      if (lev < 3) x0 += 0;
    }
    const out = (init >> idx) & 1, xo = x0 + 3 * 140 + 30;
    g += `<path class="wire hot" d="M${xo} ${ys[0]} H${xo + 60}"/><rect class="sram${out ? " one" : ""}" x="${xo + 60}" y="${ys[0] - 14}" width="60" height="28"/>` +
      `<text class="mono" x="${xo + 72}" y="${ys[0] + 5}">Z = ${out}</text><text class="tiny" x="${xo + 60}" y="${ys[0] + 30}">${LANG === "en" ? "output of the LUT" : "sortie de la LUT"}</text>`;
    // boutons d'entrée
    for (let v = 0; v < 4; v++) g += `<g class="inbtn" data-in="${v}"><rect x="${640 + v * 56}" y="70" width="46" height="34" class="${inp[v] ? "one" : ""}"/><text class="mono" x="${650 + v * 56}" y="92">${"ABCD"[v]}=${inp[v]}</text></g>`;
    g += `<text class="tiny" x="640" y="120">${LANG === "en" ? "click an input to toggle it" : "cliquer sur une entrée pour la basculer"}</text>`;
    plate(world, LV.w, LV.h, g);
  }
  // Transistors : la cellule mémoire qui garde un bit de la table (deux inverseurs bouclés) et un inverseur CMOS
  // détaillé ; l'entrée de l'inverseur est la sortie Z de la LUT ; un transistor qui conduit est hachuré.
  function buildCmos(world) {
    const LV = LEVELS.cmos, v = st.cmosIn, out = v ? 0 : 1;
    const P = (x, y, on, label) => `<g class="tr${on ? " on" : ""}"><rect x="${x}" y="${y}" width="70" height="44"/><path d="M${x - 24} ${y + 22} H${x}"/><text class="mono" x="${x + 8}" y="${y + 27}">${label}</text></g>`;
    let g = `<rect class="frame" x="20" y="20" width="${LV.w - 40}" height="${LV.h - 40}"/>` +
      `<text class="h" x="40" y="54">${LANG === "en" ? `CMOS INVERTER · input = ${v} · output = ${out}` : `INVERSEUR CMOS · entrée = ${v} · sortie = ${out}`}</text>` +
      `<path class="rail" d="M120 100 H460"/><text class="h2" x="470" y="104">VDD (1)</text>` +
      `<path class="rail" d="M120 480 H460"/><text class="h2" x="470" y="484">${LANG === "en" ? "ground (0)" : "masse (0)"}</text>` +
      P(250, 170, !v, "PMOS") + P(250, 340, !!v, "NMOS") +
      `<path class="wire${!v ? " hot" : ""}" d="M285 100 V170"/><path class="wire${v ? " hot" : ""}" d="M285 384 V480"/>` +
      `<path class="wire" d="M285 214 V340"/><path class="wire" d="M285 277 H420"/><circle class="node${out ? " one" : ""}" cx="430" cy="277" r="10"/><text class="mono" x="448" y="282">${LANG === "en" ? "output" : "sortie"} ${out}</text>` +
      `<path class="wire" d="M226 192 H160 V362 H226"/><path class="wire" d="M160 277 H110"/><circle class="node${v ? " one" : ""}" cx="100" cy="277" r="10"/><text class="mono" x="40" y="250">${LANG === "en" ? "input" : "entrée"} ${v}</text>` +
      `<g class="inbtn" data-cin="1"><rect x="40" y="300" width="110" height="34"/><text class="mono" x="52" y="322">${LANG === "en" ? "toggle" : "basculer"}</text></g>` +
      `<g class="tok"></g>`;
    // cellule SRAM à 6 transistors : deux inverseurs bouclés gardent un bit, deux transistors d'accès
    const bx = 560, by = 150;
    g += `<text class="h2" x="${bx}" y="${by - 20}">${LANG === "en" ? "MEMORY CELL (SRAM, 6 transistors)" : "CELLULE MÉMOIRE (SRAM, 6 transistors)"}</text>` +
      `<rect class="slice" x="${bx}" y="${by}" width="280" height="200"/>` +
      `<path class="mux" d="M${bx + 70} ${by + 50} l40 20 l-40 20 z"/><circle class="node" cx="${bx + 116}" cy="${by + 70}" r="5"/>` +
      `<path class="mux" d="M${bx + 210} ${by + 150} l-40 -20 l40 -20 z"/><circle class="node" cx="${bx + 164}" cy="${by + 130}" r="5"/>` +
      `<path class="wire hot" d="M${bx + 121} ${by + 70} H${bx + 240} V${by + 130} H${bx + 210}"/><path class="wire hot" d="M${bx + 159} ${by + 130} H${bx + 40} V${by + 70} H${bx + 70}"/>` +
      `<text class="mono" x="${bx + 20}" y="${by + 190}">Q = ${st.lut ? (st.lut.init >> (st.lutIn[0] | st.lutIn[1] << 1 | st.lutIn[2] << 2 | st.lutIn[3] << 3)) & 1 : 0}${LANG === "en" ? ": the selected bit of the LUT" : " : le bit choisi de la LUT"}</text>` +
      `<text class="tiny" x="${bx}" y="${by + 230}">${LANG === "en" ? "Every bit of a LUT, and of the whole FPGA configuration, is kept this way." : "Chaque bit d'une LUT, et de toute la configuration du FPGA, est gardé ainsi."}</text>`;
    plate(world, LV.w, LV.h, g);
    if (st.cmosAnim) { st.cmosAnim = false; electrons(world.querySelector(".tok"), v ? [[430, 277], [285, 277], [285, 480]] : [[285, 100], [285, 277], [430, 277]], !!v); }
  }
  // électrons (ou trous) le long d'un chemin, pendant une seconde : la charge ou décharge de la sortie
  function electrons(g, path, isElectron) {
    if (!g) return;
    const t0 = performance.now(), n = 7;
    const len = [0]; for (let k = 1; k < path.length; k++) len.push(len[k - 1] + Math.hypot(path[k][0] - path[k - 1][0], path[k][1] - path[k - 1][1]));
    const at = (s) => { let k = 1; while (k < path.length - 1 && len[k] < s) k++; const a = path[k - 1], b = path[k], u = (s - len[k - 1]) / ((len[k] - len[k - 1]) || 1); return [a[0] + (b[0] - a[0]) * u, a[1] + (b[1] - a[1]) * u]; };
    g.innerHTML = Array.from({ length: n }, () => `<circle r="5" class="${isElectron ? "e" : "h"}"/>`).join("");
    const step = (now) => {
      const u = (now - t0) / 1200; if (u > 1) { g.innerHTML = ""; return; }
      g.querySelectorAll("circle").forEach((c, k) => { const s = ((u + k / n) % 1) * len[len.length - 1], [x, y] = at(s); c.setAttribute("cx", x); c.setAttribute("cy", y); });
      requestAnimationFrame(step);
    };
    requestAnimationFrame(step);
  }
  // Coupe du silicium de l'inverseur : substrat P, puits N, diffusions, oxyde de grille, grilles, contacts,
  // métal ; le canal du transistor qui conduit se remplit d'électrons (NMOS) ou de trous (PMOS) qui circulent.
  function buildSi(world) {
    const LV = LEVELS.si, v = st.cmosIn;
    let g = `<rect class="frame" x="20" y="20" width="${LV.w - 40}" height="${LV.h - 40}"/>` +
      `<text class="h" x="40" y="54">${LANG === "en" ? `CROSS-SECTION OF THE INVERTER · input = ${v}: the ${v ? "NMOS" : "PMOS"} conducts` : `COUPE DE L'INVERSEUR · entrée = ${v} : le ${v ? "NMOS" : "PMOS"} conduit`}</text>` +
      `<rect class="psub" x="60" y="300" width="780" height="200"/><text class="h2" x="80" y="480">${LANG === "en" ? "P SUBSTRATE" : "SUBSTRAT P"}</text>` +
      `<rect class="nwell" x="470" y="300" width="340" height="140"/><text class="h2" x="640" y="430">${LANG === "en" ? "N WELL" : "PUITS N"}</text>` +
      `<rect class="ndiff" x="110" y="300" width="90" height="40"/><text class="tiny" x="135" y="325">N+</text>` +
      `<rect class="ndiff" x="290" y="300" width="90" height="40"/><text class="tiny" x="315" y="325">N+</text>` +
      `<rect class="pdiff" x="500" y="300" width="90" height="40"/><text class="tiny" x="525" y="325">P+</text>` +
      `<rect class="pdiff" x="680" y="300" width="90" height="40"/><text class="tiny" x="705" y="325">P+</text>` +
      `<rect class="oxide" x="200" y="290" width="90" height="10"/><rect class="poly" x="200" y="250" width="90" height="40"/><text class="tiny" x="214" y="275">${LANG === "en" ? "gate" : "grille"}</text>` +
      `<rect class="oxide" x="590" y="290" width="90" height="10"/><rect class="poly" x="590" y="250" width="90" height="40"/><text class="tiny" x="604" y="275">${LANG === "en" ? "gate" : "grille"}</text>` +
      `<rect class="metal" x="110" y="150" width="90" height="20"/><text class="tiny" x="116" y="144">${LANG === "en" ? "ground" : "masse"}</text>` +
      `<rect class="metal" x="290" y="150" width="390" height="20"/><text class="tiny" x="420" y="144">${LANG === "en" ? "output (metal 1)" : "sortie (métal 1)"}</text>` +
      `<rect class="metal" x="680" y="150" width="90" height="20"/><text class="tiny" x="690" y="144">VDD</text>` +
      `<path class="via" d="M155 170 V300 M335 170 V300 M545 170 V300 M725 170 V300"/>` +
      `<rect class="metal" x="200" y="200" width="480" height="16"/><path class="via" d="M245 216 V250 M635 216 V250"/><text class="tiny" x="400" y="196">${LANG === "en" ? "input (both gates)" : "entrée (les deux grilles)"}</text>` +
      `<text class="h2" x="210" y="360">NMOS</text><text class="h2" x="600" y="360">PMOS</text>` +
      `<g class="chan">${v ? `<rect x="200" y="300" width="90" height="6" class="on"/>` : ""}${!v ? `<rect x="590" y="300" width="90" height="6" class="on"/>` : ""}</g><g class="tok"></g>`;
    plate(world, LV.w, LV.h, g);
    electrons(world.querySelector(".tok"), v ? [[200, 303], [290, 303]] : [[590, 303], [680, 303]], !!v);
    clearInterval(st.siTimer);
    st.siTimer = setInterval(() => { if (st.level !== "si") { clearInterval(st.siTimer); return; } electrons(world.querySelector(".tok"), st.cmosIn ? [[200, 303], [290, 303]] : [[590, 303], [680, 303]], !!st.cmosIn); }, 1300);
  }
  // Branche logique : les bits d'un bloc, au cycle affiché.
  function buildBits(world) { const LV = LEVELS.bits; plate(world, LV.w, LV.h, `<g class="bitsg"></g>`); }
  function bitRow(y, label, v, n, sub, cls) {
    let g = `<text class="mono" x="40" y="${y + 13}">${label}</text>`;
    for (let b = n - 1; b >= 0; b--) { const x = 230 + (n - 1 - b) * 19; g += `<rect class="bit${v !== null && (v >>> b) & 1 ? " one" : ""}${v === null ? " unk" : ""}${cls ? " " + cls : ""}" x="${x}" y="${y}" width="16" height="16"/>`; }
    // commentaire court à droite des bits, long en dessous
    if (!sub) return g;
    return g + (sub.length > 22 || n > 24 ? `<text class="tiny" x="230" y="${y + 29}">${sub}</text>` : `<text class="tiny" x="${230 + n * 19 + 8}" y="${y + 12}">${sub}</text>`);
  }
  function renderBits(T, t) {
    const g = document.querySelector("#v3-world .bitsg"); if (!g) return;
    const id = st.sel, regs = regsAt(T, S.k), i = T.P.cyc.length ? t - T.P.cyc[0] : -1, inWin = i >= 0 && i < T.P.cyc.length && T.P.cyc[i] === t;
    const V = (v) => S.beginner ? dec(v) : "0x" + hex(v);
    let h = `<rect class="frame" x="20" y="20" width="860" height="600"/><text class="h" x="40" y="54">${escapeHtml(((PARTS[id] || {}).t || id).toUpperCase())} · CYCLE ${nf(t)}</text>`;
    if (id === "rf") {
      h += L(`<text class="tiny" x="40" y="74">32 registres × 32 bits = 1 024 bascules ; une case pleine = un bit à 1 (valeurs rejouées à partir des écritures enregistrées)</text>`, `<text class="tiny" x="40" y="74">32 registers × 32 bits = 1,024 flip-flops; a filled cell = a bit at 1 (values replayed from the recorded writes)</text>`);
      const last = S.k > 0 ? T.R.rd[S.k - 1] : -1;
      for (let r = 0; r < 32; r++) h += bitRow(86 + r * 16.5, `${ABI[r].padEnd(4)} ${V(regs[r]).padStart(S.beginner ? 0 : 0)}`, regs[r], 32, "", r === last ? "w" : "");
    } else if (["f2d", "d2e", "e2w", "wb"].includes(id)) {
      const s = ["f2d", "d2e", "e2w", "wb"].indexOf(id), e = inWin ? T.P.slots[i][s] : null;
      const W = { f2d: 98, d2e: 205, e2w: 237, wb: 204 }[id];
      h += L(`<text class="tiny" x="40" y="74">Élément de la file : ${W} bascules ; enregistrés dans la trace : adresse, instruction, époque. Les autres champs (gris) ne sont pas enregistrés.</text>`, `<text class="tiny" x="40" y="74">Queue element: ${W} flip-flops; recorded in the trace: address, instruction, epoch. The other fields (grey) are not recorded.</text>`);
      if (!inWin) h += L(`<text class="lbl" x="40" y="110">Hors de la fenêtre du pipeline : contenu non enregistré à ce cycle.</text>`, `<text class="lbl" x="40" y="110">Outside the pipeline window: contents not recorded at this cycle.</text>`);
      else if (!e) h += L(`<text class="lbl" x="40" y="110">File vide à ce cycle.</text>`, `<text class="lbl" x="40" y="110">Queue empty at this cycle.</text>`);
      else {
        const d = decode(e.inst, e.pc);
        h += bitRow(100, L("valide", "valid"), 1, 1, L("l'élément est présent", "the element is present")) + bitRow(136, "pc", e.pc, 32, S.beginner ? placeOf(T, e.pc) : "0x" + hex(e.pc)) +
          bitRow(186, "instruction", e.inst, 32, escapeHtml(S.beginner ? plain(d, null, plainCtx(T)) : d.text)) +
          bitRow(236, L("époque", "epoch"), e.ep >= 0 ? e.ep : null, 1, L("change à chaque saut mal prédit", "changes at every mispredicted jump")) + bitRow(272, L("autres champs", "other fields"), null, 32, L("non enregistrés", "not recorded"));
        // champs de l'instruction (format RISC-V) ; un champ de registre n'en est un que si l'instruction l'utilise
        const imm = L("partie de la constante (immédiat)", "part of the constant (immediate)");
        const rw = L("registre écrit : ", "register written: "), rr = L("registre lu : ", "register read: "), va = L("variante de l'opération", "variant of the operation");
        const F = [["opcode", 0, 7, L("type d'instruction", "type of instruction")], ["rd", 7, 5, d.writes !== null ? rw + ABI[(e.inst >>> 7) & 31] : imm],
          ["funct3", 12, 3, va], ["rs1", 15, 5, d.uses.includes(d.rs1) ? rr + ABI[d.rs1] : imm],
          ["rs2", 20, 5, d.uses.length === 2 ? rr + ABI[d.rs2] : imm], ["funct7", 25, 7, d.uses.length === 2 && d.cls !== "store" && d.cls !== "branch" ? va : imm]];
        h += `<text class="h2" x="40" y="336">${L("L'INSTRUCTION, CHAMP PAR CHAMP", "THE INSTRUCTION, FIELD BY FIELD")}</text>`;
        F.forEach(([n, lo, w, what], k) => { const v = (e.inst >>> lo) & ((1 << w) - 1); h += bitRow(350 + k * 40, n, v, w, `${v} : ${what}`); });
      }
    } else if (id === "pc_") {
      h += inWin ? bitRow(110, "pc", T.P.fpc[i], 32, S.beginner ? placeOf(T, T.P.fpc[i]) : "0x" + hex(T.P.fpc[i])) + bitRow(150, L("époque (lecture)", "epoch (fetch)"), T.P.fe[i], 1, "") :
        L(`<text class="lbl" x="40" y="110">Hors de la fenêtre du pipeline : registre non enregistré à ce cycle.</text>`, `<text class="lbl" x="40" y="110">Outside the pipeline window: register not recorded at this cycle.</text>`);
    } else if (id === "exe") {
      const e = inWin ? T.P.slots[i][1] : null;
      if (!e) h += `<text class="lbl" x="40" y="110">${inWin ? L("Rien à exécuter à ce cycle (file d2e vide).", "Nothing to execute at this cycle (d2e queue empty).") : L("Hors de la fenêtre du pipeline.", "Outside the pipeline window.")}</text>`;
      else {
        const d = decode(e.inst, e.pc), a = regs[d.rs1] >>> 0, b = (d.uses.length === 2 ? regs[d.rs2] : (d.imm | 0)) >>> 0;
        h += `<text class="lbl" x="40" y="96">${escapeHtml(S.beginner ? plain(d, regs, plainCtx(T)) : d.text)}</text>`;
        h += bitRow(120, L("opérande A", "operand A"), a, 32, V(a)) + bitRow(150, L("opérande B", "operand B"), b, 32, V(b));
        if (["add", "addi"].includes(d.mn) || d.text.startsWith("li ") || d.text.startsWith("mv ")) {
          let carry = 0, cv = 0; const sum = (a + b) >>> 0;
          for (let k = 0; k < 32; k++) { const x = (a >>> k) & 1, y = (b >>> k) & 1; cv |= carry << k; carry = (x & y) | (x & carry) | (y & carry); }
          h += bitRow(190, L("retenues", "carries"), cv, 32, L("calculées bit à bit", "computed bit by bit")) + bitRow(230, L("somme", "sum"), sum, 32, V(sum)) +
            L(`<text class="tiny" x="40" y="280">L'additionneur est fait de cellules CCU2 (2 bits chacune) comme celles du niveau « tuile » : chaque bit de la somme est un OU exclusif de A, B et de la retenue.</text>`, `<text class="tiny" x="40" y="280">The adder is made of CCU2 cells (2 bits each) like those of the “tile” level: each bit of the sum is an XOR of A, B and the carry.</text>`);
        } else h += L(`<text class="tiny" x="40" y="200">Opération : ${escapeHtml(d.mn || d.text)} ; le résultat est écrit au retrait (bloc « écriture »).</text>`, `<text class="tiny" x="40" y="200">Operation: ${escapeHtml(d.mn || d.text)}; the result is written at retirement (“write-back” block).</text>`);
      }
    } else h += L(`<text class="lbl" x="40" y="110">Ce bloc n'a pas de vue en bits ; sa réalisation physique est au niveau FPGA.</text>`, `<text class="lbl" x="40" y="110">This block has no bit view; its physical realisation is at the FPGA level.</text>`);
    g.innerHTML = h;
  }
  // Explications des niveaux (mode Explorer), avec leur fidélité.
  function showLevelInfo(level) {
    const D = typeof FPGA_DATA !== "undefined" ? FPGA_DATA : null, back = PARENT[level];
    let h = "";
    if (LANG === "en") h = levelInfoEn(level, D);
    else if (level === "fpga") {
      const n = D ? D.plc.length : 0;
      h = `<h3>Le FPGA vu de dessus</h3><p class="one">Une grille de ${D ? D.rows : "?"} × ${D ? D.cols : "?"} tuiles. Chaque petit carré clair est une tuile logique utilisée par Aizelin (processeur et system.v) : ${n.toLocaleString("fr-FR")} tuiles.</p>` +
        `<h4>Ce que montre la vue</h4><p>${fid("r")} Placement réel : la configuration écrite par nextpnr, celle qui deviendrait le flux binaire chargé dans la puce${D && D.note ? ` (${escapeHtml(D.note)})` : ""}. Composant placé : ${D ? D.device : "?"}, la puce même de la carte ECP5-5G Evaluation Board.</p>` +
        `<h4>Légende</h4><p>Carré clair : logique (plus il est opaque, plus ses 8 LUT sont utilisées) ; <span style="color:var(--bp-read)">bleu clair</span> : additionneurs à retenue ; <span style="color:#ffd34d">jaune</span> : RAM distribuée ; cadre magenta : bloc RAM (DP16KD) ou multiplieur (MULT18X18D).</p>` +
        `<p>Cliquez sur une tuile pour voir ses tranches et ses LUT. <button type="button" data-lvl-go="die">Vue logique : le processeur</button></p>`;
    } else if (level === "tile") {
      h = `<h3>Une tuile : 4 tranches</h3><p class="one">Chaque tranche contient deux LUT (petites mémoires de 16 bits qui calculent n'importe quelle fonction de 4 entrées) et deux bascules (qui gardent un bit d'un cycle à l'autre).</p>` +
        `<h4>Ce que montre la vue</h4><p>${fid("r")} Modes, tables de vérité (INIT) et bascules utilisées : lus dans la configuration de nextpnr. Ce qu'une LUT calcule pour Aizelin (quel signal du processeur) n'est pas connu ici : les noms disparaissent à la synthèse.</p>` +
        `<p>Cliquez sur une LUT pour l'ouvrir.</p>`;
    } else if (level === "lut") {
      h = `<h3>Une LUT, de l'intérieur</h3><p class="one">16 cellules mémoire gardent la table de vérité ; les 4 entrées choisissent l'une d'elles par un arbre de multiplexeurs. Ici : ${escapeHtml(lutFunction(st.lut.init))}.</p>` +
        `<h4>Ce que montre la vue</h4><p>${fid("r")} La table de vérité est la vraie, lue dans la configuration. ${fid("i")} Les valeurs des entrées sont celles que vous choisissez : la simulation du Verilog ne dit pas quelle LUT porte quel signal.</p>` +
        `<p><button type="button" data-lvl-go="cmos">Descendre : les transistors</button></p>`;
    } else if (level === "cmos") {
      h = `<h3>Des transistors</h3><p class="one">Un inverseur CMOS : quand l'entrée vaut 1, le transistor NMOS conduit et relie la sortie à la masse (0) ; quand elle vaut 0, c'est le PMOS qui la relie à l'alimentation (1). Basculez l'entrée pour voir les électrons charger ou décharger la sortie.</p>` +
        `<h4>Ce que montre la vue</h4><p>${fid("i")} Schéma générique : le principe de toute logique CMOS, pas le dessin de l'ECP5, dont la disposition des transistors n'est pas publique.</p>` +
        `<p><button type="button" data-lvl-go="si">Descendre : le silicium</button></p>`;
    } else if (level === "si") {
      h = `<h3>Dans le silicium</h3><p class="one">Le même inverseur en coupe : des zones dopées dans le silicium, une couche d'oxyde très mince, les grilles, puis le métal qui relie tout. Sous la grille du transistor qui conduit, un canal se forme : les électrons (NMOS) ou les trous (PMOS) y circulent d'une diffusion à l'autre.</p>` +
        `<h4>Ce que montre la vue</h4><p>${fid("i")} Coupe générique, proportions non respectées ; l'entrée est celle choisie au niveau des transistors.</p>`;
    } else if (level === "bits") {
      h = `<h3>Les bits d'un bloc</h3><p class="one">Le bloc vu comme ce qu'il est physiquement : des bascules, chacune gardant un bit d'un cycle à l'autre. Avancez dans la trace pour les voir changer.</p>` +
        `<h4>Ce que montre la vue</h4><p>${fid("m")} contenu des files et adresse lue ; ${fid("c")} registres (rejoués) et retenues de l'addition (calculées bit à bit à partir des opérandes).</p>`;
    }
    if (back) h += `<p><button type="button" data-lvl-go="${back}">${L("Remonter", "Go up")} : ${LEVELS[back].name}</button></p>`;
    $("v3-info").innerHTML = linkProofs(h);
  }

  // provenance de lab/fpga-data.js (scripts/lab-fpga.sh, en français)
  const noteEn = (t) => t.replace("matériel de main", "hardware of main").replace("Verilog régénéré le", "Verilog regenerated on")
    .replace(/ à ([0-9a-f]{7})/, " at $1").replace("graine", "seed").replace("horloge du processeur", "processor clock").replace("au plus", "at most");
  function levelInfoEn(level, D) {
    const n = D ? D.plc.length : 0, wv = "<h4>What the view shows</h4>";
    if (level === "fpga") return `<h3>The FPGA seen from above</h3><p class="one">A grid of ${D ? D.rows : "?"} × ${D ? D.cols : "?"} tiles. Each small light square is a logic tile used by Aizelin (processor and system.v): ${nf(n)} tiles.</p>` +
      `${wv}<p>${fid("r")} Real placement: the configuration written by nextpnr, the one that would become the bitstream loaded into the chip${D && D.note ? ` (${escapeHtml(noteEn(D.note))})` : ""}. Device placed: ${D ? D.device : "?"}, the very chip of the ECP5-5G Evaluation Board.</p>` +
      `<h4>Legend</h4><p>Light square: logic (the more opaque, the more of its 8 LUTs are used); <span style="color:var(--bp-read)">light blue</span>: carry adders; <span style="color:#ffd34d">yellow</span>: distributed RAM; magenta frame: RAM block (DP16KD) or multiplier (MULT18X18D).</p>` +
      `<p>Click a tile to see its slices and LUTs. <button type="button" data-lvl-go="die">Logical view: the processor</button></p>`;
    if (level === "tile") return `<h3>A tile: 4 slices</h3><p class="one">Each slice holds two LUTs (small 16-bit memories that compute any function of 4 inputs) and two flip-flops (which keep a bit from one cycle to the next).</p>` +
      `${wv}<p>${fid("r")} Modes, truth tables (INIT) and flip-flops used: read in nextpnr's configuration. What a LUT computes for Aizelin (which signal of the processor) is not known here: the names disappear at synthesis.</p><p>Click a LUT to open it.</p>`;
    if (level === "lut") return `<h3>A LUT, from inside</h3><p class="one">16 memory cells keep the truth table; the 4 inputs pick one of them through a tree of multiplexers. Here: ${escapeHtml(lutFunction(st.lut.init))}.</p>` +
      `${wv}<p>${fid("r")} The truth table is the real one, read in the configuration. ${fid("i")} The values of the inputs are the ones you choose: the simulation of the Verilog does not say which LUT carries which signal.</p>` +
      `<p><button type="button" data-lvl-go="cmos">Go down: the transistors</button></p>`;
    if (level === "cmos") return `<h3>Transistors</h3><p class="one">A CMOS inverter: when the input is 1, the NMOS transistor conducts and connects the output to ground (0); when it is 0, the PMOS connects it to the supply (1). Toggle the input to see the electrons charge or discharge the output.</p>` +
      `${wv}<p>${fid("i")} Generic diagram: the principle of all CMOS logic, not the layout of the ECP5, whose transistor layout is not public.</p>` +
      `<p><button type="button" data-lvl-go="si">Go down: the silicon</button></p>`;
    if (level === "si") return `<h3>In the silicon</h3><p class="one">The same inverter in cross-section: doped regions in the silicon, a very thin oxide layer, the gates, then the metal that connects everything. Under the gate of the transistor that conducts, a channel forms: the electrons (NMOS) or the holes (PMOS) flow through it from one diffusion to the other.</p>` +
      `${wv}<p>${fid("i")} Generic cross-section, not to scale; the input is the one chosen at the transistor level.</p>`;
    if (level === "bits") return `<h3>The bits of a block</h3><p class="one">The block seen as what it physically is: flip-flops, each keeping a bit from one cycle to the next. Move through the trace to see them change.</p>` +
      `${wv}<p>${fid("m")} contents of the queues and fetch address; ${fid("c")} registers (replayed) and carries of the addition (computed bit by bit from the operands).</p>`;
    return "";
  }
  // Programme chargé au démarrage : un bouton par trace du sélecteur d'exemples (image vérifiée, programmes nus).
  function buildProgs() {
    const box = $("v3-proglist"); if (!box) return;
    box.innerHTML = "";
    for (const o of $("tracesel").options) {
      const b = el("button", "", { type: "button", textContent: o.textContent.split(/ ?[:(]/)[0] });
      b.dataset.trace = o.value; b.title = o.textContent; b.setAttribute("aria-pressed", "false");
      b.onclick = () => { $("tracesel").value = o.value; $("tracesel").dispatchEvent(new Event("change")); };
      box.appendChild(b);
    }
  }
  // Votre programme : seulement quand la page est servie par scripts/lab-serve.py, qui l'assemble, le simule sur
  // le Verilog avec le banc de trace et, s'il le peut, le rejoue contre la spécification et Sail.  Le service
  // ajoute window.AIZELIN_SERVE à la page ; ailleurs (fichier local, autre serveur, artifact), rien n'est sondé.
  const OWN = L("votre programme", "your program");
  const OWN_SRC = LANG === "en" ? `# Your program: RV32IM, machine mode, no kernel, loaded at address 0.
# Provided by lib.s: putc (byte a0), puts (string at a0), putu (a0 in decimal), puthex (a0 in hexadecimal).
    .text
    .globl _start
_start:
    li    sp, 0x8000
    la    a0, title
    call  puts
    li    s0, 1            # squares from 1 to 10
1:  mul   a0, s0, s0
    call  putu
    li    a0, ' '
    call  putc
    addi  s0, s0, 1
    li    t0, 10
    ble   s0, t0, 1b
    li    a0, '\\n'
    call  putc
end:
    j     end

    .data
title:
    .asciz "Squares: "
` : `# Votre programme : RV32IM, mode machine, sans noyau, chargé à l'adresse 0.
# Fournis par lib.s : putc (octet a0), puts (chaîne en a0), putu (a0 en décimal), puthex (a0 en hexadécimal).
    .text
    .globl _start
_start:
    li    sp, 0x8000
    la    a0, titre
    call  puts
    li    s0, 1            # carrés de 1 à 10
1:  mul   a0, s0, s0
    call  putu
    li    a0, ' '
    call  putc
    addi  s0, s0, 1
    li    t0, 10
    ble   s0, t0, 1b
    li    a0, '\\n'
    call  putc
fin:
    j     fin

    .data
titre:
    .asciz "Carrés : "
`;
  // Deux façons de simuler un programme écrit dans la page : le service local (assembleur GNU, Verilator, puis
  // spécification et Sail) quand il sert la page ; sinon, dans le navigateur, l'assembleur rvasm.js et le Verilog
  // compilé en WebAssembly (lab/sim, scripts/lab-wasm.sh), chargé au premier usage.
  function ownService() {
    if (!window.AIZELIN_SERVE) { setupOwn(null); return; }   // marque ajoutée à la page par scripts/lab-serve.py
    fetch("api/ping", { headers: { "X-Aizelin": "1" } }).then((r) => r.ok ? r.json() : null).then((info) => setupOwn(info && info.ok ? info : null))
      .catch(() => setupOwn(null));
  }
  function setupOwn(info) {
    const b = el("button", "", { type: "button", textContent: OWN });
    b.dataset.trace = OWN; b.title = L("écrire un programme, le simuler sur le Verilog", "write a program, simulate it on the Verilog"); b.setAttribute("aria-pressed", "false");
    b.onclick = () => { $("v3-own").hidden = !$("v3-own").hidden; };
    $("v3-proglist").appendChild(b);
    $("v3-src").value = OWN_SRC;
    if (info) {
      $("v3-owncyc").max = info.max_cycles;
      $("v3-ownst").textContent = [L("simulé par le service local", "simulated by the local service"), info.spec ? L("rejoué contre la spécification extraite de Coq", "replayed against the specification extracted from Coq") : "",
        info.sail ? L("confronté au modèle officiel Sail", "checked against the official Sail model") : ""].filter(Boolean).join(", ");
      $("v3-ownrun").onclick = runOwn;
    } else {
      $("v3-owncyc").max = 100000;
      $("v3-ownst").textContent = L("simulé dans votre navigateur : le Verilog du processeur compilé en WebAssembly (pour le rejeu contre la spécification et Sail, servir la page par scripts/lab-serve.py)", "simulated in your browser: the processor's Verilog compiled to WebAssembly (to replay against the specification and Sail, serve the page with scripts/lab-serve.py)");
      $("v3-ownrun").onclick = runOwnBrowser;
    }
  }
  let simLoading = null;
  function loadSim() {
    if (window.createSim) return Promise.resolve();
    if (!simLoading) simLoading = new Promise((ok, ko) => {
      // page exportée (scripts/lab-export.py) : sim.js est dans la page (LAB_SIM)
      const s = document.createElement("script"); s.onload = ok;
      s.src = window.LAB_SIM ? URL.createObjectURL(new Blob([window.LAB_SIM.js], { type: "text/javascript" })) : "sim/sim.js";
      s.onerror = () => { simLoading = null; ko(new Error(L("simulateur introuvable (lab/sim/sim.js) : le construire avec scripts/lab-wasm.sh", "simulator not found (lab/sim/sim.js): build it with scripts/lab-wasm.sh"))); };
      document.head.appendChild(s);
    });
    return simLoading;
  }
  // ligne « #@ banc +mtimecmp=<hex> » d'un programme écrit dans la page : une seule, de cette forme exacte, comme dans
  // scripts/lab-prog.sh (comparateur du CLINT réglé par le banc juste après le reset, verif/lab/tb_lab.v)
  function bancOf(src) {
    const m = src.replace(/\r/g, "").match(/^#@ banc .*$/gm);
    if (!m) return null;
    const v = m.length === 1 && /^#@ banc (\+mtimecmp=[0-9a-fA-F]{1,16})$/.exec(m[0]);
    if (!v) throw new Error(L("« #@ banc » refusé : une seule ligne, seule l'option +mtimecmp=<hex> est admise",
      "“#@ banc” refused: a single line, only the option +mtimecmp=<hex> is allowed"));
    return v[1];
  }
  async function runOwnBrowser() {
    const btn = $("v3-ownrun"), stat = $("v3-ownst"), log = $("v3-ownlog"), N = Math.max(5000, Math.min(100000, +$("v3-owncyc").value || 20000));
    btn.disabled = true; log.hidden = true;
    try {
      stat.textContent = L("assemblage…", "assembling…");
      const lib = window.LAB_SIM ? window.LAB_SIM.lib : await (await fetch("sim/lib.s")).text();
      const a = RVASM.assemble($("v3-src").value + '\n    .text\n    .include "lib.s"\n', { "lib.s": lib }), banc = bancOf($("v3-src").value);
      stat.textContent = L("chargement du simulateur…", "loading the simulator…"); await loadSim();
      stat.textContent = L(`simulation de ${nf(N)} cycles sur le Verilog…`, `simulating ${nf(N)} cycles on the Verilog…`);
      await new Promise((r) => setTimeout(r, 30));
      const wasm = window.LAB_SIM ? { wasmBinary: Uint8Array.from(atob(window.LAB_SIM.wasm), (c) => c.charCodeAt(0)) } : {};
      const M = await createSim({ print: () => {}, printErr: () => {}, locateFile: (p) => "sim/" + p, ...wasm });
      for (let k = 0; k < 4; k++) { let s = ""; for (let i = 0; i < a.ram.length / 4; i++) s += a.ram[4 * i + k].toString(16).padStart(2, "0") + "\n"; M.FS.writeFile(`program${k}.hex`, s); }
      const t0 = performance.now();
      M.callMain([`+cycles=${N}`, "+trace=raw.txt", "+pipefrom=0", `+pipelen=${N}`].concat(banc ? [banc] : []));
      const raw = M.FS.readFile("raw.txt", { encoding: "utf8" }), ms = Math.round(performance.now() - t0);
      const { trace, report } = browserTrace(a, raw, banc);
      stat.textContent = L(`simulé dans le navigateur en ${nf(ms / 1000)} s ; la trace est chargée`, `simulated in the browser in ${nf(ms / 1000)} s; the trace is loaded`);
      log.textContent = report; log.hidden = false;
      load(trace, OWN);
    } catch (e) {
      stat.textContent = L("échec : voir le journal", "failed: see the log"); log.textContent = e.message; log.hidden = false;
    } finally { btn.disabled = false; }
  }
  // Trace du Lab à partir de la trace brute du banc et de l'image, comme scripts/lab-prog.py et lab-trace.py :
  // en-tête (programme, disposition, étiquettes), mots de l'image, événements ; contrôles légers (instructions
  // retirées = mots de l'image, écart entre deux écritures sur le port).
  function browserTrace(a, raw, banc) {
    const w = (i) => a.ram[i] | (a.ram[i + 1] << 8) | (a.ram[i + 2] << 16) | (a.ram[i + 3] << 24);
    const ev = raw.split("\n").filter((l) => l && l[0] !== "#");
    let bad = 0, n = 0; const cc = [];
    for (const l of ev) {
      if (l[0] === "R") { const f = l.split(" "), pc = parseInt(f[3], 16); n++; if (pc < a.ram.length && (w(pc) >>> 0) !== (parseInt(f[4], 16) >>> 0)) bad++; }
      else if (l[0] === "C") cc.push(+l.split(" ")[1]);
    }
    let gap = Infinity; for (let i = 1; i < cc.length; i++) gap = Math.min(gap, cc[i] - cc[i - 1]);
    const head = ["# aizelin-lab trace 1",
      "# note programme nu chargé à la place de l'image vérifiée : ni noyau ni processus ; seul le théorème du processeur (KamiPrivEnd.p4mm_priv_sound) couvre son exécution, les théorèmes du système portent sur l'image vérifiée.",
      "# note simulé dans le navigateur (Verilog compilé en WebAssembly, même banc de trace) ; non rejoué contre la spécification ni contre Sail.",
      "# programme votre programme|programme écrit dans la page, assemblé et simulé dans le navigateur."];
    if (banc) head.push("# banc " + banc);
    head.push(`# region 0 ${a.etext.toString(16)} prog M programme|votre programme, exécuté en mode machine depuis l'adresse 0, sans noyau`);
    if (a.end > a.data) head.push(`# region ${a.data.toString(16)} ${a.end.toString(16)} pdata - données|données du programme (.data)`);
    head.push("# region 7000 8000 pdata - pile|pile du programme (sp = 0x8000 au départ)");
    for (const [ad, nm] of a.labels) head.push(`# label ${ad.toString(16)} ${nm}`);
    if (gap < 270) head.push(`# note deux écritures sur le port à ${gap} cycles d'écart (moins de 270 : octet perdu sur la carte) ; la simulation, elle, les reçoit tous`);
    head.push("# image : mots non nuls de program0..3.hex (adresse, mot)");
    for (let i = 0; i < a.ram.length; i += 4) { const x = w(i) >>> 0; if (x) head.push(`I ${i.toString(16)} ${x.toString(16).padStart(8, "0")}`); }
    const report = L(`${nf(n)} instructions retirées, ${cc.length} octets écrits sur le port ; ` +
      (bad ? `${bad} instructions retirées ne sont pas le mot de l'image (code modifié en cours d'exécution ?)` : "chaque instruction retirée est le mot de l'image à son adresse") + ".",
      `${nf(n)} instructions retired, ${cc.length} bytes written to the port; ` +
      (bad ? `${bad} retired instructions are not the word of the image (code modified while running?)` : "every retired instruction is the word of the image at its address") + ".");
    return { trace: head.concat(ev).join("\n") + "\n", report };
  }
  function runOwn() {
    const btn = $("v3-ownrun"), stat = $("v3-ownst"), log = $("v3-ownlog");
    btn.disabled = true; stat.textContent = L("assemblage et simulation…", "assembling and simulating…"); log.hidden = true;
    fetch("api/run", { method: "POST", headers: { "X-Aizelin": "1", "Content-Type": "application/json" },
      body: JSON.stringify({ source: $("v3-src").value, cycles: +$("v3-owncyc").value || 20000 }) })
      .then((r) => r.json()).then((res) => {
        btn.disabled = false;
        if (res.error) { stat.textContent = L("échec : voir le journal", "failed: see the log"); log.textContent = res.error; log.hidden = false; return; }
        stat.textContent = L("simulé ; la trace est chargée", "simulated; the trace is loaded");
        log.textContent = res.log; log.hidden = false;
        load(res.trace, OWN);
      }).catch((e) => { btn.disabled = false; stat.textContent = L("service injoignable : ", "service unreachable: ") + e.message; });
  }
  function onLoad() {
    st.follow = null;
    const T = S.T;
    document.querySelectorAll("#v3-proglist button").forEach((b) => b.setAttribute("aria-pressed", b.dataset.trace === S.name));
    $("v3-progdesc").textContent = T.prog ? T.prog.desc + L(" Programme nu : ni noyau ni processus, seul le théorème du processeur couvre son exécution.", " Bare program: no kernel, no processes; only the processor's theorem covers its execution.") :
      T.notes.length ? L("Image modifiée (hors des théorèmes) : ", "Modified image (outside the theorems): ") + T.notes.join(" ") :
      L("Image vérifiée : amorçage, micronoyau et deux processus compilés par CompCert, qui s'échangent « Hello from CompCert » ; les théorèmes du système portent sur cette image.",
        "Verified image: boot code, microkernel and two processes compiled by CompCert, which exchange “Hello from CompCert”; the system's theorems are about this image.");
    $("v3-gowin").hidden = fullWin(T);
    if (st.mode === "live") $("v3-info").innerHTML = liveIntro(T);
    render();
    // visite guidée : démarrée après le chargement de la démonstration, arrêtée si l'on change de trace
    if (st.tourPending) { st.tourPending = false; if (S.name === TOUR_TRACE) startTour(); }
    else if (st.tour) endTour();
  }
  document.addEventListener("DOMContentLoaded", () => { buildProgs(); ownService(); });
  // changement de niveau de lecture (débutant, expert) : le trajet suivi est réécrit
  const refresh = () => { if (st.mode === "follow") st.follow = null; render(); };
  return { render, onLoad, refresh, stopLive: () => livePlay(false) };
})();
