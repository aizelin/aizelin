  // ---- Vérification formelle (T6, scripts/formal-system.sh) : le décodage du système et le protocole de réponse ----
  // Vu du cœur (port `obtain_rq_get` / `send_rs_put` de mkTop, remplacé ici par un bouchon aux sorties libres) :
  // une requête d'adresse < 2^(LGSZW+2) va à la RAM et reçoit sa réponse au cycle suivant ; une requête sur l'un des
  // registres MMIO connus (GPIO, SPI, CLINT) reçoit une réponse « instantanée », le même cycle ; toute autre adresse
  // ne reçoit aucune réponse (constat T6 : la spécification de Kami traite tout ce qui dépasse la mémoire comme
  // un appel externe `mmioExec` quelconque ; le matériel ne répond que pour ses registres).
`ifdef FORMAL
  wire f_req = en_obtain_rq_get;
  wire f_known_mmio = (mem_rq_addr == 32'h10012008 || mem_rq_addr == 32'h1001200c || mem_rq_addr == 32'h10024018 ||
                       mem_rq_addr == 32'h10024048 || mem_rq_addr == 32'h1002404c || mem_rq_addr == 32'h10012038 ||
                       mem_rq_addr == 32'h02004000 || mem_rq_addr == 32'h02004004 ||
                       mem_rq_addr == 32'h0200BFF8 || mem_rq_addr == 32'h0200BFFC);
  reg f_init = 1'b0;
  reg f_ram_req_prev = 1'b0;
  always @(posedge clk) begin
    f_init <= 1'b1;
    f_ram_req_prev <= f_req && rq_addr_is_bram;
  end
  // Hypothèse sur le cœur : pas de requête MMIO pendant qu'une réponse de la RAM est en route (le cœur de Kami
  // n'a qu'une requête de donnée en vol, et les requêtes du chargement initial sont toutes des requêtes RAM).
  always @(*) if (f_ram_req_prev && f_req) assume (rq_addr_is_bram);
  always @(*) begin
    // la fenêtre RAM : les adresses d'octets 0 .. 2^(LGSZW+2) - 1 (64 Kio pour LGSZW = 14)
    assert (rq_addr_is_bram == (mem_rq_addr < (32'd1 << (LGSZW + 2))));
    // les registres MMIO et la RAM sont disjoints
    assert (!(f_known_mmio && rq_addr_is_bram));
    // réponse instantanée exactement pour une requête sur un registre MMIO connu
    assert (instant_rs_en == (f_req && f_known_mmio));
    // réponse de la RAM exactement un cycle après une requête RAM
    if (f_init) assert (ram_rs_en == f_ram_req_prev);
    // sous l'hypothèse ci-dessus, jamais deux réponses le même cycle : celle présentée au cœur est la bonne
    assert (!(ram_rs_en && instant_rs_en));
    // le CLINT ne répond que pour ses adresses (incluses dans les registres connus)
    if (clint_hit) assert (f_known_mmio && !rq_addr_is_bram);
    // la lecture du port de sortie rend l'état des LED ; l'écriture y pose la lampe et l'octet 23:16
    if (f_req && !mem_rq_iswrite && mem_rq_addr == 32'h1001200c) assert (instant_rs == {8'h00, led, 16'h0000});
  end
  always @(posedge clk) if (f_init && $past(f_req && mem_rq_iswrite && mem_rq_addr == 32'h1001200c))
    assert (lightbulb == $past(mem_rq_data[23]));
`endif
