// Boucle de simulation de Verilator --main (5.020), plus l'écriture de la couverture à la fin : le main engendré
// par --binary n'appelle pas coveragep()->write().  Utilisé avec COV=1 par scripts/rv32i-random.sh et
// scripts/rvfi-sim.sh (banc de tête « tb ») ; coverage.dat est écrit dans le dossier courant de la simulation.
#include "verilated.h"
#include "verilated_cov.h"
#include "Vtb.h"

int main(int argc, char** argv, char**) {
    Verilated::debug(0);
    const std::unique_ptr<VerilatedContext> contextp{new VerilatedContext};
    contextp->commandArgs(argc, argv);
    const std::unique_ptr<Vtb> topp{new Vtb{contextp.get()}};
    while (!contextp->gotFinish()) {
        topp->eval();
        if (!topp->eventsPending()) break;
        contextp->time(topp->nextTimeSlot());
    }
    topp->final();
#if VM_COVERAGE
    contextp->coveragep()->write("coverage.dat");
#endif
    return 0;
}
