// Modèle « matériel » : la fin du test est une boucle infinie ; le banc Verilator lit la
// signature (begin_signature .. end_signature) dans la RAM après un nombre de cycles fixé.
#ifndef _COMPLIANCE_MODEL_H
#define _COMPLIANCE_MODEL_H
#include "model_common.h"
#define RVMODEL_HALT  arch_halt_loop: j arch_halt_loop;
#endif
