// Définitions communes des deux "modèles" (matériel et QEMU) pour riscv-arch-test 3.9.1.
// Le cœur testé n'a ni CSR ni traps : on ne définit que ce que les tests de base utilisent.
#ifndef _MODEL_COMMON_H
#define _MODEL_COMMON_H

#define RVMODEL_DATA_BEGIN                                           \
  .align 4; .global begin_signature; begin_signature:

#define RVMODEL_DATA_END                                             \
  .align 4; .global end_signature; end_signature:

#define RVMODEL_BOOT
#define RVMODEL_MTVEC_ALIGN 6
#define RVMODEL_IO_INIT
#define RVMODEL_IO_WRITE_STR(_R, _STR)
#define RVMODEL_IO_CHECK()
#define RVMODEL_IO_ASSERT_GPR_EQ(_S, _R, _I)
#define RVMODEL_IO_ASSERT_SFPR_EQ(_F, _R, _I)
#define RVMODEL_IO_ASSERT_DFPR_EQ(_D, _R, _I)
#define RVMODEL_SET_MSW_INT
#define RVMODEL_CLEAR_MSW_INT
#define RVMODEL_CLEAR_MTIMER_INT
#define RVMODEL_CLEAR_MEXT_INT
#define RVMODEL_FENCEI

#endif
