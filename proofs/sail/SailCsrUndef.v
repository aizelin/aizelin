(** * CSR inconnu de la spécification : le contrôle d'accès de Sail refuse (engendré par scripts/sail-gen-csr-undef.py)

    [csr_undef_check] : pour tout numéro [c] avec [ExecuteCSR.csr_exists (uint c) = false], [check_CSR c Machine acc = returnM false] pour tout [acc] :
    le modèle Sail refuse l'accès, comme la spécification (qui lève l'exception 2).  Les numéros que [is_CSR_accessible] mentionne ou que ses tranches
    atteignent (252) sont traités un par un par calcul ; les 3715 autres par [SS].

    Axiomes : aucun. *)

Set Default Timeout 900.
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import riscv.Spec.ExecuteCSR.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailCsr Aizelin.Sail.SailIllegalSail.
Import Defs.
Local Open Scope Z_scope.

Definition SPECIAL : list Z := [1; 2; 3; 8; 9; 10; 15; 17; 21; 256; 260; 261; 262; 266; 268; 269; 270; 271; 320; 321; 322; 323; 324; 333; 349; 384; 385; 512; 516; 517; 576; 577; 578; 579; 580; 589; 605; 640; 770; 771; 780; 781; 782; 783; 786; 796; 797; 798; 799; 800; 801; 802; 842; 843; 932; 933; 934; 935; 936; 937; 938; 939; 940; 941; 942; 943; 960; 961; 962; 963; 964; 965; 966; 967; 968; 969; 970; 971; 972; 973; 974; 975; 976; 977; 978; 979; 980; 981; 982; 983; 984; 985; 986; 987; 988; 989; 990; 991; 992; 993; 994; 995; 996; 997; 998; 999; 1000; 1001; 1002; 1003; 1004; 1005; 1006; 1007; 1448; 1536; 1538; 1539; 1540; 1541; 1542; 1543; 1546; 1548; 1549; 1550; 1551; 1554; 1557; 1562; 1564; 1565; 1566; 1567; 1603; 1604; 1605; 1610; 1664; 1704; 1824; 1825; 1826; 1827; 1828; 1829; 1830; 1831; 1832; 1833; 1834; 1835; 1836; 1837; 1838; 1839; 1840; 1841; 1842; 1843; 1844; 1845; 1846; 1847; 1848; 1849; 1850; 1851; 1852; 1853; 1854; 1855; 1863; 1879; 1952; 1953; 1954; 1955; 1956; 1957; 1960; 2817; 2945; 3072; 3073; 3074; 3075; 3076; 3077; 3078; 3079; 3080; 3081; 3082; 3083; 3084; 3085; 3086; 3087; 3088; 3089; 3090; 3091; 3092; 3093; 3094; 3095; 3096; 3097; 3098; 3099; 3100; 3101; 3102; 3103; 3104; 3105; 3106; 3200; 3201; 3202; 3203; 3204; 3205; 3206; 3207; 3208; 3209; 3210; 3211; 3212; 3213; 3214; 3215; 3216; 3217; 3218; 3219; 3220; 3221; 3222; 3223; 3224; 3225; 3226; 3227; 3228; 3229; 3230; 3231; 3488; 3602].

Definition SS : list Z :=
  List.filter (fun z => negb (ExecuteCSR.csr_exists z) && negb (existsb (Z.eqb z) SPECIAL)) (List.map Z.of_nat (List.seq 0 4096)).

Definition mwc (z: Z) : mword 12 := @mword_of_int 12 z.

Definition KS : list Z := [1; 2; 3; 8; 9; 10; 15; 17; 21; 256; 260; 261; 262; 266; 268; 269; 270; 271; 320; 321; 322; 323; 324; 333; 349; 384; 385; 512; 516; 517; 576; 577; 578; 579; 580; 589; 605; 640; 768; 769; 770; 771; 772; 773; 774; 778; 780; 781; 782; 783; 784; 786; 794; 796; 797; 798; 799; 800; 801; 802; 832; 833; 834; 835; 836; 842; 843; 1448; 1536; 1538; 1539; 1540; 1541; 1542; 1543; 1546; 1548; 1549; 1550; 1551; 1554; 1557; 1562; 1564; 1565; 1566; 1567; 1603; 1604; 1605; 1610; 1664; 1704; 1825; 1826; 1863; 1879; 1952; 1953; 1954; 1955; 1956; 1957; 1960; 2816; 2818; 2944; 2946; 3072; 3073; 3074; 3104; 3105; 3106; 3200; 3201; 3202; 3488; 3602; 3857; 3858; 3859; 3860; 3861].
Definition SLK : list Z := [25; 57; 88; 92; 96; 100].
Definition SLK4 : list Z := [58; 59; 60; 61; 62].

Lemma ssk : forallb (fun k => negb (existsb (Z.eqb k) SS)) KS = true.
Proof. vm_compute. reflexivity. Qed.

Lemma sslk : forallb (fun k => forallb (fun z => negb (Z.eqb (z / 32) k)) SS) SLK = true.
Proof. vm_compute. reflexivity. Qed.

Opaque SS.

Lemma kfalse (z: Z) : existsb (Z.eqb z) KS = true -> existsb (Z.eqb z) SS = false.
Proof.
  intros Hb. assert (H: In z KS) by (apply existsb_exists in Hb; destruct Hb as (x & Hx & Hq); apply Z.eqb_eq in Hq; subst x; exact Hx).
  pose proof (proj1 (forallb_forall _ _) ssk _ H) as E. apply Bool.negb_true_iff in E. exact E.
Qed.

Lemma slkfalse (z: Z) : existsb (Z.eqb z) SLK = true -> forallb (fun y => negb (Z.eqb (y / 32) z)) SS = true.
Proof. intros Hb. assert (H: In z SLK) by (apply existsb_exists in Hb; destruct Hb as (x & Hx & Hq); apply Z.eqb_eq in Hq; subst x; exact Hx).
  exact (proj1 (forallb_forall _ _) sslk _ H). Qed.

Lemma undef_001 (acc: CSRAccessType) : check_CSR (mwc 1) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_002 (acc: CSRAccessType) : check_CSR (mwc 2) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_003 (acc: CSRAccessType) : check_CSR (mwc 3) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_008 (acc: CSRAccessType) : check_CSR (mwc 8) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_009 (acc: CSRAccessType) : check_CSR (mwc 9) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_00A (acc: CSRAccessType) : check_CSR (mwc 10) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_00F (acc: CSRAccessType) : check_CSR (mwc 15) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_011 (acc: CSRAccessType) : check_CSR (mwc 17) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_015 (acc: CSRAccessType) : check_CSR (mwc 21) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_100 (acc: CSRAccessType) : check_CSR (mwc 256) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_104 (acc: CSRAccessType) : check_CSR (mwc 260) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_105 (acc: CSRAccessType) : check_CSR (mwc 261) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_106 (acc: CSRAccessType) : check_CSR (mwc 262) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_10A (acc: CSRAccessType) : check_CSR (mwc 266) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_10C (acc: CSRAccessType) : check_CSR (mwc 268) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_10D (acc: CSRAccessType) : check_CSR (mwc 269) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_10E (acc: CSRAccessType) : check_CSR (mwc 270) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_10F (acc: CSRAccessType) : check_CSR (mwc 271) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_140 (acc: CSRAccessType) : check_CSR (mwc 320) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_141 (acc: CSRAccessType) : check_CSR (mwc 321) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_142 (acc: CSRAccessType) : check_CSR (mwc 322) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_143 (acc: CSRAccessType) : check_CSR (mwc 323) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_144 (acc: CSRAccessType) : check_CSR (mwc 324) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_14D (acc: CSRAccessType) : check_CSR (mwc 333) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_15D (acc: CSRAccessType) : check_CSR (mwc 349) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_180 (acc: CSRAccessType) : check_CSR (mwc 384) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_181 (acc: CSRAccessType) : check_CSR (mwc 385) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_200 (acc: CSRAccessType) : check_CSR (mwc 512) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_204 (acc: CSRAccessType) : check_CSR (mwc 516) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_205 (acc: CSRAccessType) : check_CSR (mwc 517) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_240 (acc: CSRAccessType) : check_CSR (mwc 576) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_241 (acc: CSRAccessType) : check_CSR (mwc 577) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_242 (acc: CSRAccessType) : check_CSR (mwc 578) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_243 (acc: CSRAccessType) : check_CSR (mwc 579) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_244 (acc: CSRAccessType) : check_CSR (mwc 580) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_24D (acc: CSRAccessType) : check_CSR (mwc 589) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_25D (acc: CSRAccessType) : check_CSR (mwc 605) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_280 (acc: CSRAccessType) : check_CSR (mwc 640) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_302 (acc: CSRAccessType) : check_CSR (mwc 770) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_303 (acc: CSRAccessType) : check_CSR (mwc 771) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_30C (acc: CSRAccessType) : check_CSR (mwc 780) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_30D (acc: CSRAccessType) : check_CSR (mwc 781) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_30E (acc: CSRAccessType) : check_CSR (mwc 782) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_30F (acc: CSRAccessType) : check_CSR (mwc 783) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_312 (acc: CSRAccessType) : check_CSR (mwc 786) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_31C (acc: CSRAccessType) : check_CSR (mwc 796) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_31D (acc: CSRAccessType) : check_CSR (mwc 797) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_31E (acc: CSRAccessType) : check_CSR (mwc 798) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_31F (acc: CSRAccessType) : check_CSR (mwc 799) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_320 (acc: CSRAccessType) : check_CSR (mwc 800) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_321 (acc: CSRAccessType) : check_CSR (mwc 801) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_322 (acc: CSRAccessType) : check_CSR (mwc 802) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_34A (acc: CSRAccessType) : check_CSR (mwc 842) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_34B (acc: CSRAccessType) : check_CSR (mwc 843) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3A4 (acc: CSRAccessType) : check_CSR (mwc 932) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3A5 (acc: CSRAccessType) : check_CSR (mwc 933) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3A6 (acc: CSRAccessType) : check_CSR (mwc 934) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3A7 (acc: CSRAccessType) : check_CSR (mwc 935) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3A8 (acc: CSRAccessType) : check_CSR (mwc 936) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3A9 (acc: CSRAccessType) : check_CSR (mwc 937) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3AA (acc: CSRAccessType) : check_CSR (mwc 938) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3AB (acc: CSRAccessType) : check_CSR (mwc 939) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3AC (acc: CSRAccessType) : check_CSR (mwc 940) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3AD (acc: CSRAccessType) : check_CSR (mwc 941) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3AE (acc: CSRAccessType) : check_CSR (mwc 942) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3AF (acc: CSRAccessType) : check_CSR (mwc 943) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3C0 (acc: CSRAccessType) : check_CSR (mwc 960) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3C1 (acc: CSRAccessType) : check_CSR (mwc 961) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3C2 (acc: CSRAccessType) : check_CSR (mwc 962) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3C3 (acc: CSRAccessType) : check_CSR (mwc 963) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3C4 (acc: CSRAccessType) : check_CSR (mwc 964) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3C5 (acc: CSRAccessType) : check_CSR (mwc 965) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3C6 (acc: CSRAccessType) : check_CSR (mwc 966) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3C7 (acc: CSRAccessType) : check_CSR (mwc 967) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3C8 (acc: CSRAccessType) : check_CSR (mwc 968) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3C9 (acc: CSRAccessType) : check_CSR (mwc 969) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3CA (acc: CSRAccessType) : check_CSR (mwc 970) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3CB (acc: CSRAccessType) : check_CSR (mwc 971) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3CC (acc: CSRAccessType) : check_CSR (mwc 972) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3CD (acc: CSRAccessType) : check_CSR (mwc 973) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3CE (acc: CSRAccessType) : check_CSR (mwc 974) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3CF (acc: CSRAccessType) : check_CSR (mwc 975) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3D0 (acc: CSRAccessType) : check_CSR (mwc 976) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3D1 (acc: CSRAccessType) : check_CSR (mwc 977) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3D2 (acc: CSRAccessType) : check_CSR (mwc 978) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3D3 (acc: CSRAccessType) : check_CSR (mwc 979) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3D4 (acc: CSRAccessType) : check_CSR (mwc 980) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3D5 (acc: CSRAccessType) : check_CSR (mwc 981) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3D6 (acc: CSRAccessType) : check_CSR (mwc 982) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3D7 (acc: CSRAccessType) : check_CSR (mwc 983) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3D8 (acc: CSRAccessType) : check_CSR (mwc 984) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3D9 (acc: CSRAccessType) : check_CSR (mwc 985) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3DA (acc: CSRAccessType) : check_CSR (mwc 986) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3DB (acc: CSRAccessType) : check_CSR (mwc 987) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3DC (acc: CSRAccessType) : check_CSR (mwc 988) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3DD (acc: CSRAccessType) : check_CSR (mwc 989) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3DE (acc: CSRAccessType) : check_CSR (mwc 990) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3DF (acc: CSRAccessType) : check_CSR (mwc 991) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3E0 (acc: CSRAccessType) : check_CSR (mwc 992) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3E1 (acc: CSRAccessType) : check_CSR (mwc 993) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3E2 (acc: CSRAccessType) : check_CSR (mwc 994) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3E3 (acc: CSRAccessType) : check_CSR (mwc 995) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3E4 (acc: CSRAccessType) : check_CSR (mwc 996) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3E5 (acc: CSRAccessType) : check_CSR (mwc 997) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3E6 (acc: CSRAccessType) : check_CSR (mwc 998) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3E7 (acc: CSRAccessType) : check_CSR (mwc 999) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3E8 (acc: CSRAccessType) : check_CSR (mwc 1000) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3E9 (acc: CSRAccessType) : check_CSR (mwc 1001) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3EA (acc: CSRAccessType) : check_CSR (mwc 1002) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3EB (acc: CSRAccessType) : check_CSR (mwc 1003) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3EC (acc: CSRAccessType) : check_CSR (mwc 1004) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3ED (acc: CSRAccessType) : check_CSR (mwc 1005) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3EE (acc: CSRAccessType) : check_CSR (mwc 1006) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_3EF (acc: CSRAccessType) : check_CSR (mwc 1007) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_5A8 (acc: CSRAccessType) : check_CSR (mwc 1448) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_600 (acc: CSRAccessType) : check_CSR (mwc 1536) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_602 (acc: CSRAccessType) : check_CSR (mwc 1538) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_603 (acc: CSRAccessType) : check_CSR (mwc 1539) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_604 (acc: CSRAccessType) : check_CSR (mwc 1540) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_605 (acc: CSRAccessType) : check_CSR (mwc 1541) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_606 (acc: CSRAccessType) : check_CSR (mwc 1542) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_607 (acc: CSRAccessType) : check_CSR (mwc 1543) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_60A (acc: CSRAccessType) : check_CSR (mwc 1546) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_60C (acc: CSRAccessType) : check_CSR (mwc 1548) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_60D (acc: CSRAccessType) : check_CSR (mwc 1549) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_60E (acc: CSRAccessType) : check_CSR (mwc 1550) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_60F (acc: CSRAccessType) : check_CSR (mwc 1551) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_612 (acc: CSRAccessType) : check_CSR (mwc 1554) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_615 (acc: CSRAccessType) : check_CSR (mwc 1557) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_61A (acc: CSRAccessType) : check_CSR (mwc 1562) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_61C (acc: CSRAccessType) : check_CSR (mwc 1564) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_61D (acc: CSRAccessType) : check_CSR (mwc 1565) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_61E (acc: CSRAccessType) : check_CSR (mwc 1566) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_61F (acc: CSRAccessType) : check_CSR (mwc 1567) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_643 (acc: CSRAccessType) : check_CSR (mwc 1603) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_644 (acc: CSRAccessType) : check_CSR (mwc 1604) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_645 (acc: CSRAccessType) : check_CSR (mwc 1605) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_64A (acc: CSRAccessType) : check_CSR (mwc 1610) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_680 (acc: CSRAccessType) : check_CSR (mwc 1664) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_6A8 (acc: CSRAccessType) : check_CSR (mwc 1704) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_720 (acc: CSRAccessType) : check_CSR (mwc 1824) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_721 (acc: CSRAccessType) : check_CSR (mwc 1825) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_722 (acc: CSRAccessType) : check_CSR (mwc 1826) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_723 (acc: CSRAccessType) : check_CSR (mwc 1827) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_724 (acc: CSRAccessType) : check_CSR (mwc 1828) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_725 (acc: CSRAccessType) : check_CSR (mwc 1829) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_726 (acc: CSRAccessType) : check_CSR (mwc 1830) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_727 (acc: CSRAccessType) : check_CSR (mwc 1831) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_728 (acc: CSRAccessType) : check_CSR (mwc 1832) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_729 (acc: CSRAccessType) : check_CSR (mwc 1833) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_72A (acc: CSRAccessType) : check_CSR (mwc 1834) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_72B (acc: CSRAccessType) : check_CSR (mwc 1835) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_72C (acc: CSRAccessType) : check_CSR (mwc 1836) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_72D (acc: CSRAccessType) : check_CSR (mwc 1837) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_72E (acc: CSRAccessType) : check_CSR (mwc 1838) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_72F (acc: CSRAccessType) : check_CSR (mwc 1839) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_730 (acc: CSRAccessType) : check_CSR (mwc 1840) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_731 (acc: CSRAccessType) : check_CSR (mwc 1841) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_732 (acc: CSRAccessType) : check_CSR (mwc 1842) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_733 (acc: CSRAccessType) : check_CSR (mwc 1843) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_734 (acc: CSRAccessType) : check_CSR (mwc 1844) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_735 (acc: CSRAccessType) : check_CSR (mwc 1845) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_736 (acc: CSRAccessType) : check_CSR (mwc 1846) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_737 (acc: CSRAccessType) : check_CSR (mwc 1847) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_738 (acc: CSRAccessType) : check_CSR (mwc 1848) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_739 (acc: CSRAccessType) : check_CSR (mwc 1849) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_73A (acc: CSRAccessType) : check_CSR (mwc 1850) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_73B (acc: CSRAccessType) : check_CSR (mwc 1851) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_73C (acc: CSRAccessType) : check_CSR (mwc 1852) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_73D (acc: CSRAccessType) : check_CSR (mwc 1853) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_73E (acc: CSRAccessType) : check_CSR (mwc 1854) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_73F (acc: CSRAccessType) : check_CSR (mwc 1855) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_747 (acc: CSRAccessType) : check_CSR (mwc 1863) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_757 (acc: CSRAccessType) : check_CSR (mwc 1879) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_7A0 (acc: CSRAccessType) : check_CSR (mwc 1952) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_7A1 (acc: CSRAccessType) : check_CSR (mwc 1953) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_7A2 (acc: CSRAccessType) : check_CSR (mwc 1954) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_7A3 (acc: CSRAccessType) : check_CSR (mwc 1955) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_7A4 (acc: CSRAccessType) : check_CSR (mwc 1956) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_7A5 (acc: CSRAccessType) : check_CSR (mwc 1957) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_7A8 (acc: CSRAccessType) : check_CSR (mwc 1960) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_B01 (acc: CSRAccessType) : check_CSR (mwc 2817) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_B81 (acc: CSRAccessType) : check_CSR (mwc 2945) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C00 (acc: CSRAccessType) : check_CSR (mwc 3072) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C01 (acc: CSRAccessType) : check_CSR (mwc 3073) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C02 (acc: CSRAccessType) : check_CSR (mwc 3074) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C03 (acc: CSRAccessType) : check_CSR (mwc 3075) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C04 (acc: CSRAccessType) : check_CSR (mwc 3076) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C05 (acc: CSRAccessType) : check_CSR (mwc 3077) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C06 (acc: CSRAccessType) : check_CSR (mwc 3078) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C07 (acc: CSRAccessType) : check_CSR (mwc 3079) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C08 (acc: CSRAccessType) : check_CSR (mwc 3080) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C09 (acc: CSRAccessType) : check_CSR (mwc 3081) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C0A (acc: CSRAccessType) : check_CSR (mwc 3082) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C0B (acc: CSRAccessType) : check_CSR (mwc 3083) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C0C (acc: CSRAccessType) : check_CSR (mwc 3084) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C0D (acc: CSRAccessType) : check_CSR (mwc 3085) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C0E (acc: CSRAccessType) : check_CSR (mwc 3086) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C0F (acc: CSRAccessType) : check_CSR (mwc 3087) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C10 (acc: CSRAccessType) : check_CSR (mwc 3088) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C11 (acc: CSRAccessType) : check_CSR (mwc 3089) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C12 (acc: CSRAccessType) : check_CSR (mwc 3090) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C13 (acc: CSRAccessType) : check_CSR (mwc 3091) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C14 (acc: CSRAccessType) : check_CSR (mwc 3092) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C15 (acc: CSRAccessType) : check_CSR (mwc 3093) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C16 (acc: CSRAccessType) : check_CSR (mwc 3094) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C17 (acc: CSRAccessType) : check_CSR (mwc 3095) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C18 (acc: CSRAccessType) : check_CSR (mwc 3096) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C19 (acc: CSRAccessType) : check_CSR (mwc 3097) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C1A (acc: CSRAccessType) : check_CSR (mwc 3098) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C1B (acc: CSRAccessType) : check_CSR (mwc 3099) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C1C (acc: CSRAccessType) : check_CSR (mwc 3100) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C1D (acc: CSRAccessType) : check_CSR (mwc 3101) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C1E (acc: CSRAccessType) : check_CSR (mwc 3102) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C1F (acc: CSRAccessType) : check_CSR (mwc 3103) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C20 (acc: CSRAccessType) : check_CSR (mwc 3104) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C21 (acc: CSRAccessType) : check_CSR (mwc 3105) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C22 (acc: CSRAccessType) : check_CSR (mwc 3106) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C80 (acc: CSRAccessType) : check_CSR (mwc 3200) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C81 (acc: CSRAccessType) : check_CSR (mwc 3201) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C82 (acc: CSRAccessType) : check_CSR (mwc 3202) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C83 (acc: CSRAccessType) : check_CSR (mwc 3203) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C84 (acc: CSRAccessType) : check_CSR (mwc 3204) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C85 (acc: CSRAccessType) : check_CSR (mwc 3205) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C86 (acc: CSRAccessType) : check_CSR (mwc 3206) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C87 (acc: CSRAccessType) : check_CSR (mwc 3207) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C88 (acc: CSRAccessType) : check_CSR (mwc 3208) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C89 (acc: CSRAccessType) : check_CSR (mwc 3209) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C8A (acc: CSRAccessType) : check_CSR (mwc 3210) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C8B (acc: CSRAccessType) : check_CSR (mwc 3211) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C8C (acc: CSRAccessType) : check_CSR (mwc 3212) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C8D (acc: CSRAccessType) : check_CSR (mwc 3213) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C8E (acc: CSRAccessType) : check_CSR (mwc 3214) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C8F (acc: CSRAccessType) : check_CSR (mwc 3215) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C90 (acc: CSRAccessType) : check_CSR (mwc 3216) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C91 (acc: CSRAccessType) : check_CSR (mwc 3217) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C92 (acc: CSRAccessType) : check_CSR (mwc 3218) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C93 (acc: CSRAccessType) : check_CSR (mwc 3219) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C94 (acc: CSRAccessType) : check_CSR (mwc 3220) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C95 (acc: CSRAccessType) : check_CSR (mwc 3221) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C96 (acc: CSRAccessType) : check_CSR (mwc 3222) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C97 (acc: CSRAccessType) : check_CSR (mwc 3223) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C98 (acc: CSRAccessType) : check_CSR (mwc 3224) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C99 (acc: CSRAccessType) : check_CSR (mwc 3225) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C9A (acc: CSRAccessType) : check_CSR (mwc 3226) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C9B (acc: CSRAccessType) : check_CSR (mwc 3227) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C9C (acc: CSRAccessType) : check_CSR (mwc 3228) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C9D (acc: CSRAccessType) : check_CSR (mwc 3229) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C9E (acc: CSRAccessType) : check_CSR (mwc 3230) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_C9F (acc: CSRAccessType) : check_CSR (mwc 3231) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_DA0 (acc: CSRAccessType) : check_CSR (mwc 3488) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma undef_E12 (acc: CSRAccessType) : check_CSR (mwc 3602) Machine acc = returnM false.
Proof. unfold mwc. destruct acc; vm_compute; reflexivity. Qed.

Lemma special_case (z: Z) (acc: CSRAccessType) : In z SPECIAL -> check_CSR (mwc z) Machine acc = returnM false.
Proof.
  unfold SPECIAL. intros Hz. cbn in Hz.
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_001 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_002 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_003 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_008 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_009 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_00A acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_00F acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_011 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_015 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_100 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_104 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_105 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_106 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_10A acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_10C acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_10D acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_10E acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_10F acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_140 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_141 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_142 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_143 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_144 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_14D acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_15D acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_180 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_181 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_200 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_204 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_205 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_240 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_241 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_242 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_243 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_244 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_24D acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_25D acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_280 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_302 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_303 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_30C acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_30D acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_30E acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_30F acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_312 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_31C acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_31D acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_31E acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_31F acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_320 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_321 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_322 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_34A acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_34B acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3A4 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3A5 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3A6 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3A7 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3A8 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3A9 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3AA acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3AB acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3AC acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3AD acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3AE acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3AF acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3C0 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3C1 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3C2 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3C3 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3C4 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3C5 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3C6 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3C7 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3C8 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3C9 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3CA acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3CB acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3CC acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3CD acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3CE acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3CF acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3D0 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3D1 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3D2 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3D3 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3D4 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3D5 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3D6 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3D7 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3D8 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3D9 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3DA acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3DB acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3DC acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3DD acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3DE acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3DF acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3E0 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3E1 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3E2 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3E3 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3E4 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3E5 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3E6 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3E7 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3E8 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3E9 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3EA acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3EB acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3EC acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3ED acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3EE acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_3EF acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_5A8 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_600 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_602 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_603 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_604 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_605 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_606 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_607 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_60A acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_60C acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_60D acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_60E acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_60F acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_612 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_615 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_61A acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_61C acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_61D acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_61E acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_61F acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_643 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_644 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_645 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_64A acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_680 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_6A8 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_720 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_721 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_722 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_723 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_724 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_725 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_726 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_727 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_728 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_729 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_72A acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_72B acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_72C acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_72D acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_72E acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_72F acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_730 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_731 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_732 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_733 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_734 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_735 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_736 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_737 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_738 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_739 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_73A acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_73B acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_73C acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_73D acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_73E acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_73F acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_747 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_757 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_7A0 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_7A1 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_7A2 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_7A3 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_7A4 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_7A5 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_7A8 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_B01 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_B81 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C00 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C01 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C02 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C03 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C04 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C05 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C06 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C07 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C08 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C09 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C0A acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C0B acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C0C acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C0D acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C0E acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C0F acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C10 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C11 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C12 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C13 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C14 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C15 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C16 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C17 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C18 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C19 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C1A acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C1B acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C1C acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C1D acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C1E acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C1F acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C20 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C21 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C22 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C80 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C81 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C82 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C83 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C84 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C85 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C86 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C87 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C88 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C89 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C8A acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C8B acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C8C acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C8D acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C8E acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C8F acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C90 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C91 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C92 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C93 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C94 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C95 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C96 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C97 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C98 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C99 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C9A acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C9B acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C9C acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C9D acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C9E acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_C9F acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_DA0 acc) | ].
  destruct Hz as [Hz1 | Hz]; [ subst z; exact (undef_E12 acc) | ].
  contradiction.
Qed.

Definition in_set12 (S: list Z) (c: mword 12) : Prop := In (uint c) S.

Lemma set12_false_w S (c K: mword 12) : in_set12 S c -> existsb (Z.eqb (uint K)) S = false -> eq_vec c K = false.
Proof.
  intros Hs Hb. destruct (eq_vec c K) eqn:E; [|reflexivity].
  exfalso. apply eq_vec_true_iff in E. subst K. unfold in_set12 in Hs.
  assert (existsb (Z.eqb (uint c)) S = true) by (apply existsb_exists; exists (uint c); split; [exact Hs | apply Z.eqb_refl]).
  congruence.
Qed.

Lemma set12_false_slg S (c: mword 12) (hi lo: Z) (K: mword (hi - lo + 1)) : 0 <= lo -> lo <= hi -> hi < 12 -> in_set12 S c ->
  forallb (fun z => negb (Z.eqb ((z / 2 ^ lo) mod 2 ^ (hi - lo + 1)) (uint K))) S = true ->
  eq_vec (subrange_vec_dec c hi lo) K = false.
Proof.
  intros Hlo Hlh Hh Hs Hb. destruct (eq_vec (subrange_vec_dec c hi lo) K) eqn:E; [|reflexivity].
  exfalso. apply eq_vec_true_iff in E. unfold in_set12 in Hs.
  pose proof (proj1 (forallb_forall _ _) Hb _ Hs) as H. apply Bool.negb_true_iff in H.
  assert (Hu: uint (subrange_vec_dec c hi lo : mword (hi - lo + 1)) = uint K) by (rewrite E; reflexivity).
  rewrite (uint_subrange c hi lo ltac:(lia) ltac:(lia)) in Hu.
  rewrite Z.shiftr_div_pow2 in Hu by lia. rewrite Hu in H. rewrite Z.eqb_refl in H. discriminate.
Qed.

Transparent SS.

Definition slgok (hi lo: Z) (L: list Z) : bool :=
  forallb (fun k => forallb (fun z => negb (Z.eqb ((z / 2 ^ lo) mod 2 ^ (hi - lo + 1)) k)) SS) L.

Lemma sl5ok : slgok 11 5 SLK = true. Proof. vm_compute. reflexivity. Qed.
Lemma sl4ok : slgok 11 4 SLK4 = true. Proof. vm_compute. reflexivity. Qed.

Opaque SS.

Lemma slg5 (z: Z) : existsb (Z.eqb z) SLK = true -> forallb (fun y => negb (Z.eqb ((y / 2 ^ 5) mod 2 ^ (11 - 5 + 1)) z)) SS = true.
Proof.
  intros Hb. assert (H: In z SLK) by (apply existsb_exists in Hb; destruct Hb as (x & Hx & Hq); apply Z.eqb_eq in Hq; subst x; exact Hx).
  exact (proj1 (forallb_forall _ _) sl5ok _ H).
Qed.

Lemma slg4 (z: Z) : existsb (Z.eqb z) SLK4 = true -> forallb (fun y => negb (Z.eqb ((y / 2 ^ 4) mod 2 ^ (11 - 4 + 1)) z)) SS = true.
Proof.
  intros Hb. assert (H: In z SLK4) by (apply existsb_exists in Hb; destruct Hb as (x & Hx & Hq); apply Z.eqb_eq in Hq; subst x; exact Hx).
  exact (proj1 (forallb_forall _ _) sl4ok _ H).
Qed.

Ltac killC Hs :=
  repeat multimatch goal with
  | |- context [eq_vec (subrange_vec_dec ?c 11 5) ?K] => rewrite (set12_false_slg SS c 11 5 K ltac:(lia) ltac:(lia) ltac:(lia) Hs (slg5 (uint K) ltac:(vm_compute; reflexivity)))
  | |- context [eq_vec (subrange_vec_dec ?c 11 4) ?K] => rewrite (set12_false_slg SS c 11 4 K ltac:(lia) ltac:(lia) ltac:(lia) Hs (slg4 (uint K) ltac:(vm_compute; reflexivity)))
  | |- context [eq_vec ?c ?K] => rewrite (set12_false_w SS c K Hs (kfalse (uint K) ltac:(vm_compute; reflexivity)))
  end.

Lemma access_false_ss (c: mword 12) (acc: CSRAccessType) : in_set12 SS c -> is_CSR_accessible c Machine acc = returnM false.
Proof.
  intros Hs. unfold is_CSR_accessible. killC Hs. cbv beta iota delta [andb orb negb]. reflexivity.
Qed.

Lemma check_undef_ss (c: mword 12) (acc: CSRAccessType) : in_set12 SS c -> check_CSR c Machine acc = returnM false.
Proof.
  intros Hs. unfold check_CSR. rewrite (access_false_ss c acc Hs). unfold check_CSR_priv.
  rewrite priv_bits_M, ret_bind, csrPriv_ge. cbv beta iota.
  unfold and_boolM. cbv beta iota. destruct (check_CSR_access c acc); reflexivity.
Qed.

Lemma mwc_uint (c: mword 12) : mwc (uint c) = c.
Proof.
  apply mw_ext_gen. unfold mwc. rewrite uint_of_int by lia. change (2 ^ 12) with 4096.
  pose proof (uint_range c ltac:(lia)) as R. change (2 ^ 12) with 4096 in R. apply Z.mod_small. lia.
Qed.

Transparent SS.

Theorem csr_undef_check (c: mword 12) (acc: CSRAccessType) : ExecuteCSR.csr_exists (uint c) = false -> check_CSR c Machine acc = returnM false.
Proof.
  intros He. rewrite <- (mwc_uint c).
  pose proof (uint_range c ltac:(lia)) as R. change (2 ^ 12) with 4096 in R.
  destruct (existsb (Z.eqb (uint c)) SPECIAL) eqn:Esp.
  - apply existsb_exists in Esp. destruct Esp as (x & Hx & Hq). apply Z.eqb_eq in Hq. subst x.
    exact (special_case (uint c) acc Hx).
  - assert (Hin: in_set12 SS (mwc (uint c))).
    { unfold in_set12. rewrite mwc_uint. unfold SS. apply filter_In. split.
      - apply in_map_iff. exists (Z.to_nat (uint c)). split; [rewrite Z2Nat.id by lia; reflexivity | apply in_seq; lia].
      - rewrite He, Esp. reflexivity. }
    exact (check_undef_ss _ acc Hin).
Qed.
