import Target

private theorem selected_splits {k W F : Type} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (A : F → W →ₗ[k] W) (P : Submodule k W) (hP : nts_IsInv A P) :
    let K : Submodule k W := P ⊓ ⨅ s, LinearMap.ker (A s)
    let I : Submodule k W := ⨆ s, P.map (A s)
    ∃ L U : Submodule k W, nts_IsNullSummandIn A P L ∧
      L ⊓ U = ⊥ ∧ L ⊔ U = P ∧ nts_IsInv A U ∧ I ≤ U ∧
      nts_mu A P = Module.finrank k L ∧
      Module.finrank k L + Module.finrank k (K ⊓ I : Submodule k W) = Module.finrank k K := by
  classical
  dsimp only
  let K : Submodule k W := P ⊓ ⨅ s, LinearMap.ker (A s)
  let I : Submodule k W := ⨆ s, P.map (A s)
  have hIP : I ≤ P := iSup_le fun s => Submodule.map_le_iff_le_comap.mpr (hP s)
  obtain ⟨L, hd, hsum⟩ :=
    IsModularLattice.exists_disjoint_and_sup_eq (show K ⊓ I ≤ K from inf_le_left)
  have hLK : L ≤ K := hsum ▸ le_sup_right
  have hLP : L ≤ P := hLK.trans inf_le_left
  have hLI : Disjoint L I := by
    rw [disjoint_iff]
    apply le_antisymm _ bot_le
    calc
      L ⊓ I ≤ (K ⊓ I) ⊓ L := le_inf (inf_le_inf hLK le_rfl) inf_le_left
      _ = ⊥ := hd.eq_bot
  obtain ⟨U', hIU', hcomp⟩ := hLI.symm.exists_isCompl
  let U := U' ⊓ P
  have hIU : I ≤ U := le_inf hIU' hIP
  have hU : nts_IsInv A U := fun s x hx =>
    hIU (le_iSup (fun s => P.map (A s)) s ⟨x, hx.2, rfl⟩)
  have hz : nts_ZeroOn A L := fun s x hx =>
    ((Submodule.mem_iInf _).mp (hLK hx).2 s)
  have hL : nts_IsInv A L := fun s x hx => by rw [hz s x hx]; exact L.zero_mem
  have hInf : L ⊓ U = ⊥ := (hcomp.disjoint.symm.mono_right inf_le_left).eq_bot
  have hSup : L ⊔ U = P := by
    rw [← sup_inf_assoc_of_le U' hLP, hcomp.symm.sup_eq_top, top_inf_eq]
  have hLnull : nts_IsNullSummandIn A P L :=
    ⟨hLP, hL, hz, U, inf_le_right, hU, hInf, hSup⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq (K ⊓ I) L
  rw [hsum, hd.eq_bot, finrank_bot, add_zero] at hdim
  have hBound (M : Submodule k W) (hM : nts_IsNullSummandIn A P M) :
      Module.finrank k M ≤ Module.finrank k L := by
    obtain ⟨hMP, _, hzero, N, _, hN, hmn, hmn_top⟩ := hM
    have hMK : M ≤ K := fun x hx =>
      ⟨hMP hx, (Submodule.mem_iInf _).mpr (fun s => hzero s x hx)⟩
    have hIN : I ≤ N := by
      apply iSup_le
      intro s y hy
      obtain ⟨x, hx, rfl⟩ := hy
      change x ∈ P at hx
      rw [← hmn_top] at hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
      simpa [hzero s a ha] using hN s b hb
    have hdis : Disjoint M (K ⊓ I) := by
      rw [disjoint_iff]
      apply le_antisymm _ bot_le
      exact (inf_le_inf le_rfl (inf_le_right.trans hIN)).trans (le_of_eq hmn)
    have hdim' := Submodule.finrank_sup_add_finrank_inf_eq M (K ⊓ I)
    have hle := Submodule.finrank_mono (sup_le hMK inf_le_left : M ⊔ (K ⊓ I) ≤ K)
    rw [hdis.eq_bot, finrank_bot, add_zero] at hdim'
    omega
  have hm : nts_mu A P = Module.finrank k L := by
    unfold nts_mu
    apply le_antisymm
    · apply csSup_le
      · exact ⟨_, L, hLnull, rfl⟩
      · rintro _ ⟨M, hM, rfl⟩
        exact hBound M hM
    · apply le_csSup
      · exact ⟨Module.finrank k L, by rintro _ ⟨M, hM, rfl⟩; exact hBound M hM⟩
      · exact ⟨L, hLnull, rfl⟩
  exact ⟨L, U, hLnull, hInf, hSup, hU, hIU, hm, by
    change Module.finrank k L + Module.finrank k (K ⊓ I : Submodule k W) = Module.finrank k K
    omega⟩

private theorem split_rank_sum {k W F : Type} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [Fintype F] (A : F → W →ₗ[k] W) :
    let K : Submodule k W := ⨅ s, (A s).ker
    let I : Submodule k W := ⨆ s, (A s).range
    let R := ∑ s, Module.finrank k (A s).range
    Module.finrank k W ≤ Module.finrank k K + R ∧ Module.finrank k I ≤ R := by
  classical
  dsimp only
  constructor
  · let f : W →ₗ[k] (∀ s, (A s).range) := LinearMap.pi fun s => (A s).rangeRestrict
    have hker : f.ker = ⨅ s, (A s).ker := by
      dsimp [f]
      rw [LinearMap.ker_pi]
      simp only [LinearMap.ker_rangeRestrict]
    have hdim := f.finrank_range_add_finrank_ker
    have hle := f.range.finrank_le
    rw [hker] at hdim
    rw [Module.finrank_pi_fintype] at hle
    omega
  · rw [Submodule.iSup_eq_range_dfinsupp_lsum]
    exact (DFinsupp.lsum k (fun s => (A s).range.subtype)).finrank_range_le.trans_eq
      (Module.finrank_directSum k (fun s => (A s).range))

private theorem component_dimensions {k W J : Type} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [Fintype J] (P Q : J → Submodule k W)
    (hp : iSupIndep P) (hle : ∀ j, Q j ≤ P j) :
    Module.finrank k (⨆ j, Q j : Submodule k W) = ∑ j, Module.finrank k (Q j) := by
  classical
  have hf : Function.Injective (DirectSum.coeLinearMap Q) := (hp.mono hle).dfinsupp_lsum_injective
  rw [← DirectSum.range_coeLinearMap, LinearMap.finrank_range_of_inj hf,
    Module.finrank_directSum]

private theorem block_dimensions {k W F J : Type} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] [Fintype J] [DecidableEq J]
    (A : F → W →ₗ[k] W) (P : J → Submodule k W)
    (inv : ∀ j, nts_IsInv A (P j)) (hP : DirectSum.IsInternal P) :
    let K : Submodule k W := ⨅ s, (A s).ker
    let I : Submodule k W := ⨆ s, (A s).range
    let Kp : J → Submodule k W := fun j => P j ⊓ K
    let Ip : J → Submodule k W := fun j => ⨆ s, (P j).map (A s)
    Module.finrank k K = ∑ j, Module.finrank k (Kp j) ∧
      Module.finrank k (K ⊓ I : Submodule k W) =
        ∑ j, Module.finrank k (Kp j ⊓ Ip j : Submodule k W) := by
  classical
  dsimp only
  let K : Submodule k W := ⨅ s, (A s).ker
  let I : Submodule k W := ⨆ s, (A s).range
  let Kp : J → Submodule k W := fun j => P j ⊓ K
  let Ip : J → Submodule k W := fun j => ⨆ s, (P j).map (A s)
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap P) hP
  let coord (j : J) : W →ₗ[k] W :=
    (P j).subtype.comp ((DFinsupp.lapply j).comp e.symm.toLinearMap)
  have coordOn (i j : J) (x : W) (hx : x ∈ P i) :
      coord j x = if i = j then x else 0 := by
    by_cases h : i = j
    · subst i
      simp only [coord, LinearMap.comp_apply, DFinsupp.lapply_apply,
        LinearEquiv.coe_coe, Submodule.subtype_apply, ite_true]
      exact congrArg Subtype.val (hP.ofBijective_coeLinearMap_of_mem hx)
    · simp only [coord, LinearMap.comp_apply, DFinsupp.lapply_apply,
        LinearEquiv.coe_coe, Submodule.subtype_apply, ite_eq_right h]
      exact congrArg Subtype.val (hP.ofBijective_coeLinearMap_of_mem_ne h hx)
  have sumCoords (x : W) : ∑ j, coord j x = x := by
    have he := congrArg e (DirectSum.sum_univ_of (e.symm x))
    rw [map_sum, LinearEquiv.apply_symm_apply] at he
    have he' : (∑ j, DirectSum.coeLinearMap P (DirectSum.of (fun i => P i) j (e.symm x j))) = x := he
    have hc (j : J) : coord j x = ((e.symm x j : P j) : W) := rfl
    simpa only [hc, DirectSum.coeLinearMap_of] using he'
  have mapCoord (s : F) (j : J) (x : W) : coord j (A s x) = A s (coord j x) := by
    have hc (i : J) : coord i x ∈ P i := (e.symm x i).property
    nth_rw 1 [← sumCoords x]
    rw [map_sum, map_sum]
    simp_rw [fun i => coordOn i j _ (inv i s _ (hc i))]
    simp
  have supCriterion (Q : J → Submodule k W) (hQ : ∀ j, Q j ≤ P j) (x : W) :
      x ∈ ⨆ j, Q j ↔ ∀ j, coord j x ∈ Q j := by
    constructor
    · intro hx j
      have hle : (⨆ i, Q i) ≤ (Q j).comap (coord j) := by
        refine iSup_le fun i y hy => ?_
        change coord j y ∈ Q j
        rw [coordOn i j y (hQ i hy)]
        split
        · next he => subst i; exact hy
        · exact (Q j).zero_mem
      exact hle hx
    · intro hx
      rw [← sumCoords x]
      exact Submodule.sum_mem _ fun j _ => le_iSup Q j (hx j)
  have hK : (⨆ j, Kp j) = K := by
    ext x
    rw [supCriterion Kp (fun _ => inf_le_left)]
    constructor
    · intro h
      rw [← sumCoords x]
      exact Submodule.sum_mem _ fun j _ => (h j).2
    · intro h j
      refine ⟨(e.symm x j).property, (Submodule.mem_iInf _).mpr fun s => ?_⟩
      change A s (coord j x) = 0
      rw [← mapCoord, (Submodule.mem_iInf _).mp h s, map_zero]
  have hI : (⨆ j, Ip j) = I := by
    change (⨆ j, ⨆ s, (P j).map (A s)) = ⨆ s, (A s).range
    rw [iSup_comm]
    apply iSup_congr
    intro s
    rw [← Submodule.map_iSup, hP.submodule_iSup_eq_top, Submodule.map_top]
  have hIp (j : J) : Ip j ≤ P j :=
    iSup_le fun s => Submodule.map_le_iff_le_comap.mpr (inv j s)
  have hKI : (⨆ j, Kp j ⊓ Ip j) = K ⊓ I := by
    rw [← hK, ← hI]
    ext x
    rw [supCriterion (fun j => Kp j ⊓ Ip j) (fun _ => inf_le_left.trans inf_le_left)]
    change (∀ j, coord j x ∈ Kp j ∧ coord j x ∈ Ip j) ↔
      x ∈ (⨆ j, Kp j) ∧ x ∈ (⨆ j, Ip j)
    rw [supCriterion Kp (fun _ => inf_le_left), supCriterion Ip hIp]
    exact forall_and
  change Module.finrank k K = ∑ j, Module.finrank k (Kp j) ∧
    Module.finrank k (K ⊓ I : Submodule k W) =
      ∑ j, Module.finrank k (Kp j ⊓ Ip j : Submodule k W)
  constructor
  · rw [← hK]
    exact component_dimensions P Kp hP.submodule_iSupIndep (fun _ => inf_le_left)
  · rw [← hKI]
    exact component_dimensions P (fun j => Kp j ⊓ Ip j) hP.submodule_iSupIndep
      (fun _ => inf_le_left.trans inf_le_left)

open Classical in
private theorem indec_null_dimension {k W F : Type} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (A : F → W →ₗ[k] W) (P : Submodule k W) (hP : nts_IsIndec A P) :
    nts_mu A P = if nts_ZeroOn A P ∧ Module.finrank k P = 1 then 1 else 0 := by
  classical
  obtain ⟨L, U, hL, hInf, hSup, hU, _, hmu, _⟩ := selected_splits A P hP.1
  rcases hP.2.2 L U hL.2.1 hU hInf hSup with hbot | hbot
  · have hm0 : nts_mu A P = 0 := by rw [hmu, hbot, finrank_bot]
    rw [hm0, eq_comm]
    apply ite_eq_right
    intro h
    have hn : nts_IsNullSummandIn A P P :=
      ⟨le_rfl, hP.1, h.1, ⊥, bot_le, by simp [nts_IsInv], inf_bot_eq _, sup_bot_eq _⟩
    have hd : Module.finrank k P ≤ nts_mu A P := by
      unfold nts_mu
      apply le_csSup
      · exact ⟨Module.finrank k P, by rintro _ ⟨Q, hQ, rfl⟩; exact Submodule.finrank_mono hQ.1⟩
      · exact ⟨P, hn, rfl⟩
    omega
  · have he : L = P := by simpa [hbot] using hSup
    have hz : nts_ZeroOn A P := he ▸ hL.2.2.1
    have hInv (Q : Submodule k W) (hq : Q ≤ P) : nts_IsInv A Q :=
      fun s x hx => by rw [hz s x (hq hx)]; exact Q.zero_mem
    have ha : IsAtom P := by
      refine ⟨hP.2.1, fun B hB => ?_⟩
      obtain ⟨C, hd, hsup⟩ := IsModularLattice.exists_disjoint_and_sup_eq hB.le
      have hC : C ≤ P := hsup ▸ le_sup_right
      rcases hP.2.2 B C (hInv B hB.le) (hInv C hC) hd.eq_bot hsup with h | h
      · exact h
      · have heq : B = P := by simpa [h] using hsup
        exact (hB.ne heq).elim
    have hdim : Module.finrank k P = 1 := Submodule.isAtom_iff_finrank_eq_one.mp ha
    have hp : nts_ZeroOn A P ∧ Module.finrank k P = 1 := ⟨hz, hdim⟩
    rw [ite_eq_left hp, hmu, he, hdim]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro k _ W _ _ _ F _ A
  dsimp only
  let K : Submodule k W := ⨅ s, (A s).ker
  let I : Submodule k W := ⨆ s, (A s).range
  let R := ∑ s, Module.finrank k (A s).range
  have htop : nts_IsInv A (⊤ : Submodule k W) := by simp [nts_IsInv]
  obtain ⟨L, U, hL, hInf, hSup, hU, hI, hmu, dim⟩ := selected_splits A ⊤ htop
  simp only [Submodule.map_top] at hI
  have normK : (⊤ : Submodule k W) ⊓ K = K := top_inf_eq K
  have normI : (⨆ s, (⊤ : Submodule k W).map (A s)) = I :=
    iSup_congr fun s => Submodule.map_top (A s)
  change Module.finrank k L + Module.finrank k
    ↥(((⊤ : Submodule k W) ⊓ K) ⊓ (⨆ s, (⊤ : Submodule k W).map (A s))) =
      Module.finrank k ↥((⊤ : Submodule k W) ⊓ K) at dim
  rw [normK, normI] at dim
  change I ≤ U at hI
  change Module.finrank k L + Module.finrank k (K ⊓ I : Submodule k W) =
    Module.finrank k K at dim
  have hLK : L ≤ K := fun x hx => (Submodule.mem_iInf _).mpr (fun s => hL.2.2.1 s x hx)
  have hCompl : IsCompl L U := ⟨disjoint_iff.mpr hInf, codisjoint_iff.mpr hSup⟩
  have hdim : nts_mu A ⊤ + Module.finrank k (K ⊓ I : Submodule k W) = Module.finrank k K := by
    rw [hmu]
    exact dim
  have hbounds := split_rank_sum A
  change Module.finrank k W ≤ Module.finrank k K + R ∧ Module.finrank k I ≤ R at hbounds
  have hboundI := (Submodule.finrank_mono (inf_le_right : K ⊓ I ≤ I)).trans hbounds.2
  have additive : ∀ (m : ℕ) (P : Fin m → Submodule k W), (∀ j, nts_IsInv A (P j)) →
      DirectSum.IsInternal P → nts_mu A ⊤ = ∑ j, nts_mu A (P j) := by
    intro m P inv internal
    have hblock := block_dimensions A P inv internal
    let Kp : Fin m → Submodule k W := fun j => P j ⊓ K
    let Ip : Fin m → Submodule k W := fun j => ⨆ s, (P j).map (A s)
    have hb (j : Fin m) :
        nts_mu A (P j) + Module.finrank k (Kp j ⊓ Ip j : Submodule k W) =
          Module.finrank k (Kp j) := by
      obtain ⟨Lj, _, _, _, _, _, _, hmj, dmj⟩ := selected_splits A (P j) (inv j)
      change Module.finrank k Lj + Module.finrank k (Kp j ⊓ Ip j : Submodule k W) =
        Module.finrank k (Kp j) at dmj
      exact hmj.symm ▸ dmj
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hb j)
    rw [Finset.sum_add_distrib] at hs
    change Module.finrank k K = ∑ j, Module.finrank k (Kp j) ∧
      Module.finrank k (K ⊓ I : Submodule k W) =
        ∑ j, Module.finrank k (Kp j ⊓ Ip j : Submodule k W) at hblock
    rw [← hblock.1, ← hblock.2] at hs
    omega
  refine ⟨⟨L, U, hL.2.1, hU, hCompl, hLK, hI, hmu⟩, ?_, ?_, additive, ?_⟩
  · change (nts_mu A ⊤ : ℤ) = (Module.finrank k K : ℤ) - Module.finrank k (K ⊓ I : Submodule k W)
    omega
  · change (Module.finrank k W : ℤ) - 2 * R ≤ nts_mu A ⊤
    omega
  · intro m P hind internal
    have hh := additive m P (fun j => (hind j).1) internal
    rw [hh]
    simp only [fun j => indec_null_dimension A (P j) (hind j)]
    rw [← Finset.sum_filter]
    simp
