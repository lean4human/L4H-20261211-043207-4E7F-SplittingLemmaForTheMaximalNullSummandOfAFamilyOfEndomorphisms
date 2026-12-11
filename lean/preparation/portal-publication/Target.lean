import Mathlib

/-- Source (§1): a subspace is invariant if it is invariant under every operator `A s`. -/
def nts_IsInv {k W ι : Type*} [Field k] [AddCommGroup W] [Module k W]
    (A : ι → W →ₗ[k] W) (P : Submodule k W) : Prop :=
  ∀ s, ∀ w ∈ P, A s w ∈ P

/-- Every operator acts as zero on `P`. -/
def nts_ZeroOn {k W ι : Type*} [Field k] [AddCommGroup W] [Module k W]
    (A : ι → W →ₗ[k] W) (P : Submodule k W) : Prop :=
  ∀ s, ∀ w ∈ P, A s w = 0

/-- `L` is a zero-action invariant direct summand of the invariant subspace `P`
(i.e. `P = L ⊕ U` with `L`, `U` invariant and every operator zero on `L`). -/
def nts_IsNullSummandIn {k W ι : Type*} [Field k] [AddCommGroup W] [Module k W]
    (A : ι → W →ₗ[k] W) (P L : Submodule k W) : Prop :=
  L ≤ P ∧ nts_IsInv A L ∧ nts_ZeroOn A L ∧
    ∃ U : Submodule k W, U ≤ P ∧ nts_IsInv A U ∧ L ⊓ U = ⊥ ∧ L ⊔ U = P

/-- Source (§1): `μ(P)` = the largest dimension of a zero-action invariant direct summand
of `P`. -/
noncomputable def nts_mu {k W ι : Type*} [Field k] [AddCommGroup W] [Module k W]
    (A : ι → W →ₗ[k] W) (P : Submodule k W) : ℕ :=
  sSup {m : ℕ | ∃ L : Submodule k W, nts_IsNullSummandIn A P L ∧ Module.finrank k L = m}

/-- Indecomposable invariant subspace: nonzero, with no splitting into two nonzero
invariant direct summands. -/
def nts_IsIndec {k W ι : Type*} [Field k] [AddCommGroup W] [Module k W]
    (A : ι → W →ₗ[k] W) (P : Submodule k W) : Prop :=
  nts_IsInv A P ∧ P ≠ ⊥ ∧
    ∀ B C : Submodule k W, nts_IsInv A B → nts_IsInv A C → B ⊓ C = ⊥ → B ⊔ C = P →
      B = ⊥ ∨ C = ⊥

-- Lemma 2 (lem:split).
open Classical in
def wishpool_target_prop : Prop :=
  ∀ (k : Type) [Field k] (W : Type) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (F : Type) [Fintype F] (A : F → W →ₗ[k] W),
    let K : Submodule k W := ⨅ s, LinearMap.ker (A s)
    let I : Submodule k W := ⨆ s, LinearMap.range (A s)
    let R : ℕ := ∑ s, Module.finrank k (LinearMap.range (A s))
    (∃ L U : Submodule k W, nts_IsInv A L ∧ nts_IsInv A U ∧ IsCompl L U ∧ L ≤ K ∧ I ≤ U ∧
        nts_mu A ⊤ = Module.finrank k L) ∧
    (nts_mu A ⊤ : ℤ) = (Module.finrank k K : ℤ) - Module.finrank k (K ⊓ I : Submodule k W) ∧
    (Module.finrank k W : ℤ) - 2 * R ≤ nts_mu A ⊤ ∧
    (∀ (m : ℕ) (P : Fin m → Submodule k W), (∀ j, nts_IsInv A (P j)) →
        DirectSum.IsInternal P → nts_mu A ⊤ = ∑ j, nts_mu A (P j)) ∧
    (∀ (m : ℕ) (P : Fin m → Submodule k W), (∀ j, nts_IsIndec A (P j)) →
        DirectSum.IsInternal P →
        nts_mu A ⊤ = (Finset.univ.filter
          (fun j => nts_ZeroOn A (P j) ∧ Module.finrank k (P j) = 1)).card)
