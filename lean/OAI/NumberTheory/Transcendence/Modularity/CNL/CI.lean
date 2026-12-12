module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.CISpec
import OAI.NumberTheory.Transcendence.Modularity.CNL.CIDifferential
import OAI.NumberTheory.Transcendence.Modularity.CNL.CISlice
import OAI.NumberTheory.Transcendence.Modularity.CNL.DerivPS
import OAI.NumberTheory.Transcendence.Modularity.CNL.Regular

/-!
# Complete intersection domain criterion

Proof of the assembly target in `CISpec`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

open Function IsLocalRing Shared MvPowerSeries

private def absDeriv {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (D : Derivation k A A) :
    Derivation ℤ A A :=
  D.restrictScalars ℤ

private lemma codim_slice (O : Type) [CommRing O] [IsLocalRing O] [Finite (ResidueField O)]
    {A : CNL O} (hs : A.Strict) (h : ∀ x ∈ maximalIdeal O, algebraMap O A x = 0)
    {d : ℕ} (hd : DifferentialBound A d) : CodimBound A d := by
  let k := ResidueField O
  let : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  let : Algebra k A := (Ideal.Quotient.lift _ (algebraMap O A) h).toAlgebra
  have strict : (of k A).Strict := by
    intro x
    obtain ⟨a,ha⟩ := hs x
    exact ⟨residue O a, ha⟩
  obtain ⟨n,g,hg⟩ := strict.presentation
  have := mvPowerSeries_regular (Fin n) k
  refine hd.codimBound (X : Fin n → _) ?_ ?_ g.toRingHom hg
  · intro y
    obtain ⟨D,hD⟩ := exists_derivation_ps y
    exact ⟨absDeriv D, hD⟩
  · rw [mvPowerSeries_dim, ringKrullDim_eq_zero_of_isField (Field.toIsField k), zero_add]

private lemma drop {A B : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [Nontrivial B]
    (f : A →+* B) (hf : Surjective f) {n : ℕ} (hk : (RingHom.ker f).spanFinrank ≤ n) :
    ringKrullDim A ≤ ringKrullDim B + n ∧
      (CohenMacaulay A → ringKrullDim B + n ≤ ringKrullDim A → CohenMacaulay B) := by
  let e := RingHom.quotientKerEquivOfSurjective hf
  rw [← e.ringKrullDim]
  exact ⟨(CohenMacaulay.dim_le (RingHom.ker_ne_top f)).trans
    (add_le_add_right (Nat.cast_le.mpr hk) _), fun cm h =>
    (cm.quotient (RingHom.ker_ne_top f)
      ((add_le_add_right (Nat.cast_le.mpr hk) _).trans h)).equiv e⟩

theorem CICriterion.assemblyStep : CICriterion := by
  constructor
  intro O σ τ _ _ _ _ _ _ _ _ _ R d h f hf hk y hy hn hd
  have strict := ((strict_base O).ps σ).of_surjective f hf
  let I := Ideal.span (Set.range y)
  let J := fiberIdeal O R ⊔ I
  have hj : J ≠ ⊤ := ne_top_of_le_ne_top Ideal.IsPrime.ne_top'
    (sup_le (fiberIdeal_le O R) (Ideal.span_le.mpr (Set.range_subset_iff.mpr hy)))
  have := isLocalRing_quotient hj
  have slice : CodimBound (R ⧸ J) d :=
    codim_slice O (strict.quotient J hj)
      (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_left (Ideal.mem_map_of_mem _ hx))) hd
  let n := Nat.card τ + 1
  have hi : I.spanFinrank ≤ Nat.card τ := by
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range y)).trans ?_
    rw [← Set.image_univ, ← Set.ncard_univ]
    exact Set.ncard_image_le Set.finite_univ
  have hj' : J.spanFinrank ≤ n := (fiber_sup_bound O I).trans (Nat.add_le_add_right hi _)
  obtain ⟨dim₁,cm₁⟩ := drop f.toRingHom hf hk
  obtain ⟨dim₂,cm₂⟩ := drop (n := n) (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have dim : ringKrullDim (MvPowerSeries σ O) = d + (n : WithBot ℕ∞) + h := by
    rw [mvPowerSeries_dim, IsDiscreteValuationRing.ringKrullDim_eq_one, hn]
    dsimp only [n]
    push_cast
    rw [add_comm 1, add_assoc _ _ 1, add_right_comm]
  rw [dim, ENat.WithBot.add_le_add_natCast_right_iff] at dim₁
  have dim' := dim₂.trans (add_le_add_left slice.dim_le _)
  have := mvPowerSeries_regular σ O
  have c := cm₁ (CohenMacaulay.of_regular _) (dim ▸ add_le_add_left dim' _)
  have c' := cm₂ c ((add_le_add_left slice.dim_le _).trans dim₁)
  refine ⟨absDomain_slice O strict c I
    (slice.normal c' (ENat.WithBot.add_le_add_natCast_right_iff.mp (dim₁.trans dim₂))) ?_, ?_⟩
  · rw [add_assoc, ← Nat.cast_add_one]
    exact (add_le_add slice.dim_le (Nat.cast_le.mpr (Nat.add_le_add_right hi _))).trans dim₁
  · rw [add_assoc, ← Nat.cast_add_one]
    exact dim'.antisymm dim₁

end OAI.NumberTheory.Transcendence.Modularity.CNL
