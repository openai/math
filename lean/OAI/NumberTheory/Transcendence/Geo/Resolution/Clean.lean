module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Place
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
import Mathlib.RingTheory.Smooth.Field

/-!
# Clean coordinate flags

Apply the tangent criterion and coordinate exchange to build
coordinates compatible with any clean flag.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

variable {P : Place k} {H C : Ideal P.A} {c d : ℕ}
  {ι κ : Type} {z : ι → P.A}

namespace Place

open AlgebraicGeometry.Scheme

lemma Coord.card_le (h : P.Coord z) : Nat.card ι ≤ P.dim := Hom.Coord.card_le h

lemma Coord.chart (h : P.Coord z) (hle : P.dim ≤ Nat.card ι) : P.Chart z :=
  Hom.Coord.chart h hle

lemma Chart.dim (h : P.Chart z) : P.dim = Nat.card ι := Hom.Chart.rdim_eq h

lemma Coord.exists_chart (h : P.Coord z) :
    ∃ t : Fin (P.dim - Nat.card ι) → P.A, P.Chart (Sum.elim z t) :=
  Hom.Coord.exists_chart h

lemma coord_iff_diff :
    P.Coord z ↔ ∀ d : ι → P.A, ∃ δ : P.Diff, ∀ i, δ (z i) = d i := by
  refine ⟨Coord.diff, fun h => ?_⟩
  rw [coord_iff, RingHom.formalCoord_iff_surjective_evalPi
    P.formallySmooth P.eft (RingHom.id _)]
  intro d
  obtain ⟨δ, hδ⟩ := h d
  exact ⟨δ, funext hδ⟩

open IsLocalRing in
lemma Coord.append_of_diff (h : P.Coord z) {t : P.A}
    (δ : P.Diff) (hδ : ∀ i, δ (z i) ∈ P.m) (u : IsUnit (δ t)) :
    P.Coord (Sum.elim z (fun _ : Unit => t)) := by
  rw [coord_iff, RingHom.formalCoord_iff_surjective_evalPi
    P.formallySmooth P.eft (residue P.A)]
  let d : P.scalar.Tangent (residue P.A) := RingHom.Tangent.map (residue P.A) δ
  have hz (i) : d (z i) = 0 := (residue_eq_zero_iff _).mpr (hδ i)
  have ht : d t ≠ 0 := (u.map (residue P.A)).ne_zero
  intro f
  obtain ⟨e, he⟩ := (coord_iff.mp h).surjective_evalPi (residue P.A) (f ∘ Sum.inl)
  refine ⟨e + ((f (.inr ()) - e t) / d t) • d, funext ?_⟩
  rintro (i|⟨⟩)
  · simp only [RingHom.Tangent.evalPi_apply, RingHom.Tangent.add_apply,
      RingHom.Tangent.smul_apply, Sum.elim_inl, hz, mul_zero, add_zero]
    exact congrFun he i
  · simp [div_mul_cancel₀ _ ht]

end Place

lemma Clean.le_dim (h : Clean H c) (ne : H ≠ ⊤) : c ≤ P.dim := by
  obtain ⟨z, hz, _⟩ := h ne
  simpa only [Nat.card_fin] using hz.card_le

lemma Clean.section_of_diff (h : Clean H c) {t : P.A}
    (δ : P.Diff) (hδ : Logs δ H) (u : IsUnit (δ t)) :
    Clean (H ⊔ van t) (c+1) := by
  by_cases he : H = ⊤
  · rw [he, top_sup_eq]; exact clean_top
  obtain ⟨z, hz, rfl⟩ := h he
  simpa only [gen_elim, gen_const, Nat.card_sum, Nat.card_fin, Nat.card_unique] using
    (hz.append_of_diff δ (fun i => le_m he (hδ (mem_gen _ _))) u).clean

lemma Clean.coord [Finite ι] (h : Clean H c) (ne : H ≠ ⊤)
    (eq : gen z = H) (card : Nat.card ι = c) :
    P.Coord z := by
  obtain ⟨w, hw, rfl⟩ := h ne
  exact AlgebraicGeometry.Scheme.Hom.Coord.of_same_span hw ne eq (by rw [card, Nat.card_fin])

lemma Clean.extend [Finite ι] (h : Clean C c) (ne : C ≠ ⊤)
    (hz : P.Coord z) (le : gen z ≤ C) :
    ∃ (κ : Type) (_ : Finite κ) (w : κ → P.A),
      Nat.card ι + Nat.card κ = c ∧ gen z ⊔ gen w = C ∧ P.Coord (Sum.elim z w) := by
  obtain ⟨κ, _, w, card, eq⟩ := h.extend_gen ne hz le
  exact ⟨κ, inferInstance, w, card, eq, h.coord ne ((gen_elim ..).trans eq) (by
    rw [Nat.card_sum, card])⟩

lemma Clean.diff_section (h : Clean H c) {t : P.A}
    (ht : Clean (H ⊔ van t) (c+1)) (ne : H ⊔ van t ≠ ⊤) :
    ∃ δ : P.Diff, Logs δ H ∧ δ t = 1 := by
  obtain ⟨z, _, rfl⟩ := h (proper_of_le le_sup_left ne)
  have hco : P.Coord (Sum.elim z (fun _ : Unit => t)) :=
    ht.coord ne (by rw [gen_elim, gen_const]) (by rw [Nat.card_sum, Nat.card_fin, Nat.card_unique])
  obtain ⟨δ, hd⟩ := hco.diff (Sum.elim 0 1)
  refine ⟨δ, logs_gen fun i => ?_, hd (.inr ())⟩
  rw [show δ (z i) = 0 from hd (.inl i)]
  exact Ideal.zero_mem _

open IsLocalRing in
lemma Place.neat_m (P : Place k) : Neat P.m := by
  have h : ((residue P.A).comp P.scalar).FormallySmooth := by
    let := ((residue P.A).comp P.scalar).toAlgebra
    have : Algebra.EssFiniteType k (ResidueField P.A) :=
      P.eft.comp (RingHom.FiniteType.of_surjective _ residue_surjective).essFiniteType
    exact Algebra.FormallySmooth.of_perfectField
  obtain ⟨z, hz, e⟩ := h.exists_formalCoord_ker P.formallySmooth P.eft
    residue_surjective (IsNoetherian.noetherian _)
  have eq : P.m = gen z := ker_residue.symm.trans e
  rw [eq]
  exact (Place.coord_iff.mpr hz).clean.neat

lemma Clean.section_smaller (h : Clean H c) (hc : Clean C d)
    (le : H ≤ C) (ne : C ≠ ⊤) {t : P.A} (ht : Clean (C ⊔ van t) (d+1)) :
    Clean (H ⊔ van t) (c+1) := by
  by_cases u : van t = ⊤
  · rw [u, sup_top_eq]; exact clean_top
  obtain ⟨z, hz, rfl⟩ := h (proper_of_le le ne)
  obtain ⟨δ, hδ, hu⟩ := hc.diff_section ht (sup_proper ne u)
  have hco := hz.append_of_diff δ (fun i => le_m ne (hδ (le (mem_gen z i))))
    (show IsUnit (δ t) by rw [hu]; exact isUnit_one)
  simpa only [gen_elim, gen_const, Nat.card_sum, Nat.card_fin, Nat.card_unique] using hco.clean

lemma Clean.notMem_section (h : Clean H c) (ne : H ≠ ⊤)
    {t : P.A} (ht : Clean (H ⊔ van t) (c+1)) : t ∉ H := by
  intro hm
  rw [sup_eq_left.mpr (van_le.mpr hm)] at ht
  exact Nat.succ_ne_self _ (ht.codim_unique h ne)

end OAI.NumberTheory.Transcendence.Resolution
