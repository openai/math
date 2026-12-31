module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Root
import OAI.NumberTheory.Langlands.AG.PerfectionFlat

/-!
# Fitting elements of a meadow by roots of affine coordinates
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

open Function Filter

variable {k : Type} [Field k] {L M : CommAlgCat.{0} k} {ι : Type}

public lemma inj_dense [IsReduced L] {f : L ⟶ M}
    (h : DenseRange (ptMap (Spec.map f))) : Injective f.hom := by
  have d := (ptSpec L).surjective.denseRange.comp h (ptSpec L).continuous
  have d' : DenseRange (PrimeSpectrum.comap f.hom.toRingHom) :=
    d.mono (by rintro _ ⟨x, rfl⟩; exact ⟨_, (ptSpec_ptMap ..).symm⟩)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, nilradical_eq_zero] at d'
  exact (RingHom.injective_iff_ker_eq_bot _).mpr (le_bot_iff.mp d')

public lemma pow_bij (A : Type) [CommRing A] (p : ℕ) [PerfectRing A p] (e : ℕ) :
    Bijective (fun a : A => a ^ (p ^ e)) := by
  induction e with
  | zero => simp_rw [pow_zero, pow_one]; exact bijective_id
  | succ e ih =>
    simp_rw [pow_succ, pow_mul]
    exact (PerfectRing.bijective_frobenius (p := p)).comp ih

variable (p : ℕ)

private def step (k : Type) [Field k] (ι : Type) (n : ℕ) : P k ι ⟶ P k ι :=
  poly (fun i => var i ^ n)

private lemma step_var (n : ℕ) (b : P k ι ⟶ L) (i : ι) :
    (step k ι n ≫ b).hom (var i) = b.hom (var i) ^ n := by
  change b.hom ((poly _).hom _) = _
  rw [poly_var, map_pow]

private lemma step_good (e : ℕ) : PerfectEquiv p (Spec.map (step k ι (p^e))) := by
  intro B _
  change Bijective (fun b => step _ _ _ ≫ (b : _ ⟶ B))
  constructor
  · intro b c h
    dsimp only at h
    exact poly_ext (fun i => (pow_bij B p e).injective (by
      rw [← step_var, ← step_var, h]))
  · intro b
    choose x hx using fun i => (pow_bij B p e).surjective (b.hom (var i))
    exact ⟨poly x, poly_ext (fun i => by rw [step_var, poly_var]; exact hx i)⟩

variable [Fact p.Prime] [CharP k p] [PerfectRing k p]

private lemma step_range (e : ℕ) (x : P k ι) :
    ∃ y : P k ι, y ^ (p ^ e) = (step k ι (p ^ e)).hom x := by
  have : Nontrivial (P k ι) := inferInstanceAs (Nontrivial (MvPolynomial ..))
  have := ZeroCast.charP (P k ι) p
  induction x using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨b, rfl⟩ := (pow_bij k p e).surjective a
    exact ⟨algebraMap k _ b,
      (map_pow ..).symm.trans (AlgHom.commutes _ _).symm⟩
  | add a b ha hb =>
    obtain ⟨y, hy⟩ := ha
    obtain ⟨z, hz⟩ := hb
    exact ⟨y+z, by rw [add_pow_char_pow, hy, hz]; exact (map_add ..).symm⟩
  | mul_X a i h =>
    obtain ⟨y, hy⟩ := h
    exact ⟨y * var i, by
      rw [mul_pow, hy]
      change _ = (poly _).hom ((a : P k ι) * var i)
      rw [map_mul, poly_var]
      rfl⟩

public lemma fit [PerfectRing M p]
    {a : P k ι ⟶ M} (h : PerfectEquiv p (Spec.map a))
    {t : Set M} (ht : t.Finite) :
    ∃ (e : ℕ) (b : P k ι ⟶ M),
      poly (fun i => var i ^ p ^ e) ≫ b = a ∧ Injective b.hom ∧ t ⊆ b.hom.range := by
  obtain ⟨e, he⟩ := ((eventually_all_finite ht).mpr (fun x _ => h.lift_power x)).exists
  obtain ⟨b, rfl⟩ : ∃ b, step k ι (p^e) ≫ b = a :=
    (step_good p e M).surjective a
  rw [Spec.map_comp] at h
  have : IsReduced (P k ι) := inferInstanceAs (IsReduced (MvPolynomial ..))
  refine ⟨e, b, rfl, inj_dense
    ((h.of_comp_right (step_good p e)).isHomeomorph.surjective.denseRange), ?_⟩
  intro x hx
  obtain ⟨y, g⟩ := he x hx
  obtain ⟨z, hz⟩ := step_range p e y
  exact ⟨z, (pow_bij M p e).injective ((map_pow ..).symm.trans (by rw [hz]; exact g))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
