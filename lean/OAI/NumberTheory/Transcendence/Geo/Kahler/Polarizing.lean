module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.CupWeyl
public import OAI.NumberTheory.Transcendence.Geo.Kahler.BettiLefschetz
public import OAI.NumberTheory.Transcendence.Geo.Betti.CoeffH
public import Mathlib.Analysis.Complex.Order
import OAI.NumberTheory.Transcendence.Geo.Betti.Point

/-!
# Properties of a rational polarizing Lefschetz class

Here the Weil operator is just a parameter; we record the
Hodge–Riemann positivity condition on the Lefschetz form.
Consequences: rational trace pairing formulas and
middle-degree nondegeneracy on suitable restriction images.

The middle-degree Weyl star acts trivially modulo the image of L,
as detected by pairing with elements orthogonal to this image.
Consequently, on a conjugation- and Weil-operator-stable
submodule of the middle cohomology containing the image of L,
cup-product has zero radical.
-/

public section

namespace OAI.NumberTheory.Transcendence.CupOp

variable {R : Type*} [Field R] {M : ℤ → Type*} [∀ i, AddCommGroup (M i)]

section

variable [∀ i, Module R (M i)] {c : CupOp R M} {d : ℕ} {x : M 2}
  {w : M d →ₗ[R] M (2*(d:ℤ)-d)}

private lemma cast_product {i : ℤ} (he : i = d)
    {j : ℤ} (n : ℕ) (h : n*2+j=i) (u : M j) (v : M d) :
    c.cup (k := 2*(d:ℤ)) (by omega) v (c.powMul x n h u) =
      c.cup (two_mul _).symm v (c.powMul x n (by omega) u) := by
  subst i; rfl

lemma Weyl.cup_middle (hw : c.Weyl d x d w) (L : c.HardLefschetz d x)
    (hb : ∀ i, i < 0 → Subsingleton (M i))
    {v : M d} (h : ∀ y : M ((d:ℤ)-2), c.cup (two_mul _).symm v (c.cup (by omega) x y) = 0)
    (z : M d) :
    c.cup (k := 2*(d:ℤ)) (by omega) v (w z) = c.cup (two_mul _).symm v z := by
  induction z using L.induction hb with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
  | str n r hr hi u hu =>
    rw [hw n r hr hi u hu, map_smul,
      cast_product (show 2*(d:ℤ)-d = d by omega)]
    simp only [show n-r = r by omega]
    cases r with
    | zero => simp
    | succ r =>
      rw [powMul_succ _ _ _ _ (t := (d:ℤ)-2) (by omega), h, smul_zero]

lemma LefForm.zero_middle {B : M d →ₗ[R] M d →ₗ[R] R} (hB : c.LefForm d x d B)
    (hb : ∀ i, i < 0 → Subsingleton (M i))
    {v : M d} (h : ∀ y : M ((d:ℤ)-2), c.cup (two_mul _).symm v (c.cup (by omega) x y) = 0)
    {z : M d} (hz : c.cup (two_mul _).symm v z = 0) :
    B v z = 0 := by
  obtain ⟨L,w,hw,rfl⟩ := hB
  rw [L.form_apply, hw.cup_middle L hb h, hz, map_zero, smul_zero]

end

end OAI.NumberTheory.Transcendence.CupOp

noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

open Module
open scoped ComplexOrder

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma cupOp_extend (R S : Type) [CommRing R] [CommRing S] [Algebra R S] :
    (cupOp R X).Maps (cupOp S X) (fun i => extendH R S X i) :=
  fun _ _ _ => extendH_cupH S

lemma cupOp_negative (A : Type) [AddCommGroup A] (X : Type) [TopologicalSpace X]
    (i : ℤ) (hi : i < 0) : Subsingleton (cohom A X i) := by
  cases i with
  | ofNat n => exact (Int.not_lt.mpr (Int.natCast_nonneg n) hi).elim
  | negSucc => infer_instance

/-- Polarization from a rational degree-two class. The compatibility
with Hodge action (e.g. circle invariance) in applications comes from
the cup-product formula. -/
structure Polarizing (d : ℕ) (x : cohom ℚ X 2) (C : ∀ i, cohom ℂ X i → cohom ℂ X i) :
    Prop where
  finite (i : ℤ) : Module.Finite ℚ (cohom ℚ X i)
  bc (i : ℤ) : IsBaseChange ℂ (extendH ℚ ℂ X i)
  positive (i : ℤ) :
    ∃ B, (cupOp ℂ X).LefForm d (extendH ℚ ℂ X 2 x) i B ∧
      ∀ z, z ≠ 0 → 0 < B (conjH X i z) (C i z)

namespace Polarizing

variable {d : ℕ} {x : cohom ℚ X 2} {C : ∀ i, cohom ℂ X i → cohom ℂ X i}
  (h : Polarizing d x C)
include h

lemma hlC : (cupOp ℂ X).HardLefschetz d (extendH ℚ ℂ X 2 x) := by
  obtain ⟨_, ⟨L, _⟩, _⟩ := h.positive 0
  exact L

lemma hl : (cupOp ℚ X).HardLefschetz d x :=
  ((cupOp_extend ℚ ℂ).hardLefschetz_baseChange h.bc).mp h.hlC

def formC (i : ℤ) : cohom ℂ X i →ₗ[ℂ] cohom ℂ X i →ₗ[ℂ] ℂ :=
  (h.positive i).choose

lemma lefFormC (i : ℤ) :
    (cupOp ℂ X).LefForm d (extendH ℚ ℂ X 2 x) i (h.formC i) :=
  (h.positive i).choose_spec.1

lemma pos {i : ℤ} {z : cohom ℂ X i} (hz : z ≠ 0) :
    0 < h.formC i (conjH X i z) (C i z) :=
  (h.positive i).choose_spec.2 z hz

def form (i : ℤ) : cohom ℚ X i →ₗ[ℚ] cohom ℚ X i →ₗ[ℚ] ℚ :=
  (h.hl.exists_lefForm (cupOp_negative _ _) i).choose

lemma lefForm (i : ℤ) : (cupOp ℚ X).LefForm d x i (h.form i) :=
  (h.hl.exists_lefForm (cupOp_negative _ _) i).choose_spec

lemma formC_extend {i : ℤ} (v w : cohom ℚ X i) :
    h.formC i (extendH ℚ ℂ X i v) (extendH ℚ ℂ X i w) = (h.form i v w : ℂ) := by
  have := h.finite 0
  exact (cupOp_extend ℚ ℂ).lefForm_baseChange h.bc (cupOp_negative _ _)
    (h.lefForm i) (h.lefFormC i) v w

lemma pull_top [Nonempty X] (f : C(X,Y)) (hx : x ∈ LinearMap.range (pullH ℚ f 2)) :
    ∃ z, pullH ℚ f (2*(d:ℤ)) z ≠ 0 := by
  obtain ⟨u, rfl⟩ := hx
  refine ⟨(cupOp ℚ Y).powMul u d (by omega) (constClass Y 1), ?_⟩
  rw [(cupOp_pull f).powMul, pullH_constClass]
  exact (map_ne_zero_iff _ (h.hl.bijective d (by omega) (by omega)).1).mpr
    ((map_ne_zero_iff _ constClass_injective).mpr one_ne_zero)

lemma pull_middle (f : C(X,Y)) (hx : x ∈ LinearMap.range (pullH ℚ f 2))
    (hs : Function.Surjective (pullH ℚ f ((d:ℤ)-2)))
    (hb : IsBaseChange ℂ (extendH ℚ ℂ Y d))
    (hc : ∀ z, C d (pullH ℂ f d z) ∈ LinearMap.range (pullH ℂ f d))
    (v : cohom ℚ X d) (hv : v ∈ LinearMap.range (pullH ℚ f d))
    (horth : ∀ u ∈ LinearMap.range (pullH ℚ f d), cupH (two_mul (d:ℤ)).symm v u = 0) :
    v = 0 := by
  have orth (u) : h.form d v (pullH ℚ f d u) = 0 := by
    refine (h.lefForm d).zero_middle (cupOp_negative _ _) ?_ (horth _ ⟨u,rfl⟩)
    intro y
    obtain ⟨t,rfl⟩ := hx
    obtain ⟨z,rfl⟩ := hs y
    exact horth _ ⟨_, pullH_cupH f _ t z⟩
  have mem : C d (extendH ℚ ℂ X d v) ∈ LinearMap.range (pullH ℂ f d) := by
    obtain ⟨z,rfl⟩ := hv
    rw [extendH_pullH]
    exact hc _
  by_contra ne
  apply (h.pos ((map_ne_zero_iff _ (extendH_injective ℚ ℂ X d)).mpr ne)).ne'
  obtain ⟨z,hz⟩ := mem
  rw [conjH_extendH_rat, ← hz]
  clear hz
  induction z using hb.inductionOn with
  | tmul => rw [← extendH_pullH, h.formC_extend, orth, Rat.cast_zero]
  | smul _ _ he => rw [map_smul, map_smul, he, smul_zero]
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂, zero_add]

lemma finiteC (i : ℤ) : Module.Finite ℂ (cohom ℂ X i) :=
  have := h.finite i
  Module.Finite.of_basis ((h.bc i).basis (Module.finBasis ℚ _))

variable {y : cohom ℚ Y 2} {D : ∀ i, cohom ℂ Y i → cohom ℂ Y i}

lemma similitudeC (k : Polarizing d y D)
    (g : ∀ i, cohom ℂ X i →ₗ[ℂ] cohom ℂ Y i)
    (maps : (cupOp ℂ X).Maps (cupOp ℂ Y) (fun i => g i))
    (bij : Function.Bijective (g 0)) {a : ℂ} (ha : a ≠ 0)
    (hx : g 2 (extendH ℚ ℂ X 2 x) = a • extendH ℚ ℂ Y 2 y)
    (i : ℤ) (v w : cohom ℂ X i) :
    k.formC i (g i v) (g i w) = a^i * h.formC i v w := by
  have := h.finiteC 0
  exact CupOp.Maps.lefForm (f := fun i => (g i).toAddMonoidHom)
    maps ha hx (RingEquiv.refl ℂ) (fun j r z => (g j).map_smul r z)
    bij (cupOp_negative _ _) (h.lefFormC i) (k.lefFormC i) v w

end Polarizing
end OAI.NumberTheory.Transcendence.Betti
