module

public import OAI.NumberTheory.Langlands.Price.IntegralSplit
public import OAI.NumberTheory.Langlands.Price.RankDef
public import OAI.NumberTheory.Langlands.Price.MassDef
import OAI.NumberTheory.Langlands.Price.IntegralBasic
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.Price.Rank

/-!
# Lifting in a fully split integral price

In the coefficient slot we can lift through an arrow with an error
factoring through an object of small mass. Only the relevant **degree**
matters. We use different-shift Hom vanishing in both directions, i.e.
the `OrthoSplit` hypothesis.
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory

variable {C : TriCat.{0}} {P : Price C} {X Y Z K : C}

lemma mass_eq_r_pure {p : ℝ} (h : P.Icc p p X) :
    P.mass X = P.r (p - 1/2) X := by
  have l : P.High (p-1/2) X := h.1 (by linarith)
  have u : P.Low (p-1/2+1) X := P.low_mono h.2 (by linarith)
  rw [P.r_of_icc ⟨P.high_ge l, u⟩, P.Z_pure h, turnIm_smul, turnIm_ray]
  rw [show Real.pi * (p - (p - 1/2)) = Real.pi/2 by ring, Real.sin_pi_div_two, mul_one]

lemma IsIntegral.pure_of_band (int : P.IsIntegral) {k : ℤ} (l : P.High (k - 1/2) X)
    (u : P.Low (k - 1/2 + 1) X) : P.Icc k k X := by
  have : P.High ((k-1 : ℤ):ℝ) X := P.high_mono l (by push_cast; linarith)
  rw [int.high_iff_ge] at this
  push_cast at this
  rw [sub_add_cancel] at this
  exact ⟨this, (int.low_iff (by linarith) (by linarith)).mp u⟩

namespace OrthoSplit

variable (s : P.OrthoSplit)
include s

private lemma low_lift {p : ℝ} {i : K ⟶ Y} {q : Y ⟶ Z}
    (t : C.tri i q) (h : P.High p K) (l : P.Low (p+1) X) (f : X ⟶ Z) :
    ∃ g, g ≫ q = f := by
  obtain ⟨_, a⟩ := C.exists_susp K
  obtain ⟨_, b⟩ := t.rot a
  exact b.lift (s l ((P.high_susp a).mpr h) _)

variable (int : P.IsIntegral) {k : ℤ}
include int

private lemma take {i : K ⟶ Y} {q : Y ⟶ Z} (t : C.tri i q)
    (h : P.High (k-1/2) K) (z : P.High (k-1/2) Z) :
    let p := (k:ℝ) - 1/2
    ∃ (U : C) (a : U ⟶ Y) (b : Z ⟶ U),
      P.Icc k k U ∧ P.r p U = P.r p Z ∧ a ≫ q ≫ b = 𝟙 U ∧
      ∀ {W : C}, P.Low (p+1) W → ∀ f : W ⟶ Z, f ≫ b ≫ a ≫ q = f := by
  intro p
  have cut := P.cut (p+1) Z
  obtain ⟨hi, lo, _, b, v⟩ := cut
  have hw : P.High p _ := P.high_right v.ext z hi (by unfold p; linarith)
  obtain ⟨d, ed⟩ := s.low_lift v (p := p) (P.high_mono hi (by linarith)) lo (𝟙 _)
  obtain ⟨a, rfl⟩ := s.low_lift t h lo d
  rw [Category.assoc] at ed
  refine ⟨_, a, b, int.pure_of_band hw lo, ?_, ed, ?_⟩
  · simpa only [P.r_ge (P.high_ge hi), zero_add] using (P.r_split p (P.cut (p+1) Z)).symm
  · intro W lw f
    apply v.lift_ext (s lw hi)
    simp only [Category.assoc, ed, Category.comp_id]

/-- A full cell. -/
lemma cell (k : ℤ) (X : C) :
    ∃ (U : C) (a : U ⟶ X),
      P.Icc k k U ∧ P.rk (k-1/2) a = P.r (k-1/2) X ∧ P.mass U ≤ P.mass X := by
  let p := (k:ℝ) - 1/2
  obtain ⟨hi, lo, i, _, v⟩ := P.cut p X
  obtain ⟨U,a,b,pure,e,id,_⟩ := s.take int (k := k) (C.id₂ _)
    (P.high_zero _ (Limits.isZero_zero _)) hi
  have eq : P.r p X = P.r p U := by
    rw [e]
    simpa only [P.r_low lo, add_zero] using P.r_split p (P.cut p X)
  refine ⟨_, a ≫ i, pure, ?_, ?_⟩
  · have r := P.rk_comp_le_left p a (𝟙 _ ≫ b)
    rw [id, P.rk_id] at r
    rw [P.rk_comp_mono (P.rk_mono_of_low v (P.low_mono lo (by unfold p; linarith))), eq]
    exact (P.rk_le_source ..).antisymm r
  · rw [mass_eq_r_pure pure, ← eq]
    apply P.r_le_mass

/-- Lift a single-degree arrow. The error factors through
a single-degree item whose mass is bounded by the missed rank. -/
lemma liftCell (x : P.Icc k k X) (f : X ⟶ Y) (g : Z ⟶ Y) :
    ∃ (U : C) (a : X ⟶ U) (b : U ⟶ Y) (l : X ⟶ Z),
      f - l ≫ g = a ≫ b ∧ P.Icc k k U ∧
      P.mass U ≤ P.r (k-1/2) Y - P.rk (k-1/2) g := by
  let p := (k:ℝ) - 1/2
  obtain ⟨_, v, t⟩ := C.cone g
  obtain ⟨I,q,j,eq,⟨_,_,tq,h⟩,_,_,tj,u⟩ := P.factor p (f ≫ v)
  have z := P.high_right tq.ext (p := p) (x.1 (by dsimp [p]; linarith)) h (by linarith)
  obtain ⟨U,a,b,c,e,_,all⟩ := s.take int (k := k) tq h z
  have w := all (P.low_mono x.2 (by linarith)) q
  have : (f - ((q ≫ b) ≫ (a ≫ f))) ≫ v = 0 := by
    simp only [Preadditive.sub_comp, Category.assoc, ← eq]
    simp only [← Category.assoc] at w ⊢
    rw [w, sub_self]
  obtain ⟨l, el⟩ := t.lift this
  refine ⟨U, q ≫ b, a ≫ f, l, by rw [el, sub_sub_cancel], c, ?_⟩
  rw [mass_eq_r_pure c, e]
  have d := P.rk_epi_mono (P.rk_epi_of_high tq h) (P.rk_mono_of_low tj u)
  change P.r p I ≤ P.r p Y - P.rk p g
  rw [← d, eq]
  exact (P.rk_comp_le_right p _ _).trans_eq (by linarith [P.rk_add p t])

end OrthoSplit

end OAI.NumberTheory.Langlands.Price
