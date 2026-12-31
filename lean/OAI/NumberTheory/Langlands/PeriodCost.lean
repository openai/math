module

public import OAI.NumberTheory.Langlands.CompleteDef
public import OAI.NumberTheory.Langlands.Price.CompareDefs
import OAI.NumberTheory.Langlands.Price.RCost
import OAI.NumberTheory.Langlands.PhaseLaw

/-!
# Period costs

Paper 5, estimates used in Vertical (vert:rules). Given a transformation
between displays (e.g., action of a period map), we show that cost (mass of cone) does
not increase under price cuts, and is subadditive on triangles. As in the text, but
just numerical rank manipulations; and we don't need any enhanced data.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Display

open CategoryTheory MeasureTheory
open scoped Real

variable {C D : TriCat} {P : Price C} {Q : Price D}
  {F G : C ⥤ D} (hf : P.Display Q F) (hg : P.Display Q G) (s : F ⟶ G)
  {X Y Z : C}

include hf hg

private def defect (_hf : P.Display Q F) (_hg : P.Display Q G) (s : F ⟶ G) (X : C) (p : ℝ) :=
  P.r p X - Q.rk p (s.app X)

private lemma rcost_app (p : ℝ) :
    Q.rcost p (s.app X) = defect hf hg s X p + defect hf hg s X (p-1) := by
  rw [Q.rcost_rk, hg.r, hf.r]
  rfl

private lemma cost_app_le (h : ∀ p, defect hf hg s X p ≤ defect hf hg s Y p) :
    Q.cost (s.app X) ≤ Q.cost (s.app Y) :=
  Q.mass_le_of_r_le fun p => by
    change Q.rcost p _ ≤ Q.rcost p _
    rw [rcost_app hf hg, rcost_app hf hg]
    exact add_le_add (h _) (h _)

lemma cost_app_tri (t : C.ext X Y Z) :
    Q.cost (s.app Y) ≤ Q.cost (s.app X) + Q.cost (s.app Z) := by
  obtain ⟨f, g, t⟩ := t
  have h (p) : defect hf hg s Y p ≤ defect hf hg s X p + defect hf hg s Z p := by
    have e : F.map f ≫ s.app Y ≫ G.map g = 0 := by
      rw [← s.naturality, ← Category.assoc, (hf.exact t).comp, Limits.zero_comp]
    have l := Q.rk_frob_zero p e
    rw [s.naturality, ← s.naturality g] at l
    have a := Q.rk_le_comp_add p (s.app X) (G.map f)
    have b := Q.rk_le_comp_add p (F.map g) (s.app Z)
    rw [hg.rk, hg.r] at a
    rw [hf.rk, hf.r] at b
    unfold defect
    linarith [P.rk_add p t]
  unfold cost
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 / π)
  rw [mul_add, ← Q.integral_r, ← Q.integral_r, ← Q.integral_r,
    ← integral_add (Q.integrable_r _) (Q.integrable_r _)]
  refine integral_mono (Q.integrable_r _)
    ((Q.integrable_r _).add (Q.integrable_r _)) fun p => ?_
  change Q.rcost p _ ≤ Q.rcost p _ + Q.rcost p _
  rw [rcost_app hf hg, rcost_app hf hg, rcost_app hf hg]
  linarith [h p, h (p-1)]

lemma cost_app_cut {a : ℝ} (t : P.IsCut a X Y Z) :
    Q.cost (s.app X) ≤ Q.cost (s.app Y) ∧ Q.cost (s.app Z) ≤ Q.cost (s.app Y) := by
  obtain ⟨f, g, h⟩ := t.ext
  constructor
  · apply cost_app_le hf hg
    intro p
    have hr : P.rk p f = P.r p X := by
      linarith [P.r_split p t, P.rk_le_source p f, P.rk_add p h, P.rk_le_target p g]
    have e : Q.rk p (G.map f) = Q.r p (G.obj X) := by rw [hg.rk, hr, hg.r]
    have l := Q.rk_le_comp_add p (F.map f) (s.app Y)
    rw [s.naturality, Q.rk_comp_mono e, hf.rk, hr, hf.r] at l
    unfold defect
    linarith
  · apply cost_app_le hf hg
    intro p
    have hr : P.rk p g = P.r p Z := by
      linarith [P.r_split p t, P.rk_le_source p f, P.rk_add p h, P.rk_le_target p g]
    have e : Q.rk p (F.map g) = Q.r p (F.obj Z) := by rw [hf.rk, hr, hf.r]
    have l := Q.rk_le_comp_add p (s.app Y) (G.map g)
    rw [← s.naturality, Q.rk_comp_epi e, hg.rk, hr, hg.r] at l
    unfold defect
    linarith

open Limits

lemma app_cut_zero {a : ℝ} (t : P.IsCut a X Y Z) (hy : s.app Y = 0) :
    s.app X = 0 ∧ s.app Z = 0 := by
  obtain ⟨f, g, u⟩ := t.ext
  have lo : Q.Low (a+1) (G.obj Z) := Q.low_mono (hg.low t.low) (by linarith)
  constructor
  · exact Q.lift_ext (hg.exact u) lo (hf.high t.high)
      (by rw [← s.naturality, hy, comp_zero, zero_comp])
  · exact Q.desc_ext (hf.exact u) (hf.high t.high) lo
      (by rw [s.naturality, hy, zero_comp, comp_zero])

end OAI.NumberTheory.Langlands.Price.Display

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits

variable {C D : TriCat} {F G H : C ⥤ D} (s : F ⟶ G)
  {X Y Z : C}

lemma TriCat.Exact.app_comp_zero (hg : Exact G) (u : G ⟶ H)
    (t : C.ext X Y Z) (hz : s.app Z = 0) (hx : u.app X = 0) :
    s.app Y ≫ u.app Y = 0 := by
  obtain ⟨_, g, t⟩ := t
  have z : s.app Y ≫ G.map g = 0 := by rw [← s.naturality, hz, comp_zero]
  obtain ⟨_, e⟩ := (hg t).lift z
  rw [← e, Category.assoc, u.naturality, hx, zero_comp, comp_zero]

lemma Price.cost_app_iso (Q : Price D) (e : X ≅ Y) :
    Q.cost (s.app X) = Q.cost (s.app Y) := by
  rw [← Q.cost_comp_iso _ (G.map e.hom), ← s.naturality, Q.cost_iso_comp]

end OAI.NumberTheory.Langlands
