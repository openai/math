module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross.Gear.Load
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross.Flow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Spec

/-!
# One configuration with tilt
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross

open ED ED.Torsion ED.Code
open Mirror Spindle
open scoped Ac Space Matrix

open Matrix

variable {G : Ac.{0}} [Abel G] [Space G] {X : G} {n : Type} [Fintype n]
    [Division] [TorsionData] [Phases]
variable {I J : Type} [Fintype I] [Fintype J]

/-- Data for a flight. -/
structure Station (b : Bundle n X) (I J : Type) [Fintype I] [Fintype J] where
  gear : Gear b
  cfg : Config I J
  B₀ : Mat
  B : Mat
  L : Keys n
  full : Full L
  formula : B = B₀ + toll L b.T
  ok : cfg.OK B

namespace Station

variable {b : Bundle n X} (s : Station b I J)

abbrev A := s.gear.A
abbrev pos (j) := s.cfg.pos j
abbrev neg (k) := s.cfg.neg k
abbrev left (j) := (s.pos j).left s.B 0 (mp s.L)
abbrev right (k) := (s.neg k).right s.B 0 (mp s.L)
abbrev test (k) := (s.neg k).testSide s.B 0 (mp s.L)
abbrev P (j) := sampleP s.cfg s.B₀ s.L b.scanner j
abbrev Jcut (k) := sampleJ s.cfg s.B₀ s.L b.scanner k
abbrev cost := rates s.cfg s.B

lemma move_loc (r : Batch I J) i j :
    along (r.dir ᵥ* s.L) (r.base i ᵥ* mp s.L) (r.panel.pt j) =
      move s.L r (i,j) := by
  simpa [mulVec_transpose,move,Batch.loc,mp_transpose] using
    (along_pull s.Lᵀ r.dir (r.base i) (r.panel.pt j)).symm

lemma vp_row (p : Dir) :
    vp p ᵥ* mp s.L = vp (p ᵥ* s.L) := by
  simpa [mulVec_transpose,mp_transpose] using (vp_mulVec s.Lᵀ p).symm

lemma notNull {r : Batch I J} {B} (h : r.OK B) : r.dir ᵥ* s.L ≠ 0 := by
  intro e
  have := h.positive
  rw [s.full _ e] at this
  simp [deg] at this

lemma degree (p : Dir) :
    deg s.B₀ p + deg b.T (p ᵥ* s.L) = deg s.B p := by
  rw [s.formula,deg_add]
  simpa [mulVec_transpose,toll] using congrArg (deg s.B₀ p + ·) (deg_pull b.T s.Lᵀ p).symm

lemma twist_total (p : Dir) (a) :
    twist s.B₀ 0 p a + twist b.T 0 (p ᵥ* s.L) (a ᵥ* mp s.L) = twist s.B 0 p a := by
  have h := twist_add s.B₀ (toll s.L b.T) 0 0 p a
  rw [add_zero] at h
  rw [s.formula,h]
  simpa [mulVec_transpose,toll,mp_transpose] using
    congrArg (twist s.B₀ 0 p a + ·) (twist_pull b.T s.Lᵀ 0 p a).symm

lemma entersP (j) :
    Enters b (plusQuery s.cfg s.B₀ s.L j) ((s.pos j).dir ᵥ* s.L)
      (s.left j) (s.pos j).panel (move s.L (s.pos j)) where
  ne := s.notNull (s.ok.pos j)
  probe _ := rfl
  pts _ := rfl
  loc := s.move_loc _
  row := s.vp_row _
  degree _ := s.degree _
  twist _ := s.twist_total ..
  panel := (s.ok.pos j).panel
  stripe := (s.ok.pos j).left_good ..

lemma entersJ (k) :
    Enters b (minusQuery s.cfg s.B₀ s.L k) ((s.neg k).dir ᵥ* s.L)
      (s.right k) (s.neg k).panel (move s.L (s.neg k)) where
  ne := s.notNull (s.ok.neg k)
  probe _ := rfl
  pts _ := rfl
  loc := s.move_loc _
  row := (Batch.right_row ..).trans (s.vp_row _)
  degree i := by simp [Query.actual,minusQuery,right,neg,Batch.right_d,add_assoc,s.degree]
  twist i := by simp [Bundle.twistAt,minusQuery,right,neg,Batch.right_u,add_assoc,s.twist_total]
  panel := (s.ok.neg k).panel
  stripe := (s.ok.neg k).right_good ..

lemma comp_right (k) : (s.right k).comp (s.neg k).panel = s.test k :=
  Stripe.comp_comp ..

end Station

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross
