/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Chill

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


open HX HX.Obj ProbabilityTheory
set_option synthInstance.maxSize 4096

lemma gauss_test : TailTest Window.gauss (fun k => Normal.tail (Real.sqrt 2) k ^ 2) := by
  have e : (gaussianReal 0 1).map (fun x => Real.sqrt 2 * x) = Window.gauss := by
    rw [gaussianReal_map_const_mul, mul_zero,mul_one]
    unfold Window.gauss
    congr 1
    ext; norm_num
  rw [← e]
  intro k
  rw [hasMean_map (by fun_prop) (by unfold hinge; fun_prop)]
  exact ⟨(Normal.hinge_mem ..).integrable_sq,(Normal.tail_sq ..).symm⟩

lemma Car.gauss {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj} {c : Car X}
    {f A B} (h : c.Seen f A) (s : c.Seen 0 B)
    (n : ∀ k, HasSt (A.ntail B (G.ofReal k)^2) (Normal.tail (Real.sqrt 2) k ^ 2)) :
    MeasurePreserving f c.law Window.gauss := by
  refine ⟨h.pl.cont.measurable,c.plane.marginal h.pl (fun k => ?_)⟩
  rw [show tailCurve (c.plane.render f) 0 k = _ from
    (h.seen.tail ((c.seen_zero B).mp s) k).unique (n k)]
  exact gauss_test k


lemma Car.Seen.ae {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj} {c : Car X}
    {f g A} (h : c.Seen f A) (k : c.Seen g A) : f =ᵐ[c.law] g := by
  have m := c.plane.distance h.pl k.pl
  have z : ∫ x, (f x - g x)^2 ∂c.law = 0 := m.val.trans (D_zero.mpr (h.seen.unique k.seen))
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) m.1).mp z]
  intro x s; exact sub_eq_zero.mp (sq_eq_zero_iff.mp s)

open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

namespace Take
variable (t : Take F ξ ε)
  {a : Slot} {x y : ℝˢ} {u v : ℝ}

lemma first_tail (ha : Sector ξ ε a) (k) :
    HasSt ((t.wave a 1).ntail (t.cold a) (z.main.G.ofReal k)^2)
      (Normal.tail (Real.sqrt 2) k ^ 2) := by
  have h := t.tail ha HasSt.one HasSt.zero k
  rw [t.wave_zero ha,sub_zero,abs_one,mul_one] at h
  exact h.pow 2

lemma second (ha : Sector ξ ε a) : (t.base ha).Seen Prod.snd (t.cold a) := by
  rw [show @Prod.snd ℝ ℝ = lin (0,1) from by ext; simp [lin], ← t.wave_zero ha]
  exact t.runs ha HasSt.zero _


lemma law (ha : Sector ξ ε a) : (t.base ha).law = coldLaw := by
  have e := Car.gauss (t.first ha) (t.center ha) (t.first_tail ha)
  rw [coldLaw, ← e.map_eq,Measure.map_map (by fun_prop) e.measurable]
  conv => lhs; rw [← Measure.map_id (μ := (t.base ha).law)]
  apply Measure.map_congr
  filter_upwards [(t.second ha).ae (t.center ha)] with x hx
  exact Prod.ext rfl hx
