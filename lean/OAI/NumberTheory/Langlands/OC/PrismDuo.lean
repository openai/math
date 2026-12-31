module

public import OAI.NumberTheory.Langlands.OC.StageStamp
public import OAI.NumberTheory.Langlands.OC.Prism.PrismCarry

/-!
Window compatibility in prism persistence via paired stamps
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections

namespace Reindex

variable {s t : Scale} {c : ℝ} (r : Reindex s t c)
    {X Y : Space t} {K : Type}

abbrev rows (M : Mat X Y K) : Mat (r.space X) (r.space Y) K :=
  fun i => M (r.along i)

theorem atMost [Norm K] {M : Mat X Y K} (b : ℝ) (h : M.AtMost (b * c)) :
    (r.rows M).AtMost b := by
  intro u hu
  obtain ⟨v,hv,hvu⟩ := exists_between hu
  have ht : Tendsto (fun i => v * c * ((t.K (r.along i) : ℝ) / s.K i)) s.U (𝓝 v) := by
    simpa [mul_assoc, r.pos.ne'] using r.tendsto.const_mul (v * c)
  filter_upwards [r.filter.eventually (h _ (mul_lt_mul_of_pos_right hv r.pos)),
    ht.eventually (gt_mem_nhds hvu)] with i hi hu'
  intro y x
  refine (hi y x).trans (Real.exp_le_exp.mpr ?_)
  rw [← div_le_iff₀ (by exact_mod_cast s.K_pos i : (0 : ℝ) < s.K i), mul_div_assoc]
  exact hu'.le

end Reindex

namespace Stamp

variable {R : Arith} {v : R.Place} {a b : ℝ} {A B C : R.Bundle}

theorem seq {f g x y} (h : Stamp v a b A B f x) (k : Stamp v a b B C g y) :
    Stamp v a b A C (f ≫ₐ g) (x ≫ₐ y) :=
  ⟨h.clear.seq k.clear, by rw [h.eq_print, k.eq_print, Arith.Place.print_seq a b h.clear k.clear]⟩

theorem integral {i : Mor A.obj B.obj} {f} (e : A.map B i = f) :
    Stamp v a b A B ((v.reduce a b).map i) f := by
  subst f
  exact ⟨v.printable_map .., (v.print_map ..).symm⟩

end Stamp

namespace Prism

variable {c : ℝ}

section
variable {R S : Arith} (p : Prism R S c)

/-- A pair of window maps related by a prism. -/
structure Duo (v : R.Place) (w : S.Place) (a b a' b' : ℝ)
    (n m : ℕ) (A B : R.Bundle)
    (f : Mor (v.reduce a b A.obj) (v.reduce a b B.obj))
    (g : Mor (w.reduce a' b' (p.send n A).obj) (w.reduce a' b' (p.send m B).obj)) : Prop where
  grade : n = m
  witness : ∃ z, Stamp v a b A B f z ∧
    Stamp w a' b' (p.send n A) (p.send m B) g (p.map n m A B z)

namespace Facet

variable {p} {n m : ℕ} {A B : S.Bundle}
  (x : p.Facet n A) (y : p.Facet m B)
  (w : S.Place) (a b : ℝ)

/-- Re-express a target window map in terms of the prism images,
via the integral isomorphisms on unreduced bundles. -/
def bare (g : Mor (w.reduce a b A.obj) (w.reduce a b B.obj)) :
    Mor (w.reduce a b (p.send n x.src).obj) (w.reduce a b (p.send m y.src).obj) :=
  (w.reduce a b).map x.fits.lift.inv ≫ₐ g ≫ₐ (w.reduce a b).map y.fits.lift.hom

theorem bare_stamp {g z} (h : Stamp w a b A B g (x.map y z)) :
    Stamp w a b (p.send n x.src) (p.send m y.src) (x.bare y w a b g)
      (p.map n m x.src y.src z) := by
  simpa [bare, map] using (Stamp.integral x.fits.map_lift_inv).seq
    (h.seq (Stamp.integral y.fits.map_lift_hom))

end Facet
end

variable {s t : Scale} {A B : Base} (p : Prism A.R B.R c)
  (r : Reindex s t c) (k : p.Matches) (d : Realization s A)
  [PathAPI] [WinAPI] [AdeleBoxBound]
  {F : LField} (v : Place F)

/-- Through prism-based persistence (restriction, strong pushforward,
rescaling), window action is related by the prism after facet identifications
of target wires with prism images of source wires. -/
theorem win_duo (X Y : Wire t) {M : Mat X.space Y.space v.Comp}
    (g : X.space.grade = Y.space.grade) (hm : M.AtMost 0)
    (a b a' b' : ℝ) :
    let x := p.stage r d.toData X
    let y := p.stage r d.toData Y
    p.Duo (A.place F v) (B.place F v) a b a' b' X.space.grade Y.space.grade
      x.facet.src y.facet.src
      (d.stageWin v a b x.stage y.stage (r.rows M))
      (x.facet.bare y.facet (B.place F v) a' b'
        ((p.realization r k d).win v a' b' X Y M)) := by
  intro x y
  obtain ⟨N,hN,e⟩ := Mat.fine_approx g hm (min (-Arith.width a b * c) (-Arith.width a' b'))
  refine ⟨g, x.stage.map y.stage (r.matrix N), ?_, ?_⟩
  · exact d.stageStamp v a b x.stage y.stage (r.atMost 0 (by simpa using hm)) (r.admissible hN)
      (r.atMost _ (e.mono (min_le_left ..)))
  · exact x.facet.bare_stamp y.facet _ _ _
      ((p.realization r k d).stamp X Y hm hN (e.mono (min_le_right ..)))

omit [PathAPI] [WinAPI] [AdeleBoxBound] in
/-- The comparison for restriction/reindex at the same scale. -/
theorem Duo.same {R : Arith} {v : R.Place} {a b : ℝ} {n m : ℕ} {X Y : R.Bundle}
    {f g} (h : (Prism.same R).Duo v v a b a b n m X Y f g) : f = g := by
  obtain ⟨_,h,k⟩ := h.witness
  exact h.eq_print.trans k.eq_print.symm

end Prism
end OAI.NumberTheory.Langlands.OC
