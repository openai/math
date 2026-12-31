module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.WebSlab
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.SlabFace

/-!
# Ordinary and branch views
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]
variable {F : Family D} {z : Vec I}

namespace Web
variable {W : Web F z} {t : Tie F z}

structure View (W : Web F z) (t : Tie F z) (r : ℝ) (v : Vec I) (X : Edges D I)
    (extra : I → I → ℝ) : Prop where
  pos : 0 < r
  credible : Credible v X
  displays : Displays (W.here t r) (W.act t r) v X
  lock {p u c} (s : Slab p u c) :
    Locked (W.here t r) (W.act t r p) (plusPrice v extra p.i p.j u*c)

def bill (v : Vec I) (X : Edges D I) (p : Label D I) :=
  X.mean.expect (value v X p)

variable {r : ℝ} {v : Vec I} {X : Edges D I} {extra : I → I → ℝ}

namespace View
variable (h : W.View t r v X extra)
include h

omit [Fintype I] in
theorem call (p : Probe D v) (c) :
    W.pay t r (tag p) c = X.mean.expect (fun x => max (c - X.read p x) 0) := by
  obtain ⟨_,a⟩ := h.displays
  rw [← read_tag]
  exact (a _ (fit_tag p)).pay c

omit [Fintype I] in
theorem totals : X.Totals v extra :=
  Displays.totals F t.pp h.displays h.credible (fun _ _ _ => h.lock)

theorem edges (g : W.Good) : X.Good v :=
  h.displays.good (g.valid t h.pos) h.credible

omit [Fintype I] in
theorem cost (p) : Costs (W.act t r p) (bill v X p) :=
  let ⟨_,a⟩ := h.displays
  have k := a p (Fits.all v t.pp p)
  ⟨k.tight, k.rank⟩

omit [Fintype I] in
theorem tail (p) : ∀ᶠ c in atTop, W.fee t r p c = bill v X p :=
  eventually_atTop.mpr ((h.cost p).tail _)

theorem slab_bill (g : W.Good) {p u c} (s : Slab p u c) :
    bill v X p = plusPrice v extra p.i p.j u*c := by
  obtain ⟨_,a⟩ := h.displays
  exact (a p (Fits.all v t.pp p)).mean
    ((locked_iff ((g.valid t h.pos).stationary p)).mp (h.lock s)).1

theorem add (g : W.Good) {p q l} (e : Plus p q l) :
    bill v X l = bill v X p + bill v X q := by
  obtain ⟨_,a⟩ := h.displays
  have k := g.valid t h.pos
  exact (a l (Fits.all v t.pp l)).mean
    (((h.cost p).mul (h.cost q)).of_same (k.stationary l)
      (k.same_mul _ _ _ e.li e.lj e.ri e.rj e.add))

end View

namespace Good
variable (g : W.Good) (t : Tie F z)
include g

theorem low (e : Agree v z t.x) (h : v t.x ≤ 1) (m : Market F v X) :
    W.View t (v t.x) v X (fun _ _ => 0) :=
  let l := g.listing t v e h
  ⟨v.pos _,m.toCredible,m.displays l,fun s => by simpa [plusPrice] using l.lock s⟩

theorem tie (m : Market F z X) : W.View t 1 z X (fun _ _ => 0) :=
  t.xi ▸ g.low t (fun _ _ => rfl) t.xi.le m

theorem calibrated (h : 1 ≤ r) (p) : Calibrated (W.here t r) (W.act t r p) := by
  have a := one_pos.trans_le h
  have k := g.valid t a
  constructor
  · by_cases d : p.i = p.j
    · exact (g.self t h d).1.tight
    exact k.tight_face.induct F t.pp (mem_univ _)
      (fun q _ _ _ s => ((locked_iff (k.stationary q)).mp (g.lock t h s)).1.tight) d
      (by simp)
  · intro c n
    cases n with
    | zero => simp
    | succ n =>
      rw [← (k.dose_nat p _).pay]
      exact g.flat t a _ _ (by positivity)

theorem high (h : 1 ≤ r) : ∃ X, W.View t r z X (branchExtra t.x t.y r) := by
  have a := one_pos.trans_le h
  obtain ⟨X,c,b⟩ := render (g.valid t a) z (fun _ _ => g.calibrated t h _)
    (fun _ => g.self t h)
  exact ⟨X,a,c,b,g.lock t h⟩

end Good
end Web
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
