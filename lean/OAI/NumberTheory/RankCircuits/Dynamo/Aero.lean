module
public import OAI.NumberTheory.RankCircuits.Dynamo.CoarseTrade
public import OAI.NumberTheory.RankCircuits.Crystal.Ascent

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp Square HX Tunnel Crystal.Deck Harp.Instrument
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable [PlaceAPI] [Rails]
variable {z : Archive} [z.Ukulele] [z.Printer] [z.Airtime]
variable {s : Slot} (l : Low s)

/-- Deck step assumptions collected, on top of Airtime etc. -/
structure Aero (z : Archive) [z.Ukulele] [z.Printer] : Prop where
  engine : z.harp.Engine z.seed
  ascent : z.Ascent

section Base
omit [PlaceAPI] [Rails]

theorem rebate_eq (E : EC.Env) {d e : Duet} (k : Adjacent d e) (c b : Clocks) :
    2 * (((both d c).base E).val - ((both e b).base E).val) =ₐ[Q 399] rebate E := by
  have h (i : Legs) := stageBase_drop E (r:=duetRow d i) (s:=duetRow e i)
    (by simpa [Adjacent] using k)
    (by rcases legs_cases i with rfl | rfl <;> simp)
  have cost : rebate E = Igneous.W * (12 * hlog (Igneous.step E)) := by
    unfold rebate Igneous.step
    congr 1
    standardize
    rw [Real.log_pow]
  rw [cost,both,both,Fuel.base,Fuel.base,Fuel.nominal_pair,Fuel.nominal_pair]
  xrtrop [h 0,h 1]


theorem free_pair {h : Hist} {d} (x : h.Free d) : FreshPair h.permit d := by
  intro i; rw [Hist.permit_not_rows]
  rcases legs_cases i with rfl | rfl
  · exact x.1
  exact x.2

private theorem src_permit {h d e} (k : Cross h d e) (c : Clocks) :
    ∃ p, h.permit ≤ p ∧ (∀ r, (both d c).Uses r → r ∈ p.rows) ∧ FreshPair p e := by
  let hh := (h.snoc (.tap (duetRow d 0) 0)).snoc (.tap (duetRow d 1) 0)
  refine ⟨hh.permit, ((h.snoc_prefix _).trans (Hist.snoc_prefix _ _)).permit,?_,?_⟩
  · intro r t
    by_contra g
    simp [hh] at g
    simp [both,g.1.2,g.2] at t
  intro i
  simp only [hh,Hist.permit_not_rows,Hist.fresh_snoc,Cmd.row_tap]
  exact ⟨⟨by simpa using free_pair k.right i,(k.adj.ne 0 i).symm⟩,(k.adj.ne 1 i).symm⟩

private theorem tag_flare (d c) (v) (n : Zoom.final.mode v ≠ .mix) :
    Zoom.final.tag deckDamp (both d c) v =
      flare d (slide c (Zoom.final.offset v)) (Zoom.final.scale deckDamp v) := by
  rw [Dynamo.Template.tag,ite_eq_right n,Dynamo.Template.fuel,both_shift]; rfl

end Base

variable {h : Hist} {d e : Duet} {c b : Clocks} {f : Crystal.Deck.Foot} {u v : ℝˢ}


theorem exposed_run (z : Archive) [z.Ukulele] [z.Printer] [z.Airtime] (l : Low s) (o : h.OK)
    (d) (x : Center c) {r} (g : Damp r) (w) :
    z.Exposed l
      (z.harp.run Zoom.final r (both d c) (z.harp.start z.seed h) w) := by
  have a := (z.harp.trail_start z.seed o).mono (h.permit.le_all le_rfl)
  exact Node.exposed l (a.trans (z.harp.trail_run _ Zoom.final_good g
    ((centered_both d c).mpr x).warm (by simp) w))

theorem exposed_quote (z : Archive) [z.Ukulele] [z.Printer] [z.Airtime] (l : Low s) (o : h.OK) (d)
    (x : Center c) : z.Exposed l (z.harp.quoteEnd z.seed h d c) :=
  z.exposed_run l o d x deck_damp _

theorem exposed_twin (z : Archive) [z.Ukulele] [z.Printer] [z.Airtime] (l : Low s) (o : h.OK) (d)
    (x : Center c) : z.Exposed l (z.harp.twin z.seed h d c) :=
  z.exposed_run l o d x damp_zero _

@[trop_unfold] def SmallAngle (u : ℝˢ) := |u| ≤ expU 4095

theorem Aero.fly (p : z.Aero) (k : Cross h d e) (x : Center c) (y : Center b)
    (fit : Fits f c u b v) (su : SmallAngle u) (sv : SmallAngle v) :
    z.harp.quoteBid z.seed h e b ≤ₐ[rQ 199] z.harp.quoteBid z.seed h d c ∧
    (z.harp.quoteBid z.seed h d c =ₐ[rQ 190] z.harp.quoteBid z.seed h e b →

      ((z.climb l k.adj f u v (z.onto l (z.harp.quoteEnd z.seed h d c))).d
        (z.onto l (z.harp.quoteEnd z.seed h e b))).val ≺ₐ[Q 190] 1 ∧
      z.harp.quoteFee z.seed h d c =ₐ[rQ 190] z.harp.quoteFee z.seed h e b) := by
  have src := p.engine.pair k.ok k.left x deck_damp
  have dst := p.engine.pair k.ok k.right y deck_damp
  have rx := z.exposed_run l k.ok d x deck_damp
  have ry := z.exposed_run l k.ok e y deck_damp
  refine coarse_compare src dst
    (fun w => z.ontoFit l _ (rx w).fits) (fun w => z.ontoFit l _ (ry w).fits)
    (by legal) (by legal)
    (fun a b => (rx a).d (rx b)) (fun a b => (ry a).d (ry b))
    (z.climb l k.adj f u v) (by legal) (z.d_climb l k.adj f u v) ?_ ?_
  · intro j t m w off
    obtain ⟨_,charge⟩ := src.charged t
    rw [tag_flare _ _ _ (by rw [m]; standardize; simp)] at charge
    unfold ontoFit
    rw [z.harp.run_off _ _ _ off,z.harp.run_off _ _ _ off]
    have h := p.ascent.save l k.adj f u v (z.harp.trail_start z.seed k.ok)
      (free_pair k.left) (free_pair k.right) charge.fired
    trop [rebate_eq z.E k.adj c b]

  intro j t
  unfold ontoFit toll
  obtain ⟨_,charge⟩ := dst.charged t
  by_cases n : Zoom.final.mode j = .mix
  · simp only [Dynamo.Template.tag,ite_eq_left n] at charge ⊢
    exact z.gap_on_idle l _ charge _
  obtain ⟨_,m,g,q⟩ := src_permit k c
  have start := (z.harp.trail_start z.seed k.ok).mono m
  have a := (start.charged_run Zoom.final_good deck_damp src.warm g t).fired
  rw [tag_flare _ _ _ n] at charge a
  rw [tag_flare _ _ _ n,tag_flare _ _ _ n]
  exact p.ascent.gap l k.adj (fit.slide _) su sv q a charge

end OAI.NumberTheory.RankCircuits.Archive
