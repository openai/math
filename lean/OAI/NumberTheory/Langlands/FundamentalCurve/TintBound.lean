module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Camp.Vat.TintPost
import OAI.NumberTheory.Langlands.FundamentalCurve.Slip
import OAI.NumberTheory.Langlands.PointReading
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.SatArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.Profile.Mass

/-! # Width bound by discrepancy to a common kernel -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

theorem IsReading.le_rk_seq_add {C : Ac.{0}} [Abel C] {a : C → ℝ} (r : IsReading a)
    {X Y Z : C} (f : Mor X Y) (g : Mor Y Z) :
    rkArrow a f + rkArrow a g ≤ rkArrow a (f ≫ₐ g) + a Y := by
  obtain ⟨_, _, F, l, hF, rfl⟩ := r
  simp only [rkArrow_read l hF, F.map_seq]
  exact l.le_rk_seq_add ..

theorem IsProbe.rk_sat {R : Arith} {a : R.C → ℝ} {c} (h : IsProbe a c)
    {X Y : R.C} [IsBundle X] [IsBundle Y] {f : Mor X Y} (hf : f.SatMono) :
    rkArrow a f = a X := by
  have := hf.bundle
  have e : ShortExactA f f.range.proj := ⟨hf.monic,f.exact_range,f.range.proj_epic⟩
  exact h.rkArrow_short e

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Camp.Vat

open ArithmeticIntersections Arith WireClass
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    {W : WireClass R} {U : R.wires.Sub} {l : t.Label G} {s : Sample P G}
    {w : ℝ} {b : Profile G} (v : Vat W U l s w b)
    {a c : W.book U}

local notation "Q" => W.quill U
local notation "S" => W.deck U

open Filter

variable [IntervalAPI] [TotalKit R]
local notation "F" => Quill.U (Q)
local notation "A" a:arg => W.board U (Quill.P (Q) a)
local notation "Y" x:arg => HStage.through (S) (S) l s x 0 b

/-- At arbitrarily large widths, both points have the same kernel answer. -/
def Chord (l : t.Label G) (x y : W.space U) (p : Profile G) : Prop :=
  ∃ᶠ w in atTop, ∀ n : W.OK (t.T w), ∃ r,
    W.Answer U x (X := n.inN) (l.kernel w p) r ∧ W.Answer U y (X := n.inN) (l.kernel w p) r

variable {x y : W.space U} {p : Profile G} (k : Chord l x y p)
include v k

private theorem arrow_fast (f : Mor a c) (u : ℝ)
    (ep : ∀ {w'}, u ≤ w' → ∀ z : Vat W U l s w' b, (z.send a).Epic) :
    rkArrow (Y x) ((F).map f) ≤ rkArrow (Y y) ((F).map f) + dist p b * (A c).rank := by
  obtain ⟨w',e,uw,ww⟩ := (k.and_eventually
    ((eventually_ge_atTop u).and (eventually_ge_atTop w))).exists
  let z : Vat W U l s w' b :=
    ⟨v.camp,v.camp.lamp.valid.gmono v.ok ww,v.broad.trans_le ww⟩
  obtain ⟨r,ax,ay⟩ := e (z.camp.lamp.widths z.nn)
  apply le_of_mul_le_mul_left _ v.camp.lamp.mult_pos
  rw [mul_add, ← mul_assoc]
  refine (z.tint_le f (ep uw z) ax ay).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ?_ ((S).H.rank_nonneg _)))
  have h := v.camp.lamp.est.setup
  exact (h.label.kernel_laws h.tape z.nn).rdist_le ..

omit v k [IntervalAPI] [TotalKit R] in
private theorem fast (_v : Vat W U l s w b) (a : W.book U) {d : ℝ}
    (hd : Jet.SlopeLower (W.sheet U a) (W.printCut U a) d) :
    ∃ u, ∀ {w'}, u ≤ w' → ∀ z : Vat W U l s w' b, (z.send a).Epic :=
  ⟨l.portage b d+1, fun hw z => z.send_epic a hd (by linarith)⟩

omit k [IntervalAPI] [TotalKit R] in
private theorem probe (x : W.space U) : IsProbe (Y x) b.mass := by
  simpa using v.camp.lamp.probe v.ok x

theorem rk_le (pos : 0 < b.mass) (f : Mor a c) :
    rkArrow (Y x) ((F).map f) ≤ rkArrow (Y y) ((F).map f) + dist p b * (A c).rank := by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨a',g,sg,gt,d,hd⟩ := v.camp.lower a (sub_lt_self _ (div_pos he pos))
  rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀' pos, mul_sub,
    ← (v.probe x).bundle, ← (v.probe x).bundle] at gt
  obtain ⟨u,e⟩ := v.fast a' hd
  have h := v.arrow_fast k (g ≫ₐ f) u e
  rw [AF.map_seq] at h
  have r := (v.probe x).read.le_rk_seq_add ((F).map g) ((F).map f)
  rw [(v.probe x).rk_sat sg] at r
  linarith only [gt,h,r,(v.probe y).read.rk_seq_le_right ((F).map g) ((F).map f)]


omit v in
theorem Chord.bound (h : Camp W U l s) (X : (S).H.C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : Profile G} {w}, 0 < b.mass → Vat W U l s w b →
      (S).through (S) l s y 0 b X ≤
      (S).through (S) l s x 0 b X + dist p b * C := by
  obtain ⟨a,c,f,r,hx,he⟩ := Quill.printed_over h.toBody.valid.generates X
  refine ⟨(A c).rank, (S).H.rank_nonneg _, ?_⟩
  intro b w hp v
  have i := v.rk_le k hp f
  have j := (v.probe x).read.rk_add hx he
  have n := (v.probe y).read.rk_add hx he
  rw [(v.probe x).bundle ((F) c)] at j
  rw [(v.probe y).bundle ((F) c)] at n
  linarith only [i,j,n]

end OAI.NumberTheory.Langlands.FundamentalCurve.Camp.Vat
