module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Switches
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.LatticeTracks
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.ChargeEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.GeneratorLimits

/-!
# Switch calculations

In particular the limits of the finite bids represent joins
(*even* when the coefficient field doesn't contain the payments).
For the proof, the ambient realm calculation is unchanged by enlarging
the allowance to all coefficients; there exact payments can be used
in the representatives.

Adapts Conjecture.Template.Close.Switch, Bin, OperatorBounds.Assembly.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice OAI.Analysis TensorArrays
open GHZ (Tile Bin)
open Matrix Filter Topology

class PresentationLaws : Prop where
  law : TabletCalculus
  fees : Quotation

theorem PresentationLaws.of_prerequisites (h : TabletCalculus) (k : Quotation) : PresentationLaws := ⟨h,k⟩

abbrev tag {l r : PortLayout} (b : Bin l r) : PairTag l r :=
  ⟨b.dst,b.inL,b.inR,b.localL,b.localR,b.injL,b.injR,b.inL_ne_inR⟩

section
variable {X : Type} (p q : Tile X) (b : Bin p.gen.portLayout q.gen.portLayout)

/-- Exact computation by score weighting. -/
lemma ticker_mat (f : ValuationType) (t s : ℝ) (x : X) (j) :
    (ticker p q b f t s).mat x j =
      cash f (b.score p q s j / t) * (b.gen p q).mat x j := by
  change b.fill _ _ x j = _ * b.fill _ _ x j
  by_cases h : j ∈ Set.range b.ports
  · rcases h with ⟨(j|j), rfl⟩
    · rw [show b.ports (.inl j) = b.inL j from rfl, Bin.fill_inL, Bin.fill_inL, Bin.score, Bin.tagL]
      rfl
    · rw [show b.ports (.inr j) = b.inR j from rfl, Bin.fill_inR, Bin.fill_inR, Bin.score, Bin.tagR]
      rfl
  rw [b.fill_void _ _ x h, b.fill_void _ _ x h, mul_zero]

lemma tag_at (s : ℝ) : b.dst.net.At b.y (b.score p q s) :=
  fun _ _ h => by rw [Bin.score, Bin.score, b.tagAt _ _ h]

lemma ticker_arch (t s : ℝ) : ticker p q b .arch t s = b.thaw p q s t :=
  GHZ.gen_ext rfl (heq_of_eq (Matrix.ext (ticker_mat p q b .arch t s)))

variable [Fintype X]

lemma bid_arch (s : ℝ) (c : VolumeData) :
    bid p q b s (.arch c) = b.heat p q s c := by
  change (ticker p q b .arch c.t s).vol c = (b.thaw p q s c.t).vol c
  rw [ticker_arch]

variable [Nonempty X]

lemma bid_retag [PresentationLaws] (b' : Bin p.gen.portLayout q.gen.portLayout) (s : ℝ) (o : Wheel) :
    |bid p q b s o - bid p q b' s o| ≤
      4 * (2 * max b.dst.rad b'.dst.rad + o.t) :=
  PresentationLaws.fees.opening o (paid p _ _) (paid (q.shift (-s)) _ _) (tag b) (tag b')

lemma vol_paid (o : Wheel) :
    o.vol (paid p o.fire o.t) = o.vol p.gen + p.pay := by
  classical
  let c := cash o.fire (p.pay / o.t)
  rw [show paid p o.fire o.t =
        p.gen.push (c • 1) (.csmul_one (cash_ne _ _)) from
          GHZ.gen_ext rfl (heq_of_eq (by
            change c • p.gen.mat = (c • 1) * p.gen.mat
            rw [smul_mul, Matrix.one_mul])),
    o.vol_push, det_smul, det_one, mul_one, map_pow, Real.log_pow,
    show o.v c = Real.exp _ from v_cash .., Real.log_exp]
  have ht := o.t_pos
  field_simp

end

variable [Hot] {ι : Type} [PresentationLaws]

lemma briq_vol (C : PriceSystem ι) {X : Reg ι}
    (g : BoundedGenerator C.mood X.bulk X) :
    vol (g.scroll.lat C) = trim C.ultra (fun i => (C.wheel i).vol (g.gen i)) := by
  rw [PresentationLaws.law.on_briq]
  exact congrArg _ (funext fun i => (Wheel.vol_eq ..).symm)

namespace Track

variable (C : PriceSystem ι) {X : Safe C.mood}

@[implicit_reducible]
def paidBriq (h : C.K = ⊤) (x : Track X) : BoundedGenerator C.mood X.bulk X where
  gen i := paid (x.tile i) C.fire (C.t i)
  dim := x.briq.dim
  rad := x.rad_eps
  sites := x.sites
  field _ := by rw [h]; exact InMat.top

omit [PresentationLaws] in
lemma paidBriq_lat (h : C.K = ⊤) (x : Track X) :
    (x.paidBriq C h).scroll.lat C = x.lat C := by
  rw [← shift_zero (x.lat C)]
  apply lat_loadAt C x _ (fun i => cash C.fire ((x.tile i).pay / C.t i))
    (fun _ => cash_ne _ _) (by rw [h]; intro; trivial)
  · simp [show C.v = C.fire.v from rfl,v_cash,mul_div_cancel₀ _ (C.t_pos _).ne']
  · exact .of_forall fun _ => rfl

end Track

variable (C : PriceSystem ι)

private def Marks (C : PriceSystem ι) {X : Safe C.mood} {x y : Track X} (b : Booth x y) : Prop :=
  vol (x.lat C) = trim C.ultra (fun i => (C.wheel i).vol (x.tile i).gen + (x.tile i).pay) ∧
  ∀ (s : ι → ℝ) r, Tendsto s C.U (𝓝 r) →
    vol (x.lat C ⊔ shift (y.lat C) (-r)) =
      trim C.ultra (fun i => b.quoteAt i (C.wheel i) (s i))

private lemma marks_top (h : C.K = ⊤) {X : Safe C.mood} {x y : Track X}
    (b : Booth x y) : Marks C b := by
  constructor
  · rw [← x.paidBriq_lat C h, briq_vol]
    exact congrArg _ (funext fun _ => vol_paid ..)
  · intro s r hs
    let y' := y.shift (fun i => -s i)
    rw [← y.lat_shift C hs.neg,
      ← x.paidBriq_lat C h, ← y'.paidBriq_lat C h]
    let tags : (x.paidBriq C h).Tags (y'.paidBriq C h) := fun i => tag (b.bin i)
    have ht : PairFits C.mood tags :=
      ⟨b.rad.of_le fun i =>
        div_le_div_of_nonneg_left (PortLayout.rad_nonneg _) (C.step_pos i) (C.step_le i),
      b.sites⟩
    rw [← PresentationLaws.law.on_opening C _ _ tags ht]
    exact briq_vol C _

section frost
variable [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.HasFullValueGroup] {e : ChargeScale ι} {k : DenseValueField} {s : ι → Side} {p : ∀ i, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice ℂ (e.t i)} {X : Safe (e.frost k)}

private abbrev expand (x : Track X) : Track (X.toReg.safe (e.frost .full)) :=
  ⟨x.tile,x.rad,x.sites,fun _ => InMat.top⟩

omit [PresentationLaws] in
private lemma expand_lat (x : Track X) :
    x.lat (.frost e k s p) = (expand x).lat (.frost e .full s p) := by
  let g : BoundedGenerator (e.frost .full) X.bulk X :=
    { x.briq with field := fun _ => InMat.top }
  change g.scroll.lat (.frost e .full s p) = _
  rw [← shift_zero ((expand x).lat (.frost e .full s p))]
  exact Track.lat_loadAt (.frost e .full s p) (expand x) g.scroll x.mark (fun _ => ValuationType.blot_ne _ _)
    (fun _ => trivial)
    ((e.frost k).blot_tendsto (fun i => (x.tile i).pay)) (.of_forall fun _ => rfl)

end frost

private lemma marks {X : Safe C.mood} {x y : Track X}
    (b : Booth x y) : Marks C b := by
  cases C using PriceSystem.split with
  | arch => exact marks_top _ rfl b
  | frost e k s p =>
    rw [Marks, expand_lat x, expand_lat y]
    exact marks_top (.frost e .full s p) rfl (x := expand x) (y := expand y)
      ⟨b.bin,b.rad,b.sites⟩

variable {X : Safe C.mood} {x y : Track X}

lemma Track.vol_lat (x : Track X) :
    vol (x.lat C) = trim C.ultra (fun i => (C.wheel i).vol (x.tile i).gen + (x.tile i).pay) :=
  (marks C (Booth.zero x x)).1

lemma Booth.vol_bid (b : Booth x y) {s : ι → ℝ} {r : ℝ} (h : Tendsto s C.U (𝓝 r)) :
    vol (x.lat C ⊔ shift (y.lat C) (-r)) =
      trim C.ultra (fun i => b.quoteAt i (C.wheel i) (s i)) :=
  (marks C b).2 _ _ h

lemma Booth.call_bid (b : Booth x y) {s : ι → ℝ} {r : ℝ} (h : Tendsto s C.U (𝓝 r))
    (hx : vol (x.lat C) = 0) :
    call (x.lat C) (y.lat C) r =
      trim C.ultra (fun i => b.quoteAt i (C.wheel i) (s i)) := by
  rw [call, ← gap_shift _ _ (-r), shift_shift, add_neg_cancel, shift_zero,
    gap, hx, sub_zero, sup_comm]
  exact b.vol_bid C h

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
