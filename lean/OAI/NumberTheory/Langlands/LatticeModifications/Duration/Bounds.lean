module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Backstage
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.FlatAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Amount
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Balance
import OAI.NumberTheory.Langlands.LMS.Embedding
import OAI.Geometry.Langlands.RelativeDisplacement

/-!
# Estimate: rectangle prefix bounds at positive duration

No width restriction in the lower bound. Compare the upper bound
from `Duration.Redeem` when testing short enough prefixes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open Geometry.Langlands Probability.Langlands

open EN ArithmeticIntersections Arith Filter _root_.Topology

section

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] (f : Festival B T R) {p : Nat.Primes}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
  (r : Station I l y) (A : Badges) (U : UFrame I) (W : I → ℝ) (d : I → Badge → ℝ)

def FractionEstimate : Prop :=
  ∀ n, ∀ᶠ i in U.f, (∀ b ∈ A, 0 < d i b) →
    ∀ X, r.Allows A n i X →
    ∀ w, 0 < w → ∀ e,
    bid r A i (lowB r i) / r.quota ⊤ A i * (1 + total r A d i w / 2) ≤
      fraction f r A d i X w e ∧
    (w ≤ W i → (∀ b ∈ A, W i ≤ d i b) →
      fraction f r A d i X w e ≤ bid r A i (highB r W d i) / r.quota ⊤ A i)

variable [GenericKit.{0}] [SlopeTensor B.R] [(B.prime p).Central]
variable {f r A d} {e : EncoreSeat (B.prime p)} {i : I} {X : r.poses A i} {w m : ℝ}

lemma fraction_seat :
    fraction f r A d i X w e.s.e =
      gap (packet 0 (read f e (rectangle f r A d i X)) w) 0 /
        (r.quota ⊤ A i * w) := by
  rw [fraction, packet, ← e.s.emb.gap_map, e.s.emb.map_sup,
    e.s.emb.map_shift, e.s.emb.map_zero]
  rfl

lemma Rises.lower (hw : 0 < w) {a : ℝ}
    (h : Rises f e w (rectangle f r A d i X) m a) :
    m / r.quota ⊤ A i * (1 + a / 2) ≤ fraction f r A d i X w e.s.e := by
  rw [fraction_seat, div_mul_eq_mul_div, ← mul_div_mul_right _ _ hw.ne', gap_packet]
  refine div_le_div_of_nonneg_right ?_ (mul_pos (quota_pos ..) hw).le
  apply h.2.length hw (callSecants_callPayoff (integrable_displacement ..))
  rw [callPayoff_displacement]
  exact gap_nonneg ..

lemma Pays.upper [VelocityKit.{0}] [NeutralTensor B.R] (hw : 0 < w) {c fee}
    (h : Pays f e w (rectangle f r A d i X) c m fee) :
    fraction f r A d i X w e.s.e ≤ fee / r.quota ⊤ A i := by
  obtain ⟨y, -, hxy, hy, hc⟩ := h.2.2.2
  rw [fraction_seat, ← mul_div_mul_right fee _ hw.ne']
  refine div_le_div_of_nonneg_right ?_ (mul_pos (quota_pos ..) hw).le
  exact (gap_mono_left (packet_mono w hxy) _).trans
    ((packet_bounds hy hw.le le_rfl).2.trans (mul_le_mul_of_nonneg_right hc hw.le))

end

lemma room_below (c : ℝ) :
    ∀ᶠ m in comap Micro.M atTop, ∀ q : ℝ, |q| ≤ c → RoomBelow m q := by
  filter_upwards [margin (c+1)] with m h q hq a ha hb
  exact h _ ((abs_sub _ _).trans (add_le_add hq ((abs_of_nonneg ha).trans_le hb)))

variable {p : Nat.Primes}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
  (r : Station I l y) (A : Badges) {U : UFrame I}

-- One more unit of slack than eventual_margin.
lemma eventual_room (hr : r.Valid U A) :
    ∀ᶠ i in U.f, ∀ j : r.threads ⊤ A i,
      RoomBelow (r.micro i j.1) (r.pitch ⊤ A i j) := by
  suffices g : ∀ᶠ i in U.f, ∀ b : A, ∀ l, RoomBelow (r.micro i b)
      ((r.micro i b).fee ((r.s i).score b) l) from g.mono fun i hi j => hi j.1 _
  refine eventually_all.mpr fun b => ?_
  filter_upwards [(micro_lim _ _ hr b).eventually (room_below (|r.s0.score b| + 1)),
    (hr.s.score b b.2).abs.eventually (ge_mem_nhds (lt_add_one _))] with i g h l
  apply g
  cases l
  · exact h
  · rw [Micro.fee, abs_zero]; positivity

variable [HaveSys] [GenericKit.{0}]
  {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [Coherent B.R] [SlopeTensor B.R] [(B.prime p).Central]
  (f : Festival B T R)
  [f.lift.Sound] [BT.AptAPI.{0}] [VelocityKit.{0}] [NeutralTensor B.R] [Complete B.R]

theorem fractionEstimate (hr : r.Valid U A) (hd : f.Ready p)
    (play : PressureRoots.TautPlayback f r A U.f)
    (conv : ∀ e : EncoreSeat (B.prime p), (FB.system e.C).Convolution)
    (g : Encore (B.prime p))
    (W : I → ℝ) (d : I → Badge → ℝ) :
    FractionEstimate f r A U W d := by
  intro n
  filter_upwards [eventual_room _ _ hr, play n 64] with i margin plays
  intro ht X hX w hw e'
  rw [← g.agrees e']
  let e := g.seat e'
  have hx := plays X hX
  have hl : r.Loud (vox f e) ⊤ A i X := fun j => (hx j).2 e.s.e
  have hp := fun j => (hx j).1 _ (ht j.1 j.1.2).le
  exact ⟨(rises_rectangle f e r A (conv e) hd d i X hw ht hl
      (fun j => ⟨hp j, margin j⟩)).lower hw, fun hW hwt =>
    (pays_rectangle f e r A (conv e) hd d i X hw hW hwt hl
      (fun j => ⟨hp j, (margin j).main⟩)).upper hw⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
