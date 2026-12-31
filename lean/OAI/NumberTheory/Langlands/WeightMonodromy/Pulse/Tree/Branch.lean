module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree.Plan
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree.Node.Air
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Waterfall.Tactic

/-!
# Internal nodes: cascade

Greatly increasing precision at scale k with width still tight.
Chain length m ≃ √k; recurse to order m on the drive band (with
cost scaled up by m, as expected from the change in upper edge).
Budget the small discrepancies, using the ≃ 1/√m improvement in
slack.
-/

section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree

open NumberField MT Chain
open Real hiding Angle

namespace Node

variable {W : Web} {K : GField} {p : Plan W K}
variable (t : Node p)

def m := ⌈t.root⌉₊

abbrev child : Node p where
  k := t.m
  J := t.band t.m
  s := t.top t.m
  H := t.farm.fuel t.m

abbrev q := t.child.root

def Tall : Prop := t.Valid ∧ W.R^256 < t.k

def RootDeck : Prop :=
  Sky W ∧ W.R^64 ≤ t.q ∧
  (t.m:ℝ) = t.q^2 ∧
  t.root ∈ Set.Icc ((t.m:ℝ)-1) t.m

def BranchDeck : Prop :=
  t.RootDeck ∧
  t.Body (W.R^20000 * (t.m:ℝ)^2 * p.M^2) ∧
  log t.k ≤ t.q / W.R^16 ∧
  t.Air t.m

namespace Tall

variable {t} (h : Tall t)
include h

lemma splitScale : t.RootDeck := by
  have hr : W.R^128 ≤ t.root :=
    Real.le_sqrt_of_sq_le (by waterfall [h.1.ok.ample.sky, h.2])
  have hm : t.root ≤ (t.m:ℝ) := Nat.le_ceil _
  have hmr : (t.m:ℝ) - 1 ≤ t.root :=
    sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (sqrt_nonneg _)).le
  refine ⟨h.1.ok.ample.sky, ?_, t.child.k_eq, hmr, hm⟩
  exact Real.le_sqrt_of_sq_le (by waterfall [h.1.ok.ample.sky, hr, hm])

lemma sqlog : log t.k ≤ t.q / W.R^16 := by
  have hp : 0 < t.q ∧ 0 < W.R ∧ 0 < (t.k:ℝ) ∧ (t.k:ℝ) ≤ t.q^4 := by
    waterfall [h.splitScale, t.k_eq]
  obtain ⟨hq, hR, hk, hkq⟩ := hp
  have h1 := Real.log_le_log hk hkq
  rw [Real.log_pow] at h1
  have h2 : log t.q ≤ t.q / W.R^20 + 20*log W.R := by
    rw [← sub_le_iff_le_add]
    have pw : log (W.R^20) = 20 * log W.R := by rw [Real.log_pow]; norm_num
    rw [← pw, ← Real.log_div hq.ne' (pow_pos hR _).ne']
    exact log_le_self (div_nonneg hq.le (pow_nonneg hR.le _))
  waterfall [h.splitScale, h2, h1]

lemma smaller : t.m < t.k := by waterfall [h.splitScale, t.k_eq]
lemma runs : t.Runs t.m := by waterfall [h.splitScale, t.k_eq]

lemma data : t.BranchDeck := by
  refine ⟨h.splitScale, h.1.body ?_, h.sqlog, h.1.air h.runs⟩
  waterfall [h.splitScale, t.k_eq, h.1.ok.pieces] unfold [X]

lemma descend : t.child.Valid := by
  refine ⟨h.1.ok, ?_, (h.1.band h.runs).widen ?_ ?_, ?_, ?_⟩
  all_goals waterfall [h.data] unfold [Farm.fuel, feed, blur, Template.drift]

end Tall

abbrev half := Half t.J t.k t.H

abbrev margin := K.d*t.H*t.q^3 / 8

namespace Tall

variable {t} (h : Tall t)
include h

lemma scale_half :
    (t.m+1:ℝ)*t.child.half ≤ t.half + t.margin := by
  waterfall [h.data] unfold [Half, Farm.fuel, feed]

lemma scale_charge :
    (t.m+1:ℝ)*t.child.charge ≤ t.charge + t.margin := by
  waterfall [h.data]

lemma scale_reserve :
    (t.m+1:ℝ)*t.child.reserve ≤ t.reserve - 4*t.margin := by
  waterfall [h.data] unfold [Farm.fuel, feed]

end Tall

abbrev rest := t.m * (p.width - p.rate + t.child.sl)
def tail := ⌈t.rest / W.L⌉₊
abbrev pad := t.farm.u + p.z + 2*W.L + 3
def extra := ⌈t.pad / W.L⌉₊

abbrev slab := t.child.width + 2*W.L + p.z + 1

namespace Tall

variable {t} (h : Tall t)
include h

lemma slots : t.BranchDeck ∧
    (t.child.prec:ℝ) ∈ Set.Icc (t.m*p.rate/W.L) (t.m*p.rate/W.L + 1) ∧
    (t.tail:ℝ) ∈ Set.Icc (t.rest/W.L) (t.rest/W.L + 1) ∧
    (t.extra:ℝ) ∈ Set.Icc (t.pad/W.L) (t.pad/W.L + 1) := by
  refine ⟨h.data, h.descend.prec,
    ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one ?_).le⟩,
    ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one ?_).le⟩⟩
  all_goals waterfall [h.data]

lemma width :
    t.farm.span t.m t.slab ≤ t.width := by
  waterfall [h.data] unfold [Farm.span, Farm.width, castWidth]

lemma precision :
    t.prec ≤ (t.m+1)*t.child.prec := by
  waterfall [h.slots, h.1.prec]

lemma fee :
    (t.m+1:ℝ)*bill W K t.child.H t.extra ≤ t.margin := by
  have hc : chi W.δ t.child.H ≤ 10*t.H := by
    waterfall [h.data] unfold [chi, Farm.fuel, feed]
  waterfall [h.slots, hc] unfold [bill]

omit h in
private lemma total {a b c a' b' c' f x y z m l n v : ℝ}
    (hm : 0 ≤ m) (hl : 0 ≤ l)
    (ha : m*a' ≤ a + v)
    (hb : m*b' ≤ b + v)
    (hc : m*c' ≤ c - 4*v)
    (hf : m*f ≤ v)
    (hx : x ≤ n) (hy : y ≤ n) (hz : z ≤ n)
    (hv : m*((l+2)*n) ≤ v) :
    m*(a'+(b'+c') + f + x + l*y + z) ≤ a+(b+c) := by
  linear_combination ha + hb + hc + hf + m*hx + m*l*hy + m*hz + hv

lemma loss :
    (t.m+1:ℝ)*
      (scanCost t.X W K t.H t.child.H t.child.prec t.tail t.extra
        (t.child.half + t.child.budget) + t.farm.cost t.m)
      ≤ t.half + t.budget := by
  refine total (by positivity) (Nat.cast_nonneg _) h.scale_half
    h.scale_charge h.scale_reserve h.fee (h.1.tiny ?_ ?_) h.1.layer (h.1.cost h.runs) ?_
  · waterfall [h.data] unfold [Farm.fuel, feed]
  · waterfall [h.slots]
  · waterfall [h.slots]

lemma serve [FineWeb W] (farm : Farm.API) (child : t.child.Served) : t.Served := by
  have kit := farm _ h.1.openFarm
  have crew := h.1.crew h.runs (w := t.slab) (by waterfall [h.data])
  have size : t.k ≤ t.m*t.m := by waterfall [h.data]
  have src := Segment.weaken child
    (show t.child.width ≤ t.slab + t.farm.u by waterfall [h.data]) le_rfl
  have digit := h.1.digit.weaken
    (show p.z ≤ t.tail * W.L + p.z by waterfall [h.data])
  have seg := kit.cascade (e := t.extra) crew size src digit (h.1.reps t.tail)
    (by waterfall [h.slots]) (by waterfall [h.slots])
  exact (seg.weaken h.width h.loss).back h.1.temp_pos.le (Nat.zero_le _) h.precision

end Tall
end Node

public theorem grow (farm : Farm.API) : Grow := by
  intro W K _ p seeds t h
  induction hk : t.k using Nat.strong_induction_on generalizing t with
  | h n ih =>
    rcases le_or_gt (t.k:ℝ) (W.R^256) with hs|hs
    · exact seeds t h hs
    · have tall : t.Tall := ⟨h, hs⟩
      exact tall.serve farm (ih t.m (hk ▸ tall.smaller) _ tall.descend rfl)

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Tree
