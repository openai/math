module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Cert
public import OAI.NumberTheory.Langlands.Sq.SqArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-! # A raw tape by an interval of sections -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

namespace Cert

variable {k : Kit l m}
variable {X Y : m.H.Bundle}
variable (q : Cert k X)

/-- Section with endpoints still attached. -/
def sec (w) (x : X.Cut) : (q.C.tensor (t.T w)).Cut :=
  (jetSource l).sections m.sample w q.C (q.pre x)


/-- Raw tape at w. -/
def paper (w : ℝ) : R.Bundle :=
  (SSQ.interval (q.C.tensor (t.T w)) (q.sec w ⊥) (q.sec w ⊤)).1

def roll (w) : SSQ (q.C.tensor (t.T w)) (q.paper w) :=
  (SSQ.interval _ (q.sec w ⊥) (q.sec w ⊤)).2

/-- View of a cut on the raw tape. -/
def view (w) (x : X.Cut) : (q.paper w).Cut :=
  (q.roll w).gen.push (q.sec w x)

variable {w : ℝ}

lemma clear_sec (hw : 0 ≤ w) (x) : (q.C.tensor (t.T w)).Clear (q.sec w x) :=
  k.sections.clear_sections hw (q.core x)

lemma sec_mono (hw : 0 ≤ w) : Monotone (q.sec w) :=
  fun x y h => k.sections.sections_mono hw (q.core x) (q.core y) (q.pre_mono h)

lemma sec_inf (hw : 0 ≤ w) (x y) : q.sec w (x ⊓ y) = q.sec w x ⊓ q.sec w y := by
  unfold sec
  rw [q.pre_inf, k.sections.sections_inf hw (q.core x) (q.core y)]

lemma rat_sec (hw : 0 ≤ w) (x) : (q.C.tensor (t.T w)).Rational (q.sec w x) :=
  Bundle.d_ne_bot.mp (by rw [q.clear_sec hw x]; simp)

lemma roll_lo (hw : 0 ≤ w) : (q.roll w).gen.lo = q.sec w ⊥ :=
  (SSQ.ends (q.rat_sec hw _) (q.rat_sec hw _) (q.sec_mono hw bot_le)).1

lemma roll_hi (hw : 0 ≤ w) : (q.roll w).gen.hi = q.sec w ⊤ :=
  (SSQ.ends (q.rat_sec hw _) (q.rat_sec hw _) (q.sec_mono hw bot_le)).2

lemma pull_view (hw : 0 ≤ w) (x) :
    (q.roll w).gen.pull (q.view w x) = q.sec w x :=
  (q.roll w).gen.pull_push_of_mem (by rw [q.roll_lo hw]; exact q.sec_mono hw bot_le)
    (by rw [q.roll_hi hw]; exact q.sec_mono hw le_top)

lemma view_inf (hw : 0 ≤ w) (x y) : q.view w (x ⊓ y) = q.view w x ⊓ q.view w y := by
  apply (q.roll w).gen.pull_injective
  rw [Sq.pull_inf, q.pull_view hw, q.pull_view hw, q.pull_view hw, q.sec_inf hw]

lemma view_top (hw : 0 ≤ w) : q.view w ⊤ = ⊤ := by
  rw [view, ← q.roll_hi hw, Sq.push_hi]

lemma view_bot (hw : 0 ≤ w) : q.view w ⊥ = ⊥ := by
  rw [view, ← q.roll_lo hw, Sq.push_lo]

lemma view_mono (hw : 0 ≤ w) : Monotone (q.view w) :=
  fun _ _ h => (q.roll w).gen.push_mono (q.sec_mono hw h)

lemma neutral_roll (hw : 0 ≤ w) : (q.C.tensor (t.T w)).Neutral :=
  q.neutral.tensor (k.tape.neutral hw)

lemma neutral_paper (hw : 0 ≤ w) : (q.paper w).Neutral :=
  (q.roll w).neutral (q.neutral_roll hw) (by rw [q.roll_lo hw]; exact q.clear_sec hw _)
    (by rw [q.roll_hi hw]; exact q.clear_sec hw _)

lemma clear_view (hw : 0 ≤ w) (x) : (q.paper w).Clear (q.view w x) := by
  rw [← (q.roll w).clear_pull (by rw [q.roll_lo hw]; exact q.clear_sec hw _), q.pull_view hw]
  exact q.clear_sec hw _

def paperMap (r : Cert k Y) (a : Mor q.wire r.wire) (w : ℝ) :
    Mor (q.paper w).obj (r.paper w).obj :=
  (q.roll w).obj.send (r.roll w).obj (R.nObj.map a ▷ₐ (t.T w).obj)

variable {q} {r : Cert k Y} {a : Mor q.wire r.wire} {b : Mor X.obj Y.obj}

namespace Square

lemma sec_pull (h : q.Square r a b) (hw : 0 ≤ w) (y) :
    q.sec w ((X.map Y b).pull y) =
      (((q.C.tensor (t.T w)).map (r.C.tensor (t.T w))
        (R.nObj.map a ▷ₐ (t.T w).obj)).pull (r.sec w y)) ⊓ q.sec w ⊤ := by
  unfold sec
  rw [Bundle.map_tensor, Bundle.map_aid]
  have e : q.pre ((X.map Y b).pull y) =
      (q.C.map r.C (R.nObj.map a)).pull (r.pre y) ⊓ q.pre ⊤ := by
    rw [← q.here_pull, ← r.here_pull, ← q.here_hi, (down m).exactG.sub_pull]
    erw [← (down m).bundle_map, h.here.gen.pull_pull]
  have j := k.sections.sections_pull hw (r.core y) q.neutral (q.C.integral_map r.C (R.nObj.map a))
  rw [← j, e]
  refine k.sections.sections_inf hw ?_ (q.core _)
  unfold pre
  erw [← (down m).cut_pull a]
  exact k.hor.core _

lemma sec_push_le (h : q.Square r a b) (hw : 0 ≤ w) {x y}
    (e : (X.map Y b).push x ≤ y) :
    ((q.C.tensor (t.T w)).map (r.C.tensor (t.T w))
      (R.nObj.map a ▷ₐ (t.T w).obj)).push (q.sec w x) ≤ r.sec w y := by
  have p := q.sec_mono hw (Mor.push_le_iff.mp e)
  rw [h.sec_pull hw] at p
  exact Mor.push_le_iff.mpr (p.trans inf_le_left)

lemma paper (h : q.Square r a b) (hw : 0 ≤ w) :
    (q.roll w).obj.Square (r.roll w).obj
      (R.nObj.map a ▷ₐ (t.T w).obj) (q.paperMap r a w) := by
  apply Sq.square_send
  apply Sq.Carries.obj
  constructor
  · rw [q.roll_lo hw, r.roll_lo hw]
    exact h.sec_push_le hw (by rw [Mor.push_bot])
  · rw [q.roll_hi hw, r.roll_hi hw]
    exact h.sec_push_le hw le_top

lemma view_pull (h : q.Square r a b) (hw : 0 ≤ w) (y : Y.Cut) :
    ((q.paper w).map (r.paper w) (q.paperMap r a w)).pull (r.view w y) =
      q.view w ((X.map Y b).pull y) := by
  apply (q.roll w).gen.pull_injective
  rw [(h.paper hw).gen.pull_pull, r.pull_view hw, q.pull_view hw, q.roll_hi hw, h.sec_pull hw]

end Square
end Cert
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
