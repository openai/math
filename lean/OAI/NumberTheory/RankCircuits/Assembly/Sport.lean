/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Relay
public import OAI.NumberTheory.RankCircuits.Assembly.Purse

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open ScaleSeq St SQ Collision Ballet
variable {ε : ℝˢ} (p : Pace ε) (d : Recipe) (q : Strip)
local notation "s" => q.slot ε
local notation "obj" => z.main.X (q.slot ε)
local notation "body" => z.torque.body (q.slot ε) 0

namespace Cab
variable (F : Cab z) (G : Gear z.rankR) (χ : Window.Color)

local notation "dp" => F.dance G d q ε

/-- Marker for a register on this strip. -/
def ghost (ε : ℝˢ) (i) := F.mark d q (d.number i) ε (q.slot ε)

def starting (ε : ℝˢ) (i) := F.ghost d q ε i • F.lamp (q.slot ε) G.ex
def resting (ε : ℝˢ) (i) := F.ghost d q ε i • F.lamp (q.slot ε) y₀

def ending (ε : ℝˢ) : d.Reg → (z.main.X (q.slot ε)).Flag
  | none => if d.rank then F.ghost d q ε none • F.move (q.slot ε) ε G.ex
    else F.starting d q G ε none
  | some j => F.starting d q G ε (some j)

/-- Tally for a stage. -/
def score (ε : ℝˢ) (i) (R T : (z.main.X (q.slot ε)).Flag) :=
  tally G ε (F.starting d q G ε i) (F.ending d q G ε i) R T

local notation "ref" => Cab.resting d q F ε
local notation "start" => Cab.starting d q F G ε
local notation "finish" => Cab.ending d q F G ε


def Entrance (R : d.Reg → (obj).Flag) :=
  ∀ i, (R i).Fits deskScale ∧ ((R i).nd (ref i)).val ≺ ε

def Exit (K : ℝ) (R T : d.Reg → (obj).Flag) :=
  (∀ i, (T i).Nudged (R i) (ε * std (d.radius q i)/12)) ∧
  (∀ j, ((T (some j)).nd (target d q F χ ε j)).val ≺ ε) ∧
  Capped (-(∑ i, F.score d q G ε i (R i) (T i))) (K * q.loss d)

include p

lemma ghost_unit (i) (y : HParam) {m} :
    (F.mark d q (no i) ε (s)).move (F.base ε y s) =
      (F.ghost d q ε i • F.lamp s y).scale ε⁻¹ m := by
  rw [F.base_eq p.eps,Iso.move_scale]
  cases i <;> rfl

lemma center_unit (i) {m} : (dp).center i = (ref i).scale ε⁻¹ m :=
  ghost_unit p d q F i y₀

lemma ante_unit (i) {m} : (dp).ante i = (start i).scale ε⁻¹ m :=
  ghost_unit p d q F i G.ex

lemma post_unit (i) {m} : (dp).post i = (finish i).scale ε⁻¹ m := by
  cases i with
  | some j => exact ante_unit p d q F G (some j)
  | none =>
    rw [Play.post,ending]
    split
    · change (F.mark d q 0 ε (s)).move ((F.stage ε G.ex (s)).run _) = _
      rw [F.run_scalar p.eps,Iso.move_scale]
      rfl
    · exact ante_unit p d q F G none

lemma change_eq (i) (R T : (obj).Flag) (m) :
    changeOne d q F G i (R.scale ε⁻¹ m) (T.scale ε⁻¹ m) =
      - F.score d q G ε i R T := by
  rw [changeOne,post_unit p d q F G i (m:=m),ante_unit p d q F G i (m:=m),
    unit_cost p,unit_cost p,score,tally,sub_div,neg_sub]

variable [Passage]

theorem exists_exit (K) (k : (dp).Perform (body) G.m K)
    (R : d.Reg → (obj).Flag) (r : Entrance d q F R) :
    ∃ T, Exit d q F G χ (K+overhead z) R T := by
  have m : z.main.G.Mod ε⁻¹ := by trop only [p]
  have n : z.main.G.Mod ε := by trop only [p]
  let S := fun i => (R i).scale ε⁻¹ m
  have h : Ready d q F G S := by
    intro i
    refine ⟨(r i).1.scale (by trop only [p]),?_⟩
    rw [center_unit p d q F G i (m:=m)]
    exact (close_scale p (by trop only) m).mpr (r i).2
  obtain ⟨B,b,g,c⟩ := perform_tw p d q F G χ K k S h
  let T := fun i => (B i).scale ε n
  have e' (i) : (T i).scale ε⁻¹ m = B i :=
    scale_cancel _ p.1 (inv_pos.mpr p.1) (inv_mul_cancel₀ p.1.ne')
  have er (i) : (S i).scale ε n = R i :=
    scale_cancel _ (inv_pos.mpr p.1) p.1 (mul_inv_cancel₀ p.1.ne')

  refine ⟨T,fun i => ?_,fun j => ?_,?_⟩
  · rw [← er i]
    refine ((b i).scale ε n).mono ?_
    rw [max_eq_left p.1.le,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (by standardize; push_cast; exact (budget_ok d q i).2) p.1.le
  · apply (close_scale p (by trop only) m).mp
    rw [e']
    exact g j
  · rw [← Finset.sum_neg_distrib]
    simp_rw [← change_eq p d q F G _ _ _ m,e']
    exact c
