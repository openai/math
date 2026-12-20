/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Dice.Game
public import OAI.NumberTheory.RankCircuits.SQ.Book.Thru

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Game

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} (a : Game k I)
variable [Soundness]

/-- Gate offered on each card, for each offset. -/
@[ext] structure Profile where
  gate : ∀ i, a.O i → a.b.Gate i
  ok : Legal gate
  best (i o) : (a.b.wheel i).Best (k.read (a.b.s i) (gate i o).1) (gate i o).2

def Tune (g : a.Profile) := ∀ i o, k.Paid (a.b.s i) (g.gate i o).1

instance : PartialOrder a.Profile := PartialOrder.lift Profile.gate (fun _ _ => Profile.ext)

@[implicit_reducible] def profLaw := Law.pull (Profile.gate (a := a))
attribute [instance] profLaw

instance : AllLegal a.Profile := ⟨fun g => g.ok⟩

@[legal] theorem legal_gate : Legal (Profile.gate (a := a)) := legal_fun fun _ _ h => h

@[legal] theorem legal_profile : Legal (Profile.mk (a := a)) := by
  legal_intro P g hg h _hh e _he
  exact hg

/-- State induced on a draw. -/
def state (g : a.Profile) (d : a.D) : a.b.State :=
  fun i => if a.active i d then g.gate i (a.pick i d) else ⊤

def masks (g : a.Profile) (d : a.D) := a.b.mask (a.state g d)

@[legal] theorem legal_state : Legal a.state := by unfold state; legal
@[legal] theorem legal_masks : Legal a.masks := by unfold masks; legal

theorem state_mono {f g} (le : f ≤ g) (d) : a.state f d ≤ a.state g d := by
  intro i; unfold state; split
  · exact le _ _
  · exact le_rfl

omit [Soundness] in
theorem apart_set (d) : a.b.Apart (a.set d) :=
  fun _ hi _ hj h => a.apart fun e =>
    h (a.unique ((a.mem_set ..).mp hi) ((a.mem_set ..).mp hj) e)

variable (g : a.Profile)

theorem state_off {i d} (h : ¬ a.active i d) : a.state g d i = ⊤ := ite_eq_right h

@[simp] theorem state_force (i o d) : a.state g (a.force i o d) i = g.gate i o := by
  simp [state]

theorem state_other {i j} (h : j ≠ i) (o d) :
    a.state g d j ≤ a.state g (a.force i o d) j := by
  by_cases e : a.active j (a.force i o d)
  · simp [state,e,a.active_of_force h e,a.pick_other h]
  rw [a.state_off g e]; exact le_top

theorem quiet (d) : a.b.Quiet (a.masks g d) := by
  intro i
  unfold masks Bank.mask state
  split
  · exact (g.best i _).still.mono (by trop)
  · exact a.b.quiet_top i

theorem tuned (h : a.Tune g) (d) : a.b.Tuned (a.state g d) := by
  intro i; unfold state; split
  · exact ⟨h _ _,g.best _ _⟩
  · exact sound_top _

theorem off_set (d) : a.b.Off (a.set d) (a.state g d) :=
  fun i hi => a.state_off g (by simpa using hi)

theorem support (d) : a.b.Support (a.set d) (a.masks g d) :=
  (a.off_set g d).support (a.apart_set d)

/-! ## Utility -/

def fee (Z : k.space.Sub) (i) (X : a.b.Gate i) := (k.scan (a.b.s i) Z).leak X.2

def tax (Z : k.space.Sub) (i) := a.mean i fun o => a.fee Z i (g.gate i o)

/-- Expected payoff. -/
def value (c : z.G.R) (Z : k.space.Sub) :=
  a.avg fun d => a.b.pay (a.masks g d) c Z

/-- Perturbed value. -/
def peak (c : z.G.R) (Z : k.space.Sub) :=
  a.avg fun d => a.b.flash (a.masks g d) c Z

omit [Soundness] in
@[legal] theorem legal_fee : Legal a.fee := by unfold fee; legal
@[legal] theorem legal_tax : Legal a.tax := by unfold tax; legal
@[legal] theorem legal_value : Legal a.value := by unfold value; legal
@[legal] theorem legal_peak : Legal a.peak := by unfold peak; legal

theorem mask_charge (d Z i) :
    a.b.charge (a.masks g d) Z i = a.fee Z i (a.state g d i) := rfl

omit [Soundness] in
@[simp] theorem fee_top (Z i) : a.fee Z i ⊤ = 0 := Sub.leak_top _

theorem charge_forced (P : a.D → k.space.Sub) (i) (l : Legal P := by legal) :
    a.avg (fun d => a.b.charge (a.masks g d) (P d) i) =
      a.p i * a.avg fun d => a.mean i fun o => a.fee (P (a.force i o d)) i (g.gate i o) := by
  rw [a.born i _ (fun d h => by rw [mask_charge,a.state_off g h,fee_top])]
  simp only [mask_charge,state_force]

omit [Soundness] in
@[simp] theorem avg_const (c) : a.avg (fun _ => c) = c := Trial.avg_const _ _

theorem pay_collect (c) (P : a.D → k.space.Sub) (l : Legal P := by legal) :
    a.avg (fun d => a.b.pay (a.masks g d) c (P d)) =
      a.avg (fun d => k.sky.d (P d) + c * (P d).dim) -
        ∑ i, a.p i * a.avg (fun d => a.mean i fun o =>
          a.fee (P (a.force i o d)) i (g.gate i o)) := by
  simp only [← a.charge_forced g P]
  focus_sum +swap
  exact fun _ => rfl

theorem formula (c Z) : a.value g c Z =
    k.sky.d Z + c * Z.dim - ∑ i, a.p i * a.tax g Z i := by
  rw [value,a.pay_collect g c (fun _ => Z)]
  simp [tax]

theorem peak_value (c Z) : a.peak g c Z =ₐ[k.T.v] a.value g c Z := by
  unfold peak value
  vfocus_sum; exact fun _ => a.b.flash_pay _ _ _

@[simp] theorem peak_bot (c) : a.peak g c ⊥ = 0 := by
  unfold peak; focus_sum; exact fun _ => Bank.flash_bot ..

@[simp] theorem value_bot (c) : a.value g c ⊥ = 0 := by
  unfold value; focus_sum; exact fun _ => Bank.pay_bot ..

/-- Optimizer at the required precision (among fixed global cuts). -/
structure Win (c : z.G.R) (Z : k.space.Sub) : Prop where
  fixed : k.Fixed Z
  bound (P) : k.Fixed P → a.value g c P ≤ₐ[k.T.v] a.value g c Z

theorem fee_le {P Q} (p : k.Fixed P) (q : k.Fixed Q) (i X) :
    a.fee P i X ≤ₐ[k.T.v] (a.fee Q i X + a.b.ν i * P.leak Q).val := by
  unfold fee
  xrtrop only [a.b.ν_bounds i, k.scan_leak (a.b.good i) p q,
    (k.scan (a.b.s i) P).leak_triangle (k.scan (a.b.s i) Q) X.2]

theorem tax_le {P Q} (p : k.Fixed P) (q : k.Fixed Q) (i) :
    a.tax g P i ≤ₐ[k.T.v] (a.tax g Q i + a.b.ν i * P.leak Q).val := by
  unfold tax; vfocus_sum
  exact fun _ => a.fee_le p q i _

section
omit [Soundness]

def price (i) := a.p i * a.b.ν i
def total := ∑ i, a.price i

@[legal] theorem legal_price : Legal a.price := legal_all _

theorem price_ok (i) : 0 < a.price i ∧ k.f.Mod (a.price i) := by
  unfold price; xrtrop only [a.prob i,a.b.ν_bounds i]

theorem total_ok : 0 ≤ a.total ∧ k.f.Mod a.total := by
  unfold total
  refine ⟨Finset.sum_nonneg (fun i _ => (a.price_ok i).1.le),?_⟩
  vfocus_sum; exact fun i => (a.price_ok i).2

end

variable {a g} {c : z.G.R} {Z : k.space.Sub}

/-- Sky regularity of an optimizer. -/
theorem Win.regular (h : a.Win g c Z) (sm : k.f.Mod c) :
    k.Regular (|c| + a.total).val Z := by
  have ok := a.total_ok
  refine a.b.regular h.fixed (by xrtrop) (by xrtrop) (fun P p => ?_)
  have le : (∑ i, a.p i * a.tax g P i).val ≤ₐ[k.T.v]
      ((∑ i, a.p i * a.tax g Z i) + a.total * P.leak Z).val := by
    unfold total; vfocus_sum
    intro i
    rw [price]
    xrtrop -triggers only [a.tax_le g p h.fixed i,a.prob i]
  have hv := h.bound P p
  rw [formula,formula] at hv
  xrtrop only [ok,le,hv,delta_formula Z P]

end OAI.NumberTheory.RankCircuits.SQ.Setup.Game
