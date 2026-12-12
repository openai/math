module

public import OAI.NumberTheory.Transcendence.Schanuel.Return.Orbits
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Recurrence

/-!
# The return projection

Project onto simultaneous metric fixed points in a normal class. For a
pair of independent registers, the projection splits into two components.
The projection laws apply both at full width and on the high digits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open Growth LimitState Register MovingFlags
open scoped Alphabet

variable {ι : Type}

/-- Script class using only wide leaf rotations. -/
def Modest (M : DigitScale ι) (s : RotationTree ι GaussianGL → Prop) : Prop :=
  ∀ p, s p → p.Limited (BoundedGaussianGL M)

variable [StateSpace.Facts]

section defs
variable {B : ScaledFamily ι} {n : ι → ℕ} {α : Type} [Finite α]
variable (s : RotationTree ι GaussianGL → Prop)

/-- Seat for a return projector. -/
structure Seat (r : Register B n (α ⊕ α)) : Prop where
  band : Band 0 1 r
  fast : MetricFixed s r

def press (r x : Register B n (α ⊕ α)) : Register B n (α ⊕ α) :=
  LimitState.project (fun p : {p // s p} => paint p.val) r x

def fit (r : Register B n (α ⊕ α)) (x y : Register B n α) : Register B n α × Register B n α := by
  classical
  exact if h : ∃ z : Register B n α × Register B n α, pair z.1 z.2 = press s r (pair x y)
    then h.choose else (x, y)

end defs

section
variable {B : ScaledFamily ι} {n : ι → ℕ} {α : Type} [Finite α]
variable (s : RotationTree ι GaussianGL → Prop)

/-- Actual (order) fixed point. -/
def Firm (x : Register B n (α ⊕ α)) : Prop :=
  ∀ p, s p → paint p x = x

theorem firm_anchor (t : ℝ) : Firm s (anchor B (fun i => ComplexDigits (n i) (α ⊕ α)) t) :=
  fun p _ => paint_anchor p t

theorem Firm.fast {s : RotationTree ι GaussianGL → Prop} {x : Register B n (α ⊕ α)} (hx : Firm s x) :
    MetricFixed s x := by
  intro p hp
  rw [hx p hp, ← LimitState.sq_rep]
  simp [StateFamily.sq]

theorem fast_anchor (t : ℝ) : MetricFixed s (anchor B (fun i => ComplexDigits (n i) (α ⊕ α)) t) :=
  (firm_anchor s t).fast

theorem seat_hot : Seat s (anchor B (fun i => ComplexDigits (n i) (α ⊕ α)) 1) :=
  ⟨⟨zero_le_one, anchor_mono zero_le_one, le_rfl⟩, fast_anchor _ _⟩

variable {s} {x y : Register B n (α ⊕ α)}

theorem Firm.shift (hx : Firm s x) (t : ℝ) : Firm s (x.shift t) := by
  intro p hp; rw [paint_shift, hx p hp]

theorem Firm.inf (hx : Firm s x) (hy : Firm s y) : Firm s (x ⊓ y) :=
  fun p hp => LimitState.eq_of_length_le
    (le_inf (((paint_mono p) inf_le_left).trans_eq (hx p hp))
      (((paint_mono p) inf_le_right).trans_eq (hy p hp))) (length_paint ..).ge

theorem Firm.sup (hx : Firm s x) (hy : Firm s y) : Firm s (x ⊔ y) :=
  fun p hp => (LimitState.eq_of_length_le
    (sup_le ((hx p hp).ge.trans ((paint_mono p) le_sup_left))
      ((hy p hp).ge.trans ((paint_mono p) le_sup_right))) (length_paint ..).le).symm

theorem Firm.lowBits {m : ι → ℕ} (hx : Firm s x) (h : m ≤ n) : Firm s (lowBits m x) :=
  fun p hp => lowBits_fixed p h (hx p hp)

theorem Firm.highBits {m : ι → ℕ} (hx : Firm s x) (h : m ≤ n) : Firm s (highBits m x) :=
  fun p hp => highBits_fixed p h (hx p hp)

end

theorem modest_eligible (M : DigitScale ι) (m : ι → ℕ) (seed : FullRegister M (Unit ⊕ Unit)) :
    Modest M (Eligible M m seed) :=
  fun _ h => h.wide

variable (M : DigitScale ι) (s : RotationTree ι GaussianGL → Prop)
variable (n : ι → ℕ) (α : Type) [Finite α]
local notation "X" => Register M.toScaledFamily n (α ⊕ α)
local notation "Y" => Register M.toScaledFamily n α

/-- Return projector laws at any bus width. -/
structure ProjectionLaws : Prop where
  here_press {r x : X} : Seat s r → Here r x → Here r (press s r x)
  fast_press {r x : X} : Seat s r → Here r x → MetricFixed s (press s r x)
  press_fast {r x : X} : Seat s r → Here r x → MetricFixed s x → press s r x = x
  D_press {r x y : X} : Seat s r → Here r x → Here r y →
    D (press s r x) (press s r y) ≤ D x y

  /-- Any closed, convex, jointly invariant relation is stable under projection. -/
  press_rel {r x y : X} (R : X → X → Prop)
    (hr : Seat s r) (hx : Here r x) (hy : Here r y)
    (hlim : ∀ {u v a b}, (∀ k : ℕ, R (u k) (v k)) → SqLim u a → SqLim v b → R a b)
    (hgeo : ∀ {a b c d}, R a b → R c d → ∀ t, R (geo a c t) (geo b d t))
    (hpaint : ∀ p, s p → ∀ {a b}, R a b → R (paint p a) (paint p b)) :
    R x y → R (press s r x) (press s r y)

  /-- High-bit kernel comparison. -/
  highBits_press {r x : X} {m : ι → ℕ} {r' : Register M.toScaledFamily m (α ⊕ α)}
    (h : m ≤ n) (hr : Seat s r) (hr' : Seat s r')
    (hn : Normal r' (highBits m r)) (hx : Here r x) :
    highBits m (press s r x) ≤ press s r' (highBits m x)

  /-- In the hot normal class, metric-fixed implies actually fixed. -/
  firm_hot {x : X} : Here (anchor _ _ 1) x → MetricFixed s x → Firm s x

  /-- High-bit restriction is fast if already fast below it. -/
  firm_highBits {x : X} {m : ι → ℕ} {z : Register M.toScaledFamily m (α ⊕ α)}
    (h : m ≤ n) (hx : MetricFixed s x) (hz : MetricFixed s z)
    (hn : Here (anchor _ _ 1) z) (hb : Band 0 1 x)
    (hle : z ≤ highBits m x) : Firm s (highBits m x)

  /-- The projection splits in a class based at a product. -/
  pair_fit {r : X} {x y : Y} (hs : Charged s) (hr : Seat s r)
    (he : ∃ a b : Y, pair a b = r) (hx : Here r (pair x y)) :
    pair (fit s r x y).1 (fit s r x y).2 = press s r (pair x y)

  fast_reindex {β : Type} [Finite β] {x : X} (hx : MetricFixed s x) (e : α ≃ β) :
    MetricFixed s (reindex (e.sumCongr e) x)

  fast_braid {β : Type} [Finite β] {x : X} {y : Register M.toScaledFamily n (β ⊕ β)}
    (hx : MetricFixed s x) (hy : MetricFixed s y) : MetricFixed s (braid x y)

  /-- Pairwise-horizontal product. -/
  fast_pair {β : Type} [Finite β] {x x' : Y} {y y' : Register M.toScaledFamily n β}
    (hx : MetricFixed s (pair x x')) (hy : MetricFixed s (pair y y')) :
    MetricFixed s (pair (pair x y) (pair x' y'))

/-- Further laws for full-width plates. -/
structure Stage (α : Type) [Fintype α] [DecidableEq α] : Prop where
  /-- Horizontal small GL (same in both dimer components). -/
  fast_push {x y : FullRegister M α} {g h : Matrix α α (UltraGerm M.U ℂ)} :
    Modest M s → M.SmallGL g h →
    FullRegister.Padded x → FullRegister.Padded y → MetricFixed s (pair x y) →
      MetricFixed s (pair (push g x) (push g y))

  /-- Horizontal wide GL. -/
  fast_turn {x y : FullRegister M α} {g h : Matrix α α (UltraGerm M.U ℂ)} :
    Modest M s → M.WideGL g h →
    FullRegister.Padded x → FullRegister.Padded y → MetricFixed s (pair x y) →
      MetricFixed s (pair (FullRegister.turn g x) (FullRegister.turn g y))

/-- Assembly node for the return projector. -/
class Facts : Prop where
  projectionLaws [StateSpace.Facts] {ι : Type} (M : DigitScale ι) {s n α} [Finite α] : ProjectionLaws M s n α
  stage [StateSpace.Facts] {ι : Type} (M : DigitScale ι) {s α} [Fintype α] [DecidableEq α] : Stage M s α

export Facts (projectionLaws stage)

variable [Facts]
variable {s n α}

/-- Projector form of relation preservation, for a single predicate. -/
theorem press_prop (P : X → Prop) {r x : X}
    (hr : Seat s r) (hx : Here r x)
    (hlim : ∀ {u a}, (∀ k : ℕ, P (u k)) → SqLim u a → P a)
    (hgeo : ∀ {a b}, P a → P b → ∀ t, P (geo a b t))
    (hpaint : ∀ p, s p → ∀ {a}, P a → P (paint p a)) :
    P x → P (press s r x) :=
  (projectionLaws M).press_rel (fun x _ => P x) hr hx hx (fun h hx _ => hlim h hx)
    (fun hx hy => hgeo hx hy) (fun p hp => fun hx => hpaint p hp hx)

theorem press_eq_iff {r x : X} (hr : Seat s r) (hx : Here r x) :
    press s r x = x ↔ MetricFixed s x :=
  ⟨fun h => h ▸ (projectionLaws M).fast_press hr hx,
    (projectionLaws M).press_fast hr hx⟩

theorem press_mono {r x y : X} (hr : Seat s r) (hx : Here r x)
    (hy : Here r y) (h : x ≤ y) :
    press s r x ≤ press s r y :=
  LimitState.le_def.mpr (le_antisymm (((projectionLaws M).D_press hr hx hy).trans_eq (LimitState.le_def.mp h))
    (LimitState.D_nonneg ..))

theorem press_idem {r x : X} (hr : Seat s r) (hx : Here r x) :
    press s r (press s r x) = press s r x :=
  (projectionLaws M).press_fast hr ((projectionLaws M).here_press hr hx) ((projectionLaws M).fast_press hr hx)

end OAI.NumberTheory.Transcendence.Schanuel.Return
