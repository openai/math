/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Port
public import OAI.NumberTheory.RankCircuits.Rectangle.Permit

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

/-- Legal assignment of modes at all primes (values at omitted
primes usually immaterial). -/
structure Swatch where
  atP : HPrime → Mode
  legal : Legal atP := by legal

namespace Swatch

instance : CoeFun Swatch (fun _ => HPrime → Mode) := ⟨atP⟩

abbrev spaceOf (α : Type*) {S} [Law α S] := S
instance : Law Swatch (spaceOf (HPrime → Mode)) :=
  Law.pull atP
instance : AllLegal Swatch := ⟨fun M => M.legal⟩

@[legal] theorem legal_atP : Legal atP := legal_fun (fun _ _ h => h)
@[legal] theorem legal_mk : Legal @mk := by
  legal_intro I f h g k
  exact h

@[ext] theorem ext (M N : Swatch) (h : ∀ p, M p = N p) : M = N := by
  cases M; cases N
  simp; exact funext h

def const (m : Mode) : Swatch := { atP := fun _ => m }

open Classical in
def twist (M : Swatch) (p : HPrime) (e : ℤˢ) : Swatch :=
  { atP := fun q => if q = p then (M q).twist e else M q }

abbrev canon := const .canon
abbrev sep := const .sep
abbrev ratio := const .ratio

@[legal] theorem legal_const : Legal const := by unfold const; legal
@[legal] theorem legal_twist : Legal twist := by unfold twist; legal

@[simp] theorem const_at (m : Mode) (p : HPrime) : const m p = m := rfl
@[simp] theorem canon_at (p : HPrime) : canon p = .canon := rfl
@[simp] theorem sep_at (p : HPrime) : sep p = .sep := rfl
@[simp] theorem ratio_at (p : HPrime) : ratio p = .ratio := rfl

variable (M : Swatch)

open Classical in
theorem twist_at (p e q) :
    M.twist p e q = if q = p then (M q).twist e else M q := rfl

@[simp] theorem twist_at_self (p e) : M.twist p e p = (M p).twist e := by simp [twist_at]
theorem twist_at_ne {p q} (h : q ≠ p) (e) : M.twist p e q = M q := by simp [twist_at,h]

@[simp] theorem twist_zero (p) : M.twist p 0 = M := by ext; simp [twist_at]
theorem twist_add (p e f) : M.twist p (e+f) = (M.twist p e).twist p f := by
  ext q; simp only [twist_at]; split
  · exact Mode.twist_add ..
  · rfl

end Swatch

namespace Station
open Params Chassis Sheets Plates Trial Factory

/-- Valid at all retained primes. -/
def Worn (z : Station) (M : Swatch) : Prop := ∀ p, z.Has p → z.Valid (M p)

variable {z : Station} {M N : Swatch}

theorem _root_.OAI.NumberTheory.RankCircuits.Square.Params.Valid.worn {m} (h : z.Valid m) : z.Worn (.const m) := fun _ _ => h

theorem worn_canon (z : Station) : z.Worn .canon := z.valid_canon.worn
theorem worn_sep (z : Station) : z.Worn .sep := z.valid_sep.worn
theorem worn_ratio (z : Station) : z.Worn .ratio := z.valid_ratio.worn

theorem Worn.twist (h : z.Worn M) (p : HPrime) {e} (he : z.d.Mod (z.load e)) :
    z.Worn (M.twist p e) := by
  intro q hq; rw [Swatch.twist_at]; split
  · exact (h q hq).twist he
  · exact h q hq


/-- Global subordination (not including validity). -/
def Under (z : Station) (s : Slot) (M N : Swatch) : Prop :=
  ∀ p, z.Has p → z.Sub s p (M p) (N p)

variable {s : Slot}

theorem under_refl (z : Station) (s : Slot) (M : Swatch) : z.Under s M M :=
  fun _ _ => z.sub_refl ..

theorem Under.trans (h : z.Under s M N) {O} (k : z.Under s N O) :
    z.Under s M O := fun p hp => (h p hp).trans (k p hp)

theorem Under.twist (h : z.Under s M N) (p e) :
    z.Under s (M.twist p e) (N.twist p e) := by
  intro q hq; rw [Swatch.twist_at,Swatch.twist_at]; split
  · exact (h q hq).twist e
  · exact h q hq

theorem under_sep (z : Station) (s : Slot) : z.Under s .canon .sep :=
  fun _ _ => z.sub_shape Mode.sep.shape_min (by simp) _ _

theorem under_ratio (z : Station) (s : Slot) : z.Under s .sep .ratio :=
  fun _ _ => z.sub_shape Mode.sep.shape_max (by simp) _ _

theorem common_upper (s : Slot) (hm : z.Worn M) (hn : z.Worn N) :
    ∃ O, z.Worn O ∧ z.Under s M O ∧ z.Under s N O := by
  refine ⟨{ atP := fun p => Mode.ratio.twist (min (M p).shift (N p).shift) }, ?_, ?_, ?_⟩
  · intro p hp
    apply z.valid_ratio.twist
    rcases min_choice (M p).shift (N p).shift with e|e
    · rw [e]; exact hm p hp
    · rw [e]; exact hn p hp
  · intro p _
    exact z.sub_shape (by simp; exact Mode.shape_max _) (by simp) _ _
  · intro p _
    exact z.sub_shape (by simp; exact Mode.shape_max _) (by simp) _ _

theorem common_lower (s : Slot) (hm : z.Worn M) (hn : z.Worn N) :
    ∃ O, z.Worn O ∧ z.Under s O M ∧ z.Under s O N := by
  refine ⟨{ atP := fun p => Mode.canon.twist (max (M p).shift (N p).shift) }, ?_, ?_, ?_⟩
  · intro p hp
    apply z.valid_canon.twist
    rcases max_choice (M p).shift (N p).shift with e|e
    · rw [e]; exact hm p hp
    · rw [e]; exact hn p hp
  · intro p _
    exact z.sub_shape (by simp; exact Mode.shape_min _) (by simp) _ _
  · intro p _
    exact z.sub_shape (by simp; exact Mode.shape_min _) (by simp) _ _

end Station
end OAI.NumberTheory.RankCircuits.Square
