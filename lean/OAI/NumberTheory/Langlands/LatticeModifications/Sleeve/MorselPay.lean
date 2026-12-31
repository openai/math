module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.WashTap
public import OAI.NumberTheory.Langlands.LatticeModifications.Keel.Pivot
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shades.Rates
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# The cost of a bumped horizontal credit
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open LongBridge Cuisine
variable {I : Type} {M : Machine I} [Serre.Available.{0}]

open Keel
open scoped Topology

variable {p q : Lamps M}
    {s : Station I} {w : Wash s.U p q}
    {x : Qty} {a : Batch M.N} [ShadeTools]

lemma Wash.low_fork_eq (g : (plank s.U q).ok (glow q a))
    (k : Reckoning s p x (Office.forms M a))
    {P Q R : Plate p} {P' Q' : Plate q}
    (mp : Shades.Matches w.S s P P') (mq : Shades.Matches w.S s Q Q')
    (op : OrdLE s x P R ∧ OrdLE s x R P)
    (oq : OrdLE s x Q R ∧ OrdLE s x R Q) :
    P'.salad s.U x a = Q'.salad s.U x a := by
  have scale : w.F.Scales 1 := w.down.scales _ _
  apply scale.faithful_one.sub_injective
  apply (light_sat s.U (films p)).faithful.sub_injective
  rw [← prints_salad g mp, ← prints_salad g mq,
    le_antisymm (ink_le k op.1) (ink_le k op.2),
    le_antisymm (ink_le k oq.1) (ink_le k oq.2)]

/-- Availability of unary horizontal credit. -/
structure Yarn (s : Station I) (w : Wash s.U p q) (J : UFrame ℕ) where
  K : ℚ → Bool → Plate p
  V : ℕ → ℚ → Bool → Plate p
  Q : ℚ → Bool → Plate q
  e : ℕ → ℚ
  κ : ℚ
  A : ℚ
  vol : Qty → ℝ
  agrees : Shades.Agrees w.S s (along s.F A K) (along s.F A Q)
  laminate : Laminate J s K V κ A e
  salad : Salad s q vol

namespace Yarn

variable {J : UFrame ℕ} (y : Yarn s w J)

abbrev live := XP.Live s.F y.A
abbrev peak (u : ℚ) := (y.Q u false).salad s.U
abbrev price (x : Qty) := (y.laminate.continuous x).choose

/-- Low correction cancels. -/
lemma difference
    (sw : Swarm s x a) (g : (plank s.U q).ok (glow q a))
    (k : Reckoning s p x (Office.forms M a))
    {u t} (l : y.live x u) (l' : y.live x t) :
    (len _).sb (y.peak u x a) - (len _).sb (y.peak t x a) =
      len _ (meal s.U q a) * ((y.price x u - y.price x t) / y.vol x) := by
  have pay u (h : y.live x u) :
      (len _).sb (y.peak u x a) - (len _).sb ((y.Q u true).salad s.U x a) =
        len _ (meal s.U q a) * (y.price x u / y.vol x) := by
    have le : OrdLE s x (y.Q u true) (y.Q u false) :=
      (y.agrees.sound.ordLE_iff (y.agrees.cuts ..) (y.agrees.cuts ..) _).mp
        (y.laminate.horizontal.low h)
    have q : (along s.F y.A y.Q).Quote s x u (y.price x u) :=
      (y.agrees.quote_iff ..).mp ((y.laminate.continuous x).choose_spec.2 _ h)
    rw [← y.salad.rate sw (P := y.Q u false) (Q := y.Q u true) q, Salad.len_defect,
      inf_eq_right.mpr (y.salad.order sw le)]
  have eq : (y.Q u true).salad s.U x a = (y.Q t true).salad s.U x a :=
    Wash.low_fork_eq g k (w := w) (y.agrees.cuts u true) (y.agrees.cuts t true)
      (y.laminate.low 0 l) (y.laminate.low 0 l')
  rw [sub_div,mul_sub,← pay u l, ← pay t l',eq]
  ring

/-- Uniform unary tolerance ratio; independent of usage. -/
def Cheap (x : Qty) (z d : ℚ) (R ε : ℝ) :=
  R * ((y.price x z - y.price x (z+d)) / y.vol x) ≤ ε

omit [ShadeTools] in
lemma cheap {d : ℕ → ℚ} (dd : Tendsto d J.f (𝓝 0))
    (x z R ε) (e : 0 < ε) : ∀ᶠ i in J.f, y.Cheap x z (d i) R ε := by
  have ct := (y.laminate.continuous x).choose_spec.1
  have h := (ct.tendsto (z+0)).comp (dd.const_add z)
  rw [add_zero] at h
  have k := ((h.const_sub (y.price x z)).div_const (y.vol x)).const_mul R
  apply k.eventually (ge_mem_nhds _)
  simpa [price]

/-- Using q-difference via an unblurring tape. -/
lemma wraps
    (sw : Swarm s x a) (ga : (plank s.U q).ok (glow q a))
    (k : Reckoning s p x (Office.forms M a))
    {b} (gb : (plank s.U q).ok (glow q b))
    (f : Tape M a b) (iso : (mealMap s.U q f).IsIso)
    {R c : ℝ} (cn : 0 ≤ c) (income : len _ (meal s.U q b) = c * R)
    {z d : ℚ} (zn : 0 ≤ z) (dp : 0 < d)
    (entry : ∀ u, Room d z u → y.live x u)
    {i : ℕ} (depth : y.e i ≤ d)
    {v : ℚ → Vault p}
    (bind : ∀ u, Room d z u → ∀ c,
      (wireMap s.U p f).push (ink s.U a (y.V i u c)) = (v u).cut s.U b c)
    {T : ℚ → Sb (meal s.U q b)}
    (inkT : ∀ u, Room d z u → T u = (mealMap s.U q f).push (y.peak u x a))
    {ε : ℝ} (price : y.Cheap x z d R ε) :
    ∃ S, w.Wraps gb v z d S T (ε*c) := by
  refine ⟨_,Wash.tapped f ga gb k (y.laminate.lock i x) zn dp depth entry bind
    (fun u => y.agrees.cuts u false) inkT ?_⟩
  have h : Room d z z := ⟨zn,by linarith⟩
  have h' : Room d z (z+d) := ⟨by linarith,by linarith⟩
  rw [inkT _ h,inkT _ h',Length.sb_push_monic _ iso.monic,Length.sb_push_monic _ iso.monic,
      add_comm _ (ε*c), ← sub_le_iff_le_add, y.difference sw ga k (entry _ h) (entry _ h'),
      (len _).isIso iso,income,mul_assoc,mul_comm ε]
  exact mul_le_mul_of_nonneg_left price cn
