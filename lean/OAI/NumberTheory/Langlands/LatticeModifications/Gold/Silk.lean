module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Premium
public import OAI.NumberTheory.Langlands.LatticeModifications.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.WheelTint

/-! # Price clearance widths and velvet reserves -/

@[expose] public section

noncomputable section
open Set Filter Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Clearance Mandate PIT Supply Ministry Clerk

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
  {D : Domain S.clock} {ps : PriceSheet D} {tc : TariffCard}
  {x : Qty} {a : ℝ}

structure Silk (P : Site l y) (ps : PriceSheet D) (tc : TariffCard) : Prop where
  good : P.Good
  blue : P.Blue D
  colors : ∀ i ∈ P.F, P.t.colors i ∈ D.K
  sheet : ps.Good
  offers : ps.Offers tc

lemma Silk.clear (s : Silk P ps tc) : P.Clear tc.g :=
  s.offers.clear s.sheet s.good s.blue

structure Velvet (P : Site l y) (tc : TariffCard) (x : Qty) (a : ℝ) : Prop where
  white : P.F.White x
  pos : 0 < a
  left : 2 * (tc.g * a) ≤ x P.i
  right : 2 * (tc.g * a) ≤ x P.j

def button (P : Site l y) : (d : Bool) → P.side d
  | false => P.i
  | true => P.j

def sideFace (P : Site l y) (d : Bool) := P.F.onSlots {P.s.slot d}

structure Thread (P : Site l y) (tc : TariffCard) (d : Bool) (u : Qty) (a : ℝ) : Prop where
  white : (sideFace P d).White u
  high : tc.g * a ≤ u (button P d)

namespace Velvet

private lemma dye {F : Face} {x y : Qty} (h : F.White x)
    (f : ∀ c, y c = x c ∨ y c = x c / 2) : F.White y where
  supports c hc := by rcases f c with e | e <;> simp [e,h.supports c hc]
  nonneg c := by
    rw [Pi.zero_apply]
    rcases f c with e | e <;> rw [e]
    exact h.nonneg _
    exact div_nonneg (h.nonneg _) (by norm_num)
  positive c hc := by
    obtain ⟨k,hk⟩ := h.positive c hc
    refine ⟨k,?_⟩
    rcases f (c,k) with e | e <;> rw [e] <;> positivity

variable (v : Velvet P tc x a)
include v

lemma high (d) : 2 * (tc.g * a) ≤ x (button P d) := by
  cases d
  exact v.left
  exact v.right

variable (s : Silk P ps tc)
include s

omit v in
lemma read (d) (x : Qty) :
    x.onSlots {P.s.slot d} (button P d) = x (button P d) := by
  simp [Qty.onSlots, s.good.slot d (button P d).property]

lemma thread (d) : Thread P tc d (x.onSlots {P.s.slot d}) a := by
  refine ⟨Slots.white v.white _,?_⟩
  rw [read s]
  linarith [v.high d, mul_pos s.clear.pos v.pos]

variable {I : Type} {M : Machine I} (r : Cab M P)
  {Ω : Worth.Mask S} {e : Eagle P.s Ω}
  (hr : e.Valid) (rent : e.rent = P.rent)
include hr rent

private lemma broadOf {w : Qty} (f : ∀ c, w c = x c ∨ w c = x c / 2) :
    Broad e r.wheel P.feather.paint w a := by
  have h c (le : 2 * (tc.g * a) ≤ x c) : tc.g * a ≤ w c := by
    rcases f c with h | h <;> rw [h]
    · linarith [mul_pos s.clear.pos v.pos]
    · push_cast; linarith
  exact r.broad s.good hr rent s.clear (dye v.white f) v.pos (h _ v.left) (h _ v.right)

lemma broad : Broad e r.wheel P.feather.paint x a :=
  v.broadOf s r hr rent (fun _ ↦ .inl rfl)

lemma hem (d) :
    ∃ u, Thread P tc d u a ∧ Broad e r.wheel P.feather.paint (x-u) a := by
  let u := x.onSlots {P.s.slot d}
  refine ⟨(fun c ↦ u c / 2),⟨dye (v.thread s d).white (fun _ ↦ .inr rfl),?_⟩,?_⟩
  · dsimp [u]
    rw [read s]
    push_cast
    linarith [v.high d]
  · apply v.broadOf s r hr rent
    intro c
    dsimp [u, Qty.onSlots]; split
    · right; ring
    · left; ring

end Velvet

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
