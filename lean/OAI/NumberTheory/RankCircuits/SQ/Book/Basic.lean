/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Tight
public import OAI.NumberTheory.RankCircuits.SQ.Deck

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck}
/-- The slots against which the game is played. -/
structure Bank (k : Setup z) (I : Deck) where
  s : I → Slot
  good (i : I) : (s i).Good k.f

namespace Bank

variable (b : Bank k I)

/-- The two sorts of slot controls: masks and targets. -/
abbrev Masks := ∀ i, (k.screen (b.s i)).Sub

abbrev Targets := ∀ i, (z.X (b.s i)).Sub

@[legal] theorem legal_s : Legal b.s := legal_all _

def Apart (S : Finset I) := (S : Set I).Pairwise fun i j => (b.s i).Apart (b.s j)

structure Support (S : Finset I) (M : b.Masks) : Prop where
  apart : b.Apart S
  off ⦃i : I⦄ : i ∉ S → M i = ⊤

def shut (S : Finset I) : b.Masks := fun i => if i ∈ S then ⊥ else ⊤

def charge (M : b.Masks) (P : k.space.Sub) (i : I) : z.G.R :=
  (k.scan (b.s i) P).leak (M i)

/-- Utility including tilt. -/
def pay (M : b.Masks) (c : z.G.R) (P : k.space.Sub) : z.G.R :=
  k.sky.d P + c * P.dim - ∑ i, b.charge M P i

/-- The corresponding section charge and utility. -/
def toll {x} (M : b.Masks) (U : (z.V x).Sub) (i : I) : z.G.R :=
  (k.project (b.s i) x U).leak (M i)

def income {x} (M : b.Masks) (c : z.G.R) (U : (z.V x).Sub) : z.G.R :=
  (z.sec x).d U + c * U.dim - ∑ i, b.toll M U i

@[legal] theorem legal_charge : Legal b.charge := by unfold charge; legal
@[legal] theorem legal_pay : Legal b.pay := by unfold pay; legal
@[legal] theorem legal_toll : Legal (fun x => b.toll (x := x)) := by unfold toll; legal
@[legal] theorem legal_income : Legal (fun x => b.income (x := x)) := by unfold income; legal

def ν (i : I) := z.G.res (b.s i).nu

def μ (i : I) := z.G.res (b.s i).mu

section
@[legal] theorem legal_ν : Legal b.ν := legal_all _
@[legal] theorem legal_μ : Legal b.μ := legal_all _

theorem ν_bounds (i) : 0 < (b.ν i).val ∧ k.f.Mod (b.ν i) ∧
    (b.ν i).val =ₐ[z.G.v] (b.s i).nu := by
  unfold ν; xrtrop only [b.good i]

theorem μ_bounds (i) : 0 < (b.μ i).val ∧ k.f.Mod (b.μ i) ∧
    (b.μ i).val =ₐ[z.G.v] (b.s i).mu := by
  unfold μ; xrtrop only [b.good i]

theorem apart_empty : b.Apart ∅ := by simp [Apart]

end

variable {M N : b.Masks} {S : Finset I}

theorem support_top : b.Support ∅ ⊤ :=
  ⟨b.apart_empty,fun _ _ => rfl⟩

theorem Apart.support {b : Bank k I} (h : b.Apart S) : b.Support S (b.shut S) :=
  ⟨h,fun _ hi => ite_eq_right hi⟩

variable {b} in
theorem Support.mono (h : b.Support S M) (le : M ≤ N) : b.Support S N :=
  ⟨h.apart,fun i hi => top_unique ((h.off hi).ge.trans (le i))⟩

variable {b} in
theorem Support.shut_le (h : b.Support S M) : b.shut S ≤ M := by
  intro i; unfold shut
  split
  · exact bot_le
  · exact (h.off ‹_›).ge

variable (M) (c d : z.G.R) (P : k.space.Sub) {x : ℝˢ} (U : (z.V x).Sub)

@[simp] theorem pay_top : b.pay ⊤ c P = k.sky.d P + c * P.dim := by
  simp [pay, charge, Sub.leak_top]

@[simp] theorem income_top : b.income ⊤ c U = (z.sec x).d U + c * U.dim := by
  simp [income, toll, Sub.leak_top]

@[simp] theorem pay_bot : b.pay M c ⊥ = 0 := by
  have h (i) : b.charge M ⊥ i = 0 := by rw [charge,k.scan_bot]; simp
  simp [pay,h]

theorem pay_tilt : b.pay M d P = b.pay M c P + (d-c) * P.dim := by
  unfold pay; cash

theorem income_tilt : b.income M d U = b.income M c U + (d-c) * U.dim := by
  unfold income; cash

theorem charge_nonneg (i) : 0 ≤ b.charge M P i := Sub.leak_nonneg ..

theorem pay_le : b.pay M c P ≤ k.sky.d P + c * P.dim :=
  sub_le_self _ (Finset.sum_nonneg fun _ _ => b.charge_nonneg ..)

variable [Soundness]

theorem mod_charge (i) : k.T.Mod (b.charge M P i) := by
  unfold charge; xrtrop only [k.mod_screen (b.good i)]

theorem mod_toll (i) : k.T.Mod (b.toll M U i) := by
  unfold toll; xrtrop only [k.mod_screen (b.good i)]

variable {P}

theorem charge_le {Q} (p : k.Fixed P) (q : k.Fixed Q) (i) :
    b.charge M P i ≤ₐ[k.T.v] (b.charge M Q i + b.ν i * P.leak Q).val := by
  unfold charge
  xrtrop only [b.ν_bounds i, k.scan_leak (b.good i) p q,
    (k.scan (b.s i) P).leak_triangle (k.scan (b.s i) Q) (M i)]

end Bank

end OAI.NumberTheory.RankCircuits.SQ.Setup
