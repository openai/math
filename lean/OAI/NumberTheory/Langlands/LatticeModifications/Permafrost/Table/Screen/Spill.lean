module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Screen.Watch
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Roster
import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Lead

/-! # Joint spill estimate from capped deals -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Screen

open scoped Ac
open DG Emission Exchange Borealis Pair
open Supply PIT Stereo Pair.Illum
variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p₀ : Nat.Primes} {l : S.Scope p₀} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]
  {T : Table g f U} {H : T.Sky} {e : Spool f U}

omit [Serre.Available.{0}] [Db.Law] in
private lemma total_cost {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {x : Hall S} {y : Hall S} {d : Deal y x M} {bank : Bank S}
    (h : d.Plays bank) (j : y.ix) (i : x.ix) (ω : M) :
    Monotone (maskCost ω (d.ker j i)) ∧ maskCost ω (d.ker j i) ⊤ = d.mass j i ω := by
  obtain ⟨R⟩ := Rink.Roster.exists_roster ω h.left.good h.valid.toProper h.valid.lifts
  have := h.left.complete
  constructor
  · intro a b hab
    rw [R.cost,R.cost]
    exact rk_mono (R.mono _ _ hab)
  · rw [R.cost,R.wake_top,Sb.rk_top]
    exact (R.asm j i).attains

omit [Serre.Available.{0}] [Db.Law] in
private lemma reduce_mass {s x a B G k : ℝ} (hs : 0 ≤ s) (hx : s ≤ x)
    (bill : k = a * (B - x * G)) (bare : k ≤ a * B) :
    k ≤ a * (B - (2*s-x)*G) ∧
    (∀ d, d ≤ a * (B - s * G) → 2*d-k ≤ a * (B - (2*s-x)*G)) := by
  subst k
  constructor
  · have hs' : 0 ≤ (x-s)*(a*G) := by
      rcases hx.eq_or_lt with rfl|h
      · simp
      · refine mul_nonneg (sub_nonneg.mpr hx) ?_
        apply nonneg_of_mul_nonneg_right _ (hs.trans_lt h)
        linarith
    linarith
  · intro d hd
    linarith

variable (C : Screen H e) {p : T.Pulse}
  (hp : H.y p) (core : T.YP e p)
  (mass : p.v.mass = H.x.v.mass)
  (w : S.FanMap)
  (small : w.mass ≤ H.x.v.mass)

include hp mass small

theorem spill {j : C.y.Eye} {l : core.Eye} (τ : Slip C.y core j l)
    (i : C.x.Eye) (ω : Worth.Mask S) :
    let cost := maskCost ω (C.d.ker j i) (τ.incl ▷ₐ C.x.hall.wire i).range
    let u := T.w (i.w + j.w)
    let bound := T.area ω * (T.rates.peak u -
      (2*w.mass-H.x.v.mass) * T.rates.debit 1 u (core.rate l))
    cost ≤ bound ∧
      ∀ d, d ≤ T.toll w (j.w+i.w) (core.rate l) ω → 2*d-cost ≤ bound := by
  intro cost u bound
  unfold Table.toll
  rw [T.rates.debit_mass w.mass, add_comm j.w]
  apply reduce_mass w.mass_nonneg small
  · calc
      _ = maskCost ω ((T.pairY C.x core).ker l i) ⊤ := by
        unfold cost d
        rw [← Mor.push_top]
        simp only [maskCost, Mor.gap_gc, C.issued.pullY hp C.x C.y core τ]
      _ = T.price p (l.w+i.w) (core.rate l) ω :=
        (total_cost (C.issued.playsY hp _ core) l i ω).2
      _ = _ := by rw [price_mass, τ.width, mass]
  · obtain ⟨m,top⟩ := total_cost (C.issued.plays C.x C.y) j i ω
    apply le_trans (m le_top)
    unfold u
    rw [top, add_comm]
    exact le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Screen
