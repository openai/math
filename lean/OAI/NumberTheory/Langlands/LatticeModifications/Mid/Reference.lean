module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Canopy
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Covariance of charge units
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mid

open Stack Filter _root_.Topology
open scoped Ac

variable {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {r : Station I l y} {A : Badges}

private lemma regear {T : Type*} (q : Gears) (d : ℕ) {A : Finset T} (ha : A.Nonempty)
    (f g : T → ℝ) (x : T → Chip) (m : T → Micro) {k : ℝ} (hk : 0 < k)
    (e : ∀ i ∈ A, f i = k * g i) :
    q.unit d A f x m = k * q.unit d A g x m := by
  let p (z : T → ℝ) i := toLex ((x i).speed (m i), q.boost d (z i) (x i) (m i))
  let a i := (x i).speed (m i)
  let b z i := (ofLex (p z i)).2
  obtain ⟨j,hj,h⟩ := Finset.exists_mem_eq_sup' ha (p g)
  have r i hi : b f i = k * b g i :=
    (congrArg (· * _) (e i hi)).trans (mul_assoc ..)
  have t : A.sup' ha (p f) = p f j := by
    apply le_antisymm (Finset.sup'_le _ _ ?_) (Finset.le_sup' _ hj)
    intro i hi
    have l := Prod.Lex.le_iff.mp ((Finset.le_sup' (p g) hi).trans_eq h)
    apply Prod.Lex.le_iff.mpr
    change a i < a j ∨ a i = a j ∧ b f i ≤ b f j
    rw [r i hi, r j hj, mul_le_mul_iff_right₀ hk]
    exact l
  simp only [Gears.unit, dite_eq_left ha]
  unfold p at t h
  rw [t,h, ← mul_assoc]
  exact congrArg (· * _) (r j hj)

lemma reprice (s : Schedule S.clock) (A : Badges) (q : Gears) (x : Badge → Chip)
    (m : Badge → Micro) :
    A.unit q s x m = s.vol A * A.unit q (muted s) x m := by
  unfold Badges.unit Schedule.vol
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i hi
  obtain ⟨b,hb,e⟩ := Finset.mem_image.mp hi
  refine regear _ _ ⟨b,Badges.mem_atSlot.mpr ⟨hb,e⟩⟩ _ _ _ _ (S.clock.vol_pos _) ?_
  intro c hc
  simp [Schedule.ratio, (Badges.mem_atSlot.mp hc).2, muted, ClockData.vol_zero]

lemma mute_weight (s : Schedule S.clock) (A : Badges) :
    (muted s).weight A = 1 := by
  simp [Schedule.weight, muted]

lemma mute_sigma (s : Schedule S.clock) (A : Badges) :
    (muted s).sigma A = 1 := by
  simp only [Schedule.sigma, Schedule.vol, mute_weight]
  simp [muted, ClockData.vol_zero]

lemma mute_valid (h : r.Valid U A) : (mute r).Valid U A :=
  ⟨h.legal,h.standard,h.v,h.strict,
    ⟨h.s.side,h.s.color,fun _ _ => tendsto_const_nhds,fun _ _ => tendsto_const_nhds⟩,
    h.flight⟩

lemma tending (h : r.Valid U A) :
    Tendsto (fun i => (r.s i).sigma A) U.f (𝓝 (r.s0.sigma A)) := by
  apply Tendsto.div _ _ (r.s0.vol_pos A).ne'
  · exact (tendsto_finsetSum _ h.s.score).neg.rexp
  · refine tendsto_finsetProd _ ?_
    intro j hj
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
    exact S.clock.continuous_vol.continuousAt.tendsto.comp (h.s.reference b hb)

end OAI.NumberTheory.Langlands.LatticeModifications.Mid
