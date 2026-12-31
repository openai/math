module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Warranty
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Tune
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width

/-! Data for claiming a single physical gate estimate from a beacon,
at aperture one. And some auxiliary numerical lemmas. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply ArithmeticShtukas Choreo Iris Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
variable {t : Terrain l (fun _ => a)} {g : Tune l a} {d : Dealer S}

/-- Haar charge of a mask -/
abbrev area (S : FieldSetup F) (z : Worth.Mask S) : ℝ := (Offset.Haar S.n F S.b).real z

structure Strike (d : Dealer S) (t : Terrain l (fun _ => a)) (g : Tune l a)
    (x y : Qty) (z : Worth.Mask S) (q cost : ℝ) : Prop where
  left : (g.high 1).left.Wide x
  right : (g.high 1).right.Wide y
  charge : 0 < area S z
  pos : 0 < q
  claim : ∃ b H J u, CallSign (g.site t) d b H J u ∧
    ∃ δ ∈ Set.Ioc (0:ℝ) 1, Hill.Narrow δ z ∧ cost = b.damage δ ∧
    ∃ v w : ℚ, 0 < v ∧ b.k ≤ w ∧
      x = v • H ∧ y = w • J ∧
      q * gateGross S u w = S.clock.kappa 0 g.w * area S z

lemma worth_self (z : Worth.Mask S) : Worth.mass z z = area S z := by
  simp [Worth.mass, area]

private lemma span_pos {ord} {u} (h : S.clock.Bold p ord u) (i) :
    0 < S.clock.span (S.clock.bleed u) i := by
  induction h with
  | ink b _ =>
    rw [ClockData.bleed_ink]
    exact b.basic.span_pos i
  | add _ _ hx hy =>
    simpa only [map_add, Pi.add_apply] using add_pos hx hy
  | smul _ hp hx =>
    simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using mul_pos hp hx

lemma gross_pos {u} (h : S.clock.Bold p a.order u) {w : ℚ} (hw : 0 < w) :
    0 < gateGross S u w :=
  S.clock.lenRR_pos _ (span_pos (h.smul (by exact_mod_cast hw : (0:ℝ) < w)))

open scoped _root_.Topology in
lemma damage_small {b : Bid} (h : b.Good) :
    Tendsto b.damage (𝓝[>] 0) (𝓝 0) := by
  have t : ContinuousAt (fun δ : ℝ => δ ^ b.γ) 0 :=
    continuousAt_id.rpow_const (.inr h.γ_pos.le)
  simpa [Real.zero_rpow h.γ_pos.ne'] using!
    ((t.tendsto.const_mul b.c).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))

lemma cover_single {u} (cov : d.Coverage) (h : S.clock.Bold p a.order u)
    (pos : 0 < g.D.σ) (lower : ∀ i, g.D.σ < g.w i) :
    ∃ b, b.Good ∧ d.wins p a u g.w b := by
  classical
  let K := fun i => if i = a then ({u} : Set (S.clock.Pigment → ℝ)) else ∅
  have hc i : IsCompact (K i) := by
    by_cases e : i = a <;> simp [K,e]
  have hb i v (hv : v ∈ K i) : S.clock.Bold p i.order v := by
    by_cases e : i = a
    · subst i
      simp [K] at hv
      exact hv.symm ▸ h
    · simp [K,e] at hv
  obtain ⟨b,bg,pay⟩ := cov p K _ pos hc hb
  exact ⟨b,bg,pay a _ (by simp [K]) _ (fun i => (lower i).le)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
