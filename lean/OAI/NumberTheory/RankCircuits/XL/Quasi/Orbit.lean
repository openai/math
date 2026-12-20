module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.WrOrbit
public import OAI.NumberTheory.RankCircuits.XL.Quasi.Serre

/-!
# Polynomial slash orbits at level one
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open UpperHalfPlane hiding I
open CongruenceSubgroup Complex ModularForm Derivative
open scoped MatrixGroups Real Manifold Topology

open OAI.NumberTheory.Transcendence.Exponential.ME.Modular
open Module

namespace Wr

local notation "G" => SL(2,ℤ)
local notation "F" => ℍ → ℂ

/-- Homogeneous polynomial in bottom row with LogQ coefficients. -/
inductive Poly (w : ℕ) : (G → F) → Prop
  | term (i j : ℕ) (h : i+j=w) (g : F) (hg : LogQ 0 g) :
      Poly w (fun γ => ((γ 1 0:ℂ)^i * (γ 1 1:ℂ)^j) • g)
  | add {p q} (hp : Poly w p) (hq : Poly w q) : Poly w (p+q)

variable {w w' : ℕ} {p q : G → F}

lemma Poly.mul (hp : Poly w p) (hq : Poly w' q) : Poly (w+w') (p*q) := by
  induction hp with
  | add _ _ a b => rw [add_mul]; exact a.add b
  | term i j h g hg =>
    induction hq with
    | add _ _ a b => rw [mul_add]; exact a.add b
    | term i' j' h' g' hg' =>
      convert Poly.term (w := w+w') (i+i') (j+j') (by omega) _ (hg.mul' hg') using 1
      funext γ z
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, pow_add]
      ring

lemma Poly.log (hp : Poly w p) (γ : G) : LogQ 0 (p γ) := by
  induction hp with
  | term _ _ _ _ h => exact Vanish.smul (v := none) _ h
  | add _ _ a b => exact a.add b

lemma Poly.const (g : F) (hg : LogQ 0 g) : Poly 0 (fun _ => g) := by
  simpa using Poly.term 0 0 rfl g hg

lemma Poly.zero : Poly w 0 := by
  simpa only [smul_zero] using! Poly.term w 0 (Nat.add_zero w) _ LogQ.zero

lemma Poly.smul (c : ℂ) (hp : Poly w p) : Poly w (c • p) := by
  simpa only [zero_add] using! (Poly.const _ (.const c)).mul hp

lemma Poly.pow (hp : Poly w p) (n : ℕ) : Poly (w*n) (p^n) := by
  induction n with
  | zero => rw [mul_zero, pow_zero]; exact Poly.const _ (.const 1)
  | succ n ih => rw [Nat.mul_succ, pow_succ]; exact ih.mul hp

lemma Poly.expansion (hp : Poly w p) :
    ∃ c : Fin (w+1) → F, ∀ γ, p γ =
      ∑ i, ((γ 1 0:ℂ)^i.val * (γ 1 1:ℂ)^(w-i.val)) • c i := by
  induction hp with
  | add _ _ a b =>
      obtain ⟨c,hc⟩ := a; obtain ⟨d,hd⟩ := b
      exact ⟨c+d, fun γ => by simp only [Pi.add_apply, hc, hd, smul_add,
        Finset.sum_add_distrib]⟩
  | term i j h g _ =>
      let k : Fin (w+1) := ⟨i, by omega⟩
      refine ⟨fun l => if l=k then g else 0, fun γ => ?_⟩
      rw [Finset.sum_eq_single k (by intros; simp [*]) (by simp)]
      simp [k, show w-i=j by omega]

lemma Poly.denom : Poly 1 (fun γ z => UpperHalfPlane.denom γ z) := by
  convert (Poly.term 1 0 rfl _ LogQ.coe).add
    (Poly.term 0 1 rfl _ (LogQ.const 1)) using 1
  funext γ z
  simp only [denom_SL, Pi.add_apply, Pi.smul_apply, pow_one, pow_zero, smul_eq_mul,
    one_mul, mul_one]

def orbit : (ℍ → ℂ) →ₐ[ℂ] G → ℍ → ℂ where
  toFun f γ z := f (γ • z)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

lemma orbit_slash (f : F) (γ : G) : orbit f γ = f ∣[(0:ℤ)] γ := by
  ext z; rw [SL_slash_apply, neg_zero, zpow_zero, mul_one]; rfl

open EisensteinSeries

lemma e2_poly : Poly 2 (orbit E2) := by
  convert ((Poly.denom.pow 2).mul (Poly.const _ (LogQ.of_inQ inQ_E2))).add
    (Poly.denom.mul (Poly.term 1 0 rfl _ (LogQ.const (12 * (2 * π * I)⁻¹))))
    using 1
  funext γ z
  have h := E2_slash γ z
  rw [SL_slash_apply, zpow_neg, zpow_ofNat] at h
  have hn := denom_ne_zero γ z
  change E2 (γ • z) = _
  rw [← inv_mul_cancel_right₀ (pow_ne_zero 2 hn) (E2 (γ • z)), h]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, pow_one, pow_zero,
    smul_eq_mul, mul_one]
  field_simp

lemma modular_poly (f : ModularForm Γ(1) w) (hf : LogQ 0 f) :
    Poly w (orbit f) := by
  have hp := (Poly.denom.pow w).mul (Poly.const _ hf)
  rw [one_mul, Nat.add_zero] at hp
  convert hp using 1
  funext γ z
  have hm : γ ∈ Γ(1) := by
    rw [Gamma_mem]
    repeat' first | constructor | exact Subsingleton.elim _ _
  have hs : (⇑f ∣[(w:ℤ)] γ) z = f z :=
    congrFun (SlashInvariantForm.slash_action_eqn f _ ⟨γ,hm,rfl⟩) z
  rw [SL_slash_apply, zpow_neg, zpow_natCast] at hs
  change f (γ • z) = (denom γ z)^w * f z
  rw [mul_comm, ← hs, inv_mul_cancel_right₀ (pow_ne_zero _ (denom_ne_zero γ z))]

lemma expansion_poly {s : PowerSeries ℂ} (hs : s ∈ qm 1 w) :
    ∃ f, Shows 1 s f ∧ Poly w (orbit f) := by
  unfold qm at hs
  induction hs using Submodule.span_induction with
  | zero => exact ⟨0, Shows.zero _, by rw [map_zero]; exact Poly.zero⟩
  | add _ _ _ _ a b =>
      obtain ⟨f,hf,of'⟩ := a; obtain ⟨g,hg,og⟩ := b
      exact ⟨_, hf.add hg, by rw [map_add]; exact of'.add og⟩
  | smul _ _ _ a =>
      obtain ⟨f,hf,of'⟩ := a
      exact ⟨_, hf.smul _, by rw [map_smul]; exact of'.smul _⟩
  | mem _ h =>
      obtain ⟨i,k,rfl,t,⟨f,hf⟩,rfl⟩ := h
      refine ⟨_, (shows_e2.pow _).mul hf, ?_⟩
      rw [map_mul, map_pow]
      refine (e2_poly.pow _).mul (modular_poly f ?_)
      exact LogQ.of_inQ (inQ_ofHasSum (a := fun n => PowerSeries.coeff n t) hf)

variable (f : F)

def orbitSpan := Submodule.span ℂ (Set.range (orbit f))

lemma mem_orbitSpan : f ∈ orbitSpan f :=
  Submodule.subset_span ⟨1, by rw [orbit_slash, SlashAction.slash_one]⟩

lemma stable_orbitSpan : Stable (orbitSpan f) := by
  intro γ g hg
  rw [← orbit_slash]
  unfold orbitSpan at hg
  induction hg using Submodule.span_induction with
  | zero => rw [map_zero, Pi.zero_apply]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add, Pi.add_apply]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [map_smul, Pi.smul_apply]; exact Submodule.smul_mem _ _ a
  | mem _ h =>
      obtain ⟨δ,rfl⟩ := h
      exact Submodule.subset_span ⟨δ*γ, by
        rw [orbit_slash, SlashAction.slash_mul, orbit_slash _ γ, orbit_slash _ δ]⟩

lemma space_orbitSpan (hf : Poly w (orbit f)) : Space (orbitSpan f) := by
  rintro ⟨g,hg⟩
  change LogQ 0 g
  unfold orbitSpan at hg
  induction hg using Submodule.span_induction with
  | zero => exact LogQ.zero
  | add _ _ _ _ a b => exact a.add b
  | smul _ _ _ a => exact Vanish.smul (v := none) _ a
  | mem _ h => obtain ⟨γ,rfl⟩ := h; exact hf.log γ

lemma poly_order (hf : Poly w (orbit f)) (hne : f ≠ 0) {n : ℕ} (hn : LogQ n f) :
    12*n ≤ 2*(w+1)^2 := by
  obtain ⟨c,hc⟩ := hf.expansion
  have hle : orbitSpan f ≤ Submodule.span ℂ (Set.range c) := by
    rw [orbitSpan, Submodule.span_le]
    rintro _ ⟨γ,rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨_,(hc γ).symm⟩
  have := Module.Finite.span_of_finite ℂ (Set.finite_range c)
  have : FiniteDimensional ℂ (orbitSpan f) :=
    Module.Finite.of_injective _ (Submodule.inclusion_injective hle)
  refine (orbit_order (space_orbitSpan f hf) (stable_orbitSpan f)
    f (mem_orbitSpan f) hne hn).trans ?_
  gcongr
  exact (Submodule.finrank_mono hle).trans
    ((finrank_range_le_card c).trans (Fintype.card_fin _).le)

end Wr

open PowerSeries

lemma Shows.log {s : PowerSeries ℂ} {f : ℍ → ℂ} (hf : Shows 1 s f)
    (N : ℕ) (hs : ∀ i < N, coeff i s = 0) : LogQ N f := by
  let Q (z : ℍ) := qmap z
  have hn (z) : Q z ^ N ≠ 0 := pow_ne_zero _ (Function.Periodic.qParam_ne_zero _)
  have hq : InQ Q id := ⟨fun _ => analyticAt_id, fun _ => rfl⟩
  have hp : LogQ N (Q ^ N) := .base (hq.pow _) (by
    rw [analyticOrderAt_pow analyticAt_id, analyticOrderAt_id, nsmul_eq_mul, mul_one])
  have ht : LogQ 0 (f / Q^N) := by
    apply LogQ.of_inQ
    apply inQ_ofHasSum (a := fun i => coeff (i+N) s)
    intro z
    let b (i) := coeff i s * Q z ^ i
    have tail : HasSum (fun i => b (i+N)) (f z) := by
      rw [hasSum_nat_add_iff, Finset.sum_eq_zero, add_zero]
      · exact hf z
      · intro i hi; unfold b; rw [hs i (Finset.mem_range.mp hi), zero_mul]
    refine (tail.div_const (Q z ^ N)).congr_fun fun i => ?_
    unfold b
    rw [pow_add, ← mul_assoc, mul_div_cancel_right₀ _ (hn z)]
  rw [show f = (f/Q^N) * Q^N by funext z; exact (div_mul_cancel₀ _ (hn z)).symm]
  exact ht.mul' hp

/-- Level-one quasimodular multiplicity bound. -/
theorem qm_one_multiplicity {w : ℕ} {s : PowerSeries ℂ} (hs : s ∈ qm 1 w)
    (h : ∀ i < (w+1)^2, coeff i s = 0) : s = 0 := by
  obtain ⟨f,hf,ho⟩ := Wr.expansion_poly hs
  have hz : f = 0 := by
    by_contra hne
    have := Wr.poly_order f ho hne (hf.log _ h)
    have : 0 < (w+1)^2 := by positivity
    omega
  subst f
  exact hf.series_unique (.zero 1) one_pos

end OAI.NumberTheory.RankCircuits.XL.Quasi
