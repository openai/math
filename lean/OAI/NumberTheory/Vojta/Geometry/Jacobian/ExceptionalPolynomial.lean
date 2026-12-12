module

public import OAI.NumberTheory.Vojta.Geometry.Jacobian.ObstructionCriterion
import OAI.NumberTheory.ABC.Witt.WeightsSubst
import OAI.NumberTheory.ABC.Zero.Main
import OAI.NumberTheory.ABC.Rational.Evaluation
import Mathlib.RingTheory.MvPolynomial.Localization

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction

open OAI.NumberTheory.ABC.Witt Filter MvPolynomial
open scoped nonZeroDivisors

variable {τ : Type}

open OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.ABC.Rational.Evaluation

attribute [local instance] algebraMvPolynomial in
private theorem exists_integer_block [Finite τ] (S : Set (τ → ℤ)) (d : ℕ)
    (hS : ∀ g : MvPolynomial τ ℤ, g ≠ 0 → ∃ x ∈ S, eval x g ≠ 0) :
    ∃ x : Mon τ d → τ → ℤ, evalDet x ≠ 0 ∧ ∀ j, x j ∈ S := by
  let S' := (fun x => algebraMap ℤ ℚ ∘ x) '' S
  have h (q : MvPolynomial τ ℚ) (_ : q.totalDegree ≤ d) (hq : q ≠ 0) :
      ∃ x ∈ S', eval x q ≠ 0 := by
    obtain ⟨⟨g, b⟩, he⟩ := IsLocalization.surj (ℤ⁰.map (C (σ := τ))) q
    dsimp only at he
    have hg : g ≠ 0 := by
      intro e
      rw [e, map_zero] at he
      exact mul_ne_zero hq (IsLocalization.map_units _ b).ne_zero he
    obtain ⟨x, hx, hne⟩ := hS g hg
    refine ⟨_, ⟨x, hx, rfl⟩, fun e => hne ?_⟩
    apply (FaithfulSMul.algebraMap_injective ℤ ℚ)
    rw [map_eval, ← algebraMap_def, ← he, map_mul, e, zero_mul, map_zero]
  obtain ⟨y, hd, hy⟩ := exists_evalDet S' h
  choose x hx e using hy
  rw [← funext e, ← map_evalDet] at hd
  exact ⟨x, fun h0 => hd (by rw [h0, map_zero]), hx⟩

private theorem exceptional [Finite τ] {ι : Type} (l : Ultrafilter ι)
    (p : ι → ℕ) [∀ i, Fact (p i).Prime] (hp : Tendsto p l atTop)
    (bad : ι → (τ → ℤ) → Prop) {d : ℕ}
    (h : ∀ᶠ i in l, ∃ q : MvPolynomial τ (ZMod (p i)),
      q ≠ 0 ∧ q.totalDegree ≤ d ∧
      ∀ x, bad i x → eval (Int.castRingHom _ ∘ x) q = 0) :
    ∃ g : MvPolynomial τ ℤ, g ≠ 0 ∧
      ∀ x, eval x g ≠ 0 → ∀ᶠ i in l, ¬ bad i x := by
  simp only [Ultrafilter.eventually_not]
  by_contra! hn
  obtain ⟨x, hd, hx⟩ := exists_integer_block {x | ∀ᶠ i in l, bad i x} d (fun g hg => by
    obtain ⟨x, he, hx⟩ := hn g hg
    exact ⟨x, hx, he⟩)
  have hall : ∀ᶠ i in l, ∀ j, bad i (x j) := eventually_all.mpr hx
  obtain ⟨i, ⟨q, hq, hdeg, hz⟩, hi, hbig⟩ := (h.and (hall.and
    (hp.eventually (eventually_gt_atTop (evalDet x).natAbs)))).exists
  have hdet : evalDet (fun j => Int.castRingHom (ZMod (p i)) ∘ x j) ≠ 0 := by
    rw [← map_evalDet, Int.coe_castRingHom, ne_eq, CharP.intCast_eq_zero_iff _ (p i)]
    intro hdvd
    exact hbig.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero hdvd hd)
  obtain ⟨j, hj⟩ := avoids_of_evalDet _ hdet q hq hdeg
  exact hj (hz _ (hi j))

private theorem shift_integer_rename {p s t : ℕ} [Fact p.Prime]
    {R : Type} [CommRing R] (h : s ≤ t) (x : τ → ℤ) (f : WP τ s R) :
    let j := Prod.map (id : τ → τ) (Fin.castLE h)
    shift (fun i => (x i : W p t R)) (rename j f) =
      rename j (shift (fun i => (x i : W p s R)) f) := by
  intro j
  unfold shift waeval
  rw [aeval_rename]; conv_rhs => rw [← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext ⟨i, k⟩
  simp only [map_intCast, Function.comp_apply, j, Prod.map_apply, id_eq]
  rw [← W.slot_trunc, ← W.slot_map, map_add, map_add, map_intCast, map_intCast]
  congr 2
  ext
  simp [wx]

variable {u B : ℝ}

private theorem project (τ : Type) [Fintype τ] (hu : 0 < u) (hB : 0 < B) (m : ℕ) :
    ∃ d, ∀ᶠ T : ℕ in atTop, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      let D := T * p ^ m
      ∀ Ψ : WP τ (m+1) (ZMod p), Ψ ≠ 0 → Deg (wt p) (B * D) Ψ →
      ∃ q : MvPolynomial τ (ZMod p), q ≠ 0 ∧ q.totalDegree ≤ d ∧
        ∀ x : τ → ℤ, Low (wt p) (u * D)
            (shift (fun i => (x i : W p (m+1) (ZMod p))) Ψ) →
          eval (Int.castRingHom _ ∘ x) q = 0 := by
  obtain ⟨A, hA⟩ := exists_nat_gt (B/u + B)
  refine ⟨(OAI.NumberTheory.ABC.Zero.rise (Fintype.card τ))^[m+1] A, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with T hT
  filter_upwards [eventually_ge_atTop T, OAI.NumberTheory.ABC.Zero.projection (m+2) τ A] with p hp proj
  intro _ D Ψ hn hd
  let k := ⌈p/(u*T)⌉₊
  let j := Prod.map (id : τ → τ) (Fin.castLE (Nat.le_succ (m+1)))
  have hpow : rename j (Ψ ^ k) ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _
      (Function.injective_id.prodMap (Fin.castLE_injective _)))).mpr (pow_ne_zero _ hn)
  have hdeg : k * (B * D) ≤ A * (p : ℝ) ^ (m+1) := by
    have h₁ : k*T ≤ p/u + (p : ℝ) := by
      rw [div_add' _ _ _ hu.ne', le_div_iff₀ hu]
      have h₂ : (k : ℝ) - 1 ≤ p/(u*T) :=
        sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (by positivity)).le
      rw [le_div_iff₀ (by positivity)] at h₂
      linear_combination h₂ + u * ((Nat.cast_le (α := ℝ)).mpr hp)
    unfold D
    push_cast
    linear_combination (B*(p : ℝ)^m) * h₁ + ((p : ℝ)^(m+1)) * hA.le
  obtain ⟨q, hq, hdegq, hz⟩ := proj _ hpow
    (((hd.pow k).rename (j := j) (v := wt p) (fun _ => le_rfl)).mono hdeg)
  refine ⟨q, hq, hdegq, fun x hx => ?_⟩
  have hbase : (Int.castRingHom (ZMod p) ∘ x) =
      fun i => ((x i : W p (m+2) (ZMod p))).slot 0 := by
    funext
    rw [← W.base_apply, map_intCast]
    rfl
  rw [hbase]
  apply hz
  unfold j
  rw [shift_integer_rename, map_pow]
  refine ((hx.pow k).rename (j := j) (v := wt p) (fun _ => le_rfl)).mono ?_
  have hk : p ≤ k * (u*T) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  change (p : ℝ) ^ (m+1) ≤ _
  unfold D
  push_cast
  linear_combination ((p : ℝ)^m) * hk

private structure Sample (τ : Type) (m : ℕ) (B : ℝ)
    (P : (T p : ℕ) → [Fact p.Prime] → WP τ (m+1) (ZMod p) → Prop) where
  T : ℕ
  p : ℕ
  [prime : Fact p.Prime]
  Ψ : WP τ (m+1) (ZMod p)
  ne : Ψ ≠ 0
  deg : Deg (wt p) (B * ↑(T * p ^ m)) Ψ
  mem : P T p Ψ

attribute [local instance] Sample.prime

private theorem curry_ev {ι : Type} {l : Filter ι} {tp : ι → ℕ × ℕ}
    (ht : Tendsto tp l (atTop.curry atTop)) {Q : ℕ → ℕ → Prop}
    (h : ∀ᶠ t in atTop, ∀ᶠ p in atTop, Q t p) :
    ∀ᶠ i in l, Q (tp i).1 (tp i).2 :=
  ht.eventually (p := fun x => Q x.1 x.2) (eventually_curry_iff.mpr h)

private theorem curry_fr {ι : Type} {l : Filter ι} {tp : ι → ℕ × ℕ}
    (ht : Tendsto tp l (atTop.curry atTop)) {Q : ℕ → ℕ → Prop}
    (h : ∃ᶠ i in l, Q (tp i).1 (tp i).2) :
    ∃ᶠ t in atTop, ∃ᶠ p in atTop, Q t p :=
  (frequently_curry_iff (fun x => Q x.1 x.2)).mp (ht.frequently h)

public theorem select [Fintype τ] {m : ℕ}
    (hu : 0 < u) (hB : 0 < B)
    (P : (T p : ℕ) → [Fact p.Prime] → WP τ (m+1) (ZMod p) → Prop)
    (h : ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
      let D := T * p ^ m
      ∃ Ψ : WP τ (m+1) (ZMod p), Ψ ≠ 0 ∧ Deg (wt p) (B * D) Ψ ∧ P T p Ψ) :
    ∃ g : MvPolynomial τ ℤ, g ≠ 0 ∧
      ∀ sel : Finset (τ → ℤ), (∀ x ∈ sel, eval x g ≠ 0) →
        ∃ᶠ T : ℕ in atTop, ∃ᶠ p : ℕ in atTop, ∃ _ : Fact p.Prime,
          let D := T * p ^ m
          ∃ Ψ : WP τ (m+1) (ZMod p), P T p Ψ ∧ ∀ x ∈ sel,
            ¬ Low (wt p) (u * D) (shift (fun i => (x i : W p (m+1) (ZMod p))) Ψ) := by
  let tp (i : Sample τ m B P) := (i.T, i.p)
  let f := comap tp (atTop.curry atTop)
  have : f.NeBot := by
    apply comap_neBot_iff_frequently.mpr
    rw [frequently_curry_iff]
    refine h.mono fun T hT => hT.mono ?_
    rintro p ⟨hp, Ψ, hn, hd, hP⟩
    exact ⟨⟨T, p, Ψ, hn, hd, hP⟩, rfl⟩
  let l := Ultrafilter.of f
  have ht : Tendsto tp l (atTop.curry atTop) :=
    map_le_iff_le_comap.mpr (Ultrafilter.of_le f)
  have hp : Tendsto (@Sample.p τ m B P) l atTop := by
    intro s hs
    exact curry_ev ht (Q := fun _ p => p ∈ s) (Eventually.of_forall fun _ => hs)
  obtain ⟨d, hd⟩ := project τ hu hB m
  let bad (i : Sample τ m B P) (x : τ → ℤ) :=
    Low (wt i.p) (u * ↑(i.T * i.p ^ m))
      (shift (fun j => (x j : W i.p (m+1) (ZMod i.p))) i.Ψ)
  obtain ⟨g, hg, hx⟩ := exceptional (d := d) l Sample.p hp bad
    ((curry_ev ht hd).mono fun i hi => @hi i.prime i.Ψ i.ne i.deg)
  refine ⟨g, hg, fun sel hs => curry_fr ht ?_⟩
  have hall : ∀ᶠ i in l, ∀ x ∈ sel, ¬ bad i x :=
    (eventually_all_finset sel).mpr fun x he => hx x (hs x he)
  exact hall.frequently.mono fun i hi => ⟨i.prime, i.Ψ, i.mem, hi⟩

end OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction
