module

public import OAI.NumberTheory.ShaFiniteness.Pad.Radius
import OAI.NumberTheory.ShaFiniteness.Pad.Global
public import OAI.NumberTheory.ShaFiniteness.Twist.Hull
import OAI.NumberTheory.ShaFiniteness.Spec.Uniform
import OAI.NumberTheory.ShaFiniteness.Spec.Trinomial

/-!
# Adjoining the unit

We package the quadratic + radical trick by using the trinomial
`Xⁿ − w X − 1`, with n sufficiently large for the house bound, and
coprime to any given primes. At those primes, `w` is a uniformizer,
so the trinomial reduces to Xⁿ−1 and we recover another uniformizer
`w θ = θⁿ−1`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec


open OAI.NumberTheory.RankCircuits Ram Real IntermediateField

/-- We can recover a uniformizer. -/
def Opens (K : Amb) (p : Nat.Primes) (θ : ℂ) : Prop :=
  ∃ n : ℕ, ∀ (e : Pad p) (g : AutC), Uniform K e (g θ ^ n - 1)

/-- The extension from K to L does not change the ramification. -/
structure Calm (K L : Amb) (p : Nat.Primes) : Prop where
  le : K ≤ L
  fix : ∀ (e : Pad p), ∀ g ∈ inertia e, Fixes g K → Fixes g L

variable {K L : Amb} {p : Nat.Primes}

attribute [local instance] pads

lemma Calm.rad_eq (h : Calm K L p) (e : Pad p) : rad L e = rad K e := by
  have H : stab L e = stab K e :=
    (stab_anti h.le).antisymm (fun g => h.fix e g g.property)
  rw [rad,idx,H]; rfl

lemma Calm.opens (h : Calm K L p) {θ} (hθ : Opens K p θ) : Opens L p θ := by
  obtain ⟨n,hn⟩ := hθ
  exact ⟨n, fun e g => ⟨loc_mono h.le (hn e g).mem, (hn e g).norm.trans (h.rad_eq e).symm⟩⟩

lemma Calm.unram (h : Calm K L p) [NumberField K] [NumberField L] : Unram K p → Unram L p :=
  Pads.unram_le (fun e => Pads.localDiff_le (h.fix e))

lemma Calm.cost (h : Calm K L p) [NumberField K] [NumberField L] :
    diffLog L p ≤ diffLog K p := by
  simpa using diffLog_le (c:=0) (fun e => by simpa using Pads.localDiff_le (h.fix e))

private lemma exponent (S : Finset Nat.Primes) (C : ℝ) :
    ∃ n : ℕ, 1 < n ∧ (∀ p ∈ S, ¬ p.val ∣ n) ∧ C + 1 ≤ exp 1 ^ (n-1) := by
  have he : 1 < exp 1 := one_lt_exp_iff.mpr zero_lt_one
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (C+1) he
  obtain ⟨n,hn,hp⟩ := Nat.exists_infinite_primes (S.sup (fun p => p.val) + N + 1)
  refine ⟨n,hp.one_lt,fun p hs h => ?_, hN.le.trans (pow_le_pow_right₀ he.le (by omega))⟩
  have hb : p.val ≤ S.sup (fun q => q.val) := Finset.le_sup (f := fun q : Nat.Primes => q.val) hs
  have := (Nat.prime_dvd_prime_iff_eq p.property hp).mp h
  omega


lemma fixes_conj {g z : AutC} :
    Fixes (z⁻¹ * g * z) K ↔ ∀ x ∈ K, g (z x) = z x :=
  forall₂_congr (fun _ _ => z.symm_apply_eq)

lemma fixes_hull_iff [NumberField K] {g : AutC} :
    Fixes g (hull K) ↔ ∀ z : AutC, Fixes (z⁻¹ * g * z) K := by
  simp only [fixes_hull, fixes_conj]


lemma theta (K : Amb) [NumberField K] [IsGalois ℚ K] (S : Finset Nat.Primes) :
    ∃ (L : Amb) (_ : NumberField L) (_ : IsGalois ℚ L) (θ : ℂ), K ≤ L ∧ θ ∈ L ∧
      (∀ q (e : Pad q), ‖e θ‖ = 1) ∧ (∀ g : AutC, ‖g θ‖ ≤ exp 1) ∧
      ∀ p ∈ S, Calm K L p ∧ Opens L p θ := by
  obtain ⟨w,C,hw,hi,hu,hC⟩ := simultaneous K S
  obtain ⟨n,hn,hp,harch⟩ := exponent S C
  obtain ⟨θ,ha,hr⟩ := exists_root (le_alg K hw) hn
  let L := hull (K ⊔ ℚ⟮θ⟯)
  have : NumberField ℚ⟮θ⟯ := numberField_adjoin (Set.finite_singleton _) (by simpa using ha)
  have hKL : K ≤ L := le_sup_left.trans (le_hull _)
  have hθ : θ ∈ L := adjoin_simple_le_iff.mp (le_sup_right.trans (le_hull _))
  have norm (q) (e : Pad q) : ‖e θ‖ = 1 := (hr.map e).unit hn (hi q e)
  refine ⟨L,inferInstance,inferInstance,θ,hKL,hθ,norm,fun g =>
    (hr.map g).arch hn ((add_le_add_left (hC g) _).trans harch), ?_⟩
  intro p hs
  have calm : Calm K L p := by
    refine ⟨hKL,fun e g hg hf => fixes_hull_iff.mpr fun z => ?_⟩
    rw [fixes_sup, fixes_conj, fixes_adjoin]
    refine ⟨fun _ hx => hf _ (map_mem_galois K z hx), ?_⟩
    rintro x (rfl : x = θ)
    refine z.symm_apply_eq.mpr (e.injective ?_)
    refine Root.unique ?_ ((hr.map z).map e) ?_
      ((hu p hs (z.trans e)).trans_lt padRadius_lt) hn (hp p hs)
    · have h := (hr.map z).map g
      rw [hf _ (map_mem_galois K z hw)] at h
      exact h.map e
    · rw [← map_sub]
      exact Pads.residue hg (alg_le_padAlg e ((map_mem_alg z).mpr ha)) (norm p (z.trans e)).le
  refine ⟨calm,n,fun e g =>
    ⟨le_loc (L.sub_mem (L.pow_mem (map_mem_galois L g hθ) n) L.one_mem), ?_⟩⟩
  have h : ‖e (g θ)‖ = 1 := norm p (g.trans e)
  rw [(hr.map g).eq, map_mul, norm_mul, h, mul_one, calm.rad_eq e, rad_eq]
  exact hu p hs (g.trans e)

end OAI.NumberTheory.ShaFiniteness.Spec
