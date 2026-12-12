module

public import OAI.NumberTheory.Transcendence.Modularity.Volume.GrowthBase

/-! # Trace augmentation after gap insertion

After inserting the gap product, augmentation is supported
on the base family; weights there are controlled.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Volume.Growth

open Nat (Primes)
open Arith Arith.Local Pat

variable {p : Primes} {ρ : Res p} {P : Panel} {x u : ℕ} {Q : Finset Primes}

variable (O : Type) [CommRing O]

private theorem eval_one {J : Type} (A : Type) [CommRing A] [Algebra O A]
    (t : Lambda p u J O) :
    algebraMap O A (Lambda.aug t) = Lambda.eval 1 t := by
  induction t using Lambda.induction_on with
  | diamond g => rw [Lambda.aug_diamond, Lambda.eval_diamond, map_one]; rfl
  | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
  | smul _ _ ha =>
    rw [map_smul,smul_eq_mul,map_mul,ha,map_smul,Algebra.smul_def]

variable [Algebra O (OBar p)]

/-- Gap product. -/
def gaps (Q : Finset Primes) {I : Type} (r : I → GR GQ (OBar p)) : tester O r :=
  ∏ q ∈ Q, tester.gap O r q

theorem eval_gaps {I : Type} (r : I → GR GQ (OBar p)) (i : I) :
    tester.eval O r i (gaps O Q r) = ∏ q ∈ Q, (r i).gap q := by
  simp only [gaps, map_prod, tester.eval_gap]

variable {O}


theorem Formula.aug [Algebra O (Qpbar p)] [IsScalarTower O (OBar p) (Qpbar p)]
    {I J : Type} [Fintype I] {r : I → GR GQ (OBar p)}
    {μ : DChar p u J → I → ℕ}
    {τ : tester O r →ₗ[O] Lambda p u J O} (h : Formula μ τ) (t) :
    algebraMap O (OBar p) (Lambda.aug (τ t)) =
      ∑ i, (2 : OBar p) * μ 1 i * tester.eval O r i t := by
  apply Subtype.ext
  change algebraMap (OBar p) (Qpbar p) _ = _
  rw [← IsScalarTower.algebraMap_apply, eval_one, h 1]
  push_cast
  rfl

namespace Pair

variable (d : Pair p u Q)

abbrev Aux (ρ : Res p) (P : Panel) (x : ℕ) :=
  ↥(d.tw P ρ (weights x))

abbrev systems (ρ : Res p) (P : Panel) (x : ℕ) (j : d.Aux ρ P x) :=
  repr ρ j.val

abbrev mult (ρ : Res p) (P : Panel) (x : ℕ) (χ) (j : d.Aux ρ P x) :=
  (d.aux P χ).mult p j.val

theorem mult_pos (j : d.Aux ρ P x) : ∃ χ, 0 < d.mult ρ P x χ j := by
  obtain ⟨χ,hj⟩ := j.property
  exact ⟨χ,hj.2.2.mult_pos⟩

variable [Packets]

def embed (hf : P.Fresh p Q) : Base ρ P x ↪ d.Aux ρ P x where
  toFun i := ⟨i.val, Panel.mem_twSystems_of_mem _ _ hf i.property⟩
  inj' _ _ e := Subtype.ext (congrArg (fun i : d.Aux ρ P x => i.val) e)

theorem cheap_lift (hf : P.Fresh p Q) [Fintype (Base ρ P x)] [DecidableEq (Base ρ P x)]
    {h : ℕ} (hc : Cheap O ρ P h x) :
    ∃ y : Base ρ P x → tester O (d.systems ρ P x),
      (Matrix.of fun i j => tester.eval _ _ (d.embed hf i) (y j)).det ∣
        (p.val : OBar p)^(h * D x ^ 3 * N x) := by
  let r := d.systems ρ P x
  let f : Base ρ P x → _ := d.embed hf
  obtain ⟨z,hz⟩ := hc
  choose y hy using fun j => tester.reindex_surjective O r f (z j)
  have e (i j) : tester.eval O (d.systems ρ P x) (d.embed hf i) (y j) = tester.eval O base i (z j) := by
    change tester.eval O r (f i) _ = _
    rw [← tester.eval_reindex, hy]; rfl
  exact ⟨y, by simp_rw [e]; exact hz⟩

variable [GLq.Theory] [Weighted]

theorem samples (hf : P.Fresh p Q) (hρ : ρ.Good) (j : d.Aux ρ P x) :
    Sample ρ P x Q j.val (d.systems ρ P x j) := by
  obtain ⟨χ,hw,hr,hh⟩ := j.property
  exact d.sample hf hρ (repr_ok hρ hr) hr hh (weights_bound hw).1 (weights_bound hw).2

end Pair

def weight (m : ℕ) (i : Base ρ P x) : OBar p :=
  ((2 * (2^m * P.mult p i.val) : ℕ) : OBar p)

theorem Pair.aug [Packets] [GLq.Theory] [Weighted]
    [Algebra O (Qpbar p)] [IsScalarTower O (OBar p) (Qpbar p)]
    (d : Pair p u Q) (hf : P.Fresh p Q) (ht : P.Tame p) (hρ : ρ.Good)
    [Fintype (d.Aux ρ P x)] [Fintype (Base ρ P x)]
    {τ : tester O (d.systems ρ P x) →ₗ[O] Lambda p u (Slots Q) O}
    (hτ : Formula (d.mult ρ P x) τ) (t) :
    algebraMap O (OBar p) (Lambda.aug (τ (gaps O Q _ * t))) =
      ∑ i : Base ρ P x, weight Q.card i * tester.eval O _ (d.embed hf i) (gaps O Q _ * t) := by
  rw [hτ.aug]
  refine (Fintype.sum_of_injective (d.embed hf) (d.embed hf).injective _ _ ?_ ?_).symm
  · intro j hj
    rw [map_mul,eval_gaps]
    by_cases hg : (∏ q ∈ Q, (d.systems ρ P x j).gap q) = 0
    · rw [hg,zero_mul,mul_zero]
    have hm : P.mult p j.val = 0 := by
      refine Nat.eq_zero_of_not_pos fun h => hj ?_
      obtain ⟨χ,hw,hr,-⟩ := j.property
      exact ⟨⟨j.val, hw, hr, ht.mult_pos.mp h⟩,rfl⟩
    have e : d.mult ρ P x 1 j = 2 ^ Q.card * P.mult p j.val :=
      ht.mult_tw_one _ _ hf hρ (d.samples hf hρ j).attach (Finset.prod_ne_zero_iff.mp hg)
    rw [e,hm,mul_zero,Nat.cast_zero,mul_zero,zero_mul]
  · intro i
    have e : d.mult ρ P x 1 (d.embed hf i) = 2 ^ Q.card * P.mult p i.val :=
      i.property.2.2.mult_tw_one _ _ ht hf
    rw [e,weight,Nat.cast_mul,Nat.cast_ofNat]

def Loss (ρ : Res p) (P : Panel) (m C s : ℕ) : Prop :=
  ∀ {x} (i : Base ρ P x) (Q : Finset Primes), Q.card = m →
    (∀ q ∈ Q, 1 ≤ ‖(base i).gap q‖ * (p.val : ℝ)^C) →
    weight m i * (∏ q ∈ Q, (base i).gap q) ∣ (p.val : OBar p)^s

theorem loss [Packets] [GLq.Theory] (ρ : Res p) (ht : P.Tame p) (m C : ℕ) :
    ∃ s, Loss ρ P m C s := by
  obtain ⟨M,hM⟩ := ht.mult_bound
  let L := (2 * (2^m * M)).factorial
  have hL : 0 < ‖(L : OBar p)‖ :=
    norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hL (norm_p_integers_lt_one p (Qpbar p))
  refine ⟨k + C * m, fun {x} i Q hQ hg => ?_⟩
  subst m
  rw [pow_add]
  refine mul_dvd_mul (dvd_trans (b := (L : OBar p)) ?_ ?_) ?_
  · have := i.property.2.2.mult_pos
    exact Nat.cast_dvd_cast (Nat.dvd_factorial (by positivity) (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (hM i.val))))
  · rw [dvd_iff_norm_le,norm_pow]
    exact hk.le
  · rw [pow_mul, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => val_dvd (hg q hq)

end OAI.NumberTheory.Transcendence.Modularity.Volume.Growth
