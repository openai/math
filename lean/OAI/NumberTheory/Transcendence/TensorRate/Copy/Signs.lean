module

public import OAI.NumberTheory.Transcendence.TensorRate.Copy.Estimates

/-!
# Frobenius cost and sign cancellation

Cf. Tensor.Robust.Twirl (squared norms) and OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.
Here we have flexibility in what tensor emerges from the box;
the twirl can use arbitrary local signs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TensorRate.Copy

open Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open MeasureTheory Finset
open scoped RealInnerProductSpace Classical

variable {X Y K : Type} [RCLike K]

lemma fro_nonneg (x : X → K) : 0 ≤ fro x := Real.sqrt_nonneg _

lemma fro_equiv (e : X ≃ Y) (x : X → K) (y : Y → K) (h : ∀ i, x i = y (e i)) :
    fro x = fro y :=
  -- same finsum as Headline
  by
    rw [show x = y ∘ e from funext h]
    exact congrArg Real.sqrt (finsum_comp_equiv e (f := fun j => ‖y j‖ ^ 2))

section
variable [Fintype X]

lemma fro_sq (x : X → K) : fro x ^ 2 = ∑ i, ‖x i‖^2 := by
  rw [fro,finsum_eq_sum_of_fintype,Real.sq_sqrt (by positivity)]

lemma coord_fro (x : X → K) (i : X) : ‖x i‖ ≤ fro x :=
  le_of_sq_le_sq ((single_le_sum (fun i _ => sq_nonneg ‖x i‖) (mem_univ i)).trans_eq
    (fro_sq _).symm) (fro_nonneg _)

lemma fro_norm (x : X → K) : fro x = ‖WithLp.toLp 2 x‖ := by
  rw [fro,finsum_eq_sum_of_fintype,PiLp.norm_eq_of_L2]

lemma fro_pos {x : X → K} (h : x ≠ 0) : 0 < fro x := by
  simpa [fro_norm] using h

lemma fro_sub (x y : X → K) : fro (x-y) ≤ fro x + fro y := by
  simp only [fro_norm]; exact norm_sub_le ..

lemma fro_sum (s : Finset Y) (x : Y → X → K) :
    fro (∑ i ∈ s, x i) ≤ ∑ i ∈ s, fro (x i) := by
  simpa only [fro_norm,WithLp.toLp_sum] using norm_sum_le s (fun i => WithLp.toLp 2 (x i))

lemma fro_prod [Fintype Y] (x : X → K) (y : Y → K) :
    fro (tmul x y) = fro x * fro y := by
  rw [← sq_eq_sq₀ (fro_nonneg _) (mul_nonneg (fro_nonneg _) (fro_nonneg _)), mul_pow,
    fro_sq,fro_sq,fro_sq]
  simp [Fintype.sum_prod_type,norm_mul,mul_pow,← Finset.mul_sum,← Finset.sum_mul]

end

lemma fro_pi [Fintype X] [DecidableEq X] {A : X → Type} [∀ i, Fintype (A i)]
    (x : ∀ i, A i → K) :
    fro (tpi x) = ∏ i, fro (x i) := by
  rw [← sq_eq_sq₀ (fro_nonneg _) (prod_nonneg fun _ _ => fro_nonneg _), ← prod_pow]
  simp only [fro_sq,tpi_apply,norm_prod,← prod_pow]
  exact (Fintype.prod_sum fun i j => ‖x i j‖ ^ 2).symm

lemma fro_power [Fintype X] (x : X → K) (t : ℕ) : fro (tpow x t) = fro x ^ t := by
  simp [tpow,fro_pi]

variable {S : Type}

/-- Pure signs, optionally required to be 1 on some cells. -/
@[ext]
structure PureSigns (K : Type) [Field K] (L : Layout S X) (w : Set X) where
  val : X → K
  square (x) : val x ^ 2 = 1
  pure : L.Pure val
  keep (x) : x ∈ w → val x = 1

namespace PureSigns
variable {L : Layout S X} {w : Set X}

instance : Nonempty (PureSigns K L w) :=
  ⟨fun _ => 1,by simp,L.pure_const _,fun _ _ => rfl⟩

lemma sign (f : PureSigns K L w) (x) : f.val x = 1 ∨ f.val x = -1 :=
  sq_eq_one_iff.mp (f.square x)

lemma norm (f : PureSigns K L w) (x) : ‖f.val x‖ = 1 := by
  rcases f.sign x with h|h <;> simp [h]

instance [Finite X] : Fintype (PureSigns K L w) := by
  haveI : Finite (PureSigns K L w) :=
    Finite.of_injective
      (fun f x => (⟨f.val x, by simp [f.sign]⟩ : (↑({1,-1} : Finset K))))
      (fun _ _ h => PureSigns.ext (funext fun x => congrArg Subtype.val (congrFun h x)))
  exact Fintype.ofFinite _

def toggle (u f : PureSigns K L w) : PureSigns K L w :=
  { val := fun x => f.val x * u.val x
    square := fun x => by rw [mul_pow, f.square, u.square, one_mul]
    pure := f.pure.mul u.pure
    keep := fun x hx => by simp only [f.keep x hx,u.keep x hx,one_mul] }

lemma invariant [Finite X] {A : Type} [AddCommMonoid A] (u : PureSigns K L w)
    (v : PureSigns K L w → A) :
    ∑ f, v (toggle u f) = ∑ f, v f := by
  have h : Function.Involutive (toggle u) := by
    intro f
    ext x
    change f.val x * _ * _ = _
    rw [mul_assoc,← sq,u.square,mul_one]
  exact Equiv.sum_comp h.toPerm v

lemma split (K : Type) [RCLike K] (L : Layout S X) {x y : X} (h : x ≠ y) :
    ∃ u : PureSigns K L ∅, u.val x = 1 ∧ u.val y = -1 := by
  obtain ⟨s,hs⟩ : ∃ s, ¬ L.rel s x y := not_forall.mp (mt L.separate h)
  refine ⟨⟨fun z => if L.rel s x z then 1 else -1, ?_, ?_, ?_⟩,by simp,by simp [hs]⟩
  · intro z; split <;> simp
  · exact Layout.At.pure (s:=s) (fun _ _ e => if_congr (by
      exact ⟨fun p => L.trans p e,fun p => L.trans p (L.symm e)⟩) rfl rfl)
  · simp

variable [Fintype X]

lemma rms (L : Layout S X) (v : X → K) :
    ∑ u : PureSigns K L ∅, ‖∑ x, v x * u.val x‖ ^ 2 =
      (Fintype.card (PureSigns K L ∅) : ℝ) * ∑ x, ‖v x‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner,inner_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, sum_eq_single_of_mem x (mem_univ _)]
  · simp only [real_inner_self_eq_norm_sq,norm_mul,PureSigns.norm,mul_one,sum_const,
      card_univ,nsmul_eq_mul]
  intro y _ ne
  obtain ⟨u,hx,hy⟩ := split K L ne.symm
  have eq := invariant u (fun f => ⟪v x * f.val x, v y * f.val y⟫)
  simp only [toggle,hx,hy,mul_one,mul_neg,inner_neg_right,sum_neg_distrib] at eq
  linarith

end PureSigns

variable [Fintype X] {J : Type} {L : Layout S X}

def bucket (σ : X → Y → J) (s : J) (u : PureSigns K L ∅) (v : X → K) (y : Y) :=
  ∑ x, (if σ x y = s then v x else 0) * u.val x

lemma bucket_res [Finite Y] {σ : X → Y → J} {s : J} (u : PureSigns K L ∅)
    {M : Layout S Y}
    (h : (L.prod M).Pure (fun z => if σ z.1 z.2 = s then (1:K) else 0))
    (v : X → K) : (tensorObj L v).Res (tensorObj M (bucket σ s u v)) := by
  refine (L.res_iff M v _).2 ⟨_, h.mul (u.pure.pull (f := Prod.fst) (fun _ _ _ e => e.1)), ?_⟩
  intro y
  refine sum_congr rfl fun x _ => ?_
  simp only
  split <;> simp

lemma bucket_sub (σ : X → Y → J) (s : J) (u : PureSigns K L ∅) (v w : X → K) :
    bucket σ s u (v - w) = bucket σ s u v - bucket σ s u w := by
  funext y
  unfold bucket
  rw [Pi.sub_apply,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  split <;> simp [sub_mul]

lemma bucket_best [Fintype Y] [Fintype J] [Nonempty J]
    (L : Layout S X) (σ : X → Y → J) (v : X → K) :
    ∃ (s : J) (u : PureSigns K L ∅),
      Fintype.card J * fro (bucket σ s u v) ^ 2 ≤ Fintype.card Y * fro v ^ 2 := by
  by_contra! h
  let q : ℝ := Fintype.card (PureSigns K L ∅)
  have cell (s : J) (y : Y) :
      ∑ u : PureSigns K L ∅, ‖bucket σ s u v y‖^2 =
        q * ∑ x, if σ x y = s then ‖v x‖^2 else 0 := by
    unfold bucket
    rw [PureSigns.rms L (fun x => if σ x y = s then v x else 0)]
    refine congrArg (q * ·) (sum_congr rfl fun x _ => ?_)
    split <;> simp
  have total :
      ∑ s, ∑ u : PureSigns K L ∅, fro (bucket σ s u v) ^ 2 =
        Fintype.card Y * (q * fro v ^ 2) := by
    simp_rw [fro_sq, sum_comm (γ:=PureSigns K L ∅),cell]
    rw [sum_comm]
    simp_rw [← mul_sum (s:=univ (α:=J)), sum_comm (γ:=J)]
    simp
  have := sum_lt_sum_of_nonempty univ_nonempty (fun s _ =>
    sum_lt_sum_of_nonempty univ_nonempty (fun u _ => h s u))
  simp only [← mul_sum,total,sum_const,card_univ,nsmul_eq_mul] at this
  unfold q at this
  linarith

end OAI.NumberTheory.Transcendence.TensorRate.Copy
