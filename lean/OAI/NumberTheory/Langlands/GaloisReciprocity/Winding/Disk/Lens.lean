module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Sheet
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.API
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Flare
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Scalar geometry linking the interpolation chart and the crown
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open WeightMonodromy.Lift Polynomial

variable {p : Nat.Primes} {K : GField}
    {C : Crown p K.G} {i : K.G} {u : ClosureHom ℚ ℚ_[p]} {M : Model p}

namespace Indexed

variable (hi : Indexed C u i M)

include hi

lemma mem (g) : address u i g ∈ C.tips := (hi.1 _).mpr ⟨g,rfl⟩

lemma eq_of_addr (g g' : inertia p)
    (h : (g : Gp p) • M.pi = (g' : Gp p) • M.pi) :
    address u i g = address u i g' :=
  C.distinct (hi.mem g) (hi.mem g') (by rwa [hi.2,hi.2])

lemma range_root (x) : x ∈ M.roots ↔ ∃ j ∈ C.tips, C.root j = x := by
  constructor
  · intro h
    obtain ⟨σ,hσ,rfl⟩ := (M.mem x).mp h
    exact ⟨_,hi.mem ⟨σ,hσ⟩,hi.2 _⟩
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨g,rfl⟩ := (hi.1 _).mp hj
    rw [hi.2]
    exact M.smul_mem g.property

lemma radius_eq (x) : C.radius x = prodDist M.roots x := by
  classical
  have h : M.roots = C.tips.image C.root := by ext; simp [hi.range_root]
  rw [prodDist,h,Finset.prod_image C.distinct,Crown.radius]

lemma nearest {x j} (hj : C.Near x j) :
    ∃ g, address u i g = j ∧ Nearest M.roots x ((g : Gp p) • M.pi) := by
  obtain ⟨g,rfl⟩ := (hi.1 _).mp hj.mem
  refine ⟨g,rfl,M.smul_mem g.property,?_⟩
  intro b hb
  obtain ⟨j,hj',rfl⟩ := (hi.range_root b).mp hb
  rw [←hi.2]
  exact hj.le hj'

end Indexed

private def canopy (p : Nat.Primes) (M : Model p) : Crown p (Cp p) where
  tips := M.roots
  nonempty := M.nonempty
  root := id
  small h := (M.norm_roots _ h).trans_lt M.norm_lt
  distinct := Set.injOn_id _

lemma lift_radius (p : Nat.Primes) (n : ℕ) :
    radius p n = Real.exp (-(logPrime p * n)) := by
  rw [← neg_mul, mul_comm _ (n:ℝ), Real.exp_nat_mul, Real.exp_neg,
    logPrime, Real.exp_log (prime_pos p), radius]

private lemma small_sum {α : Type} (s : Finset α) (w : α → Cp p) (h : ∀ i, ‖w i‖ < 1) :
    ‖∑ i ∈ s, w i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt (h i) ih)

private lemma small_comp {f Y : (Cp p)[X]} (hf : ∀ n, ‖f.coeff n‖ ≤ 1)
    (hz : ‖f.coeff 0‖ < 1) (hY : ∀ n, ‖Y.coeff n‖ < 1) (n : ℕ) :
    ‖(f.comp Y).coeff n‖ < 1 := by
  have pow (e m : ℕ) : ‖(Y^(e+1)).coeff m‖ < 1 := by
    induction e generalizing m with
    | zero => simpa using hY m
    | succ e ih =>
      rw [pow_succ,coeff_mul]
      apply small_sum
      intro i
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ih _).le).trans_lt (hY _)
  rw [comp_eq_sum_left,Polynomial.sum,finsetSum_coeff]
  apply small_sum
  intro k
  cases k with
  | zero =>
    rw [pow_zero,mul_one,coeff_C]
    split
    · exact hz
    · simp
  | succ k =>
    rw [coeff_C_mul,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans_lt (pow _ _)

variable {ι : Type} {A : inertia p → ι → ℤ_[p]} {m w c k H N : ℕ}

structure Lens (ch : Chart A M m w c k H N) (Y : (Cp p)[X]) : Prop where
  small (z) : ‖z‖ ≤ 1 → ‖Y.eval z‖ < 1
  depth (z) : ‖z‖ ≤ 1 → prodDist M.roots (ch.f.eval (Y.eval z)) ≤ radius p c

lemma lens (hi : Indexed C u i M) (ch : Chart A M m w c k H N) {x} (hx : C.At x)
    {a : ℝ} (ha : logPrime p * c < a) (hs : a < C.span x) :
    ∃ Y, Lens ch Y ∧ Flare C a x (ch.f.comp Y) := by
  let D := canopy p ch.model
  have he y (hy : ‖y‖ < 1) : C.radius (ch.f.eval y) = D.radius y := by
    rw [hi.radius_eq,ch.prod y hy]; rfl
  obtain ⟨y,hy,rfl⟩ := ch.surj _ hx.small
  have hy' : D.radius y < radius p c := by
    rw [← he y hy,hx.radius_eq,lift_radius]
    exact Real.exp_lt_exp.mpr (neg_lt_neg (ha.trans hs))
  obtain ⟨Y,b,hf,hb,hd⟩ := Crown.wave (a := a) hy
    (by rw [lift_radius]; exact Real.exp_lt_exp.mpr (neg_lt_neg ha))
    (radius_le_one p c) hy'
  have hz : ‖ch.f.coeff 0‖ < 1 := by rw [coeff_zero_eq_eval_zero]; exact ch.disk 0 (by simp)
  refine ⟨Y,⟨fun _ => hf.eval_small,?_⟩,⟨by rw [eval_comp,hf.center],
    small_comp ch.coeff hz hf.small,?_⟩⟩
  · intro z hz
    rw [← hi.radius_eq,he _ (hf.eval_small hz)]
    exact (Crown.radius_le (hd z hz)).trans hb.le
  · obtain ⟨r,hr,h⟩ := hf.outer
    refine ⟨r,hr,fun z hz => ?_⟩
    rw [eval_comp,he _ (hf.eval_small hz.2.le)]
    exact h z hz

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
