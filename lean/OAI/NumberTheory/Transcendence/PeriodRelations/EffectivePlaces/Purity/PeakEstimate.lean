module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.Reflection
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Basic.Complex.BigOperators

/-!
# Peak trick

If all suitable profiles built from a given one admit test pencils,
its spectral peak is small.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity

open Deep.Weil Profile SpecCycle

def Tiny (r : ℝ) (U : SC) := ∀ z : ℂ, U.coeff z ≠ 0 → ‖z‖ < r

variable {r R : ℝ} {U V : SC}

lemma Tiny.mono (h : Tiny r U) (le : r ≤ R) : Tiny R U := fun z hz => (h z hz).trans_le le

lemma Tiny.add (h : Tiny r U) (g : Tiny r V) : Tiny r (U+V) := by
  intro z ne
  by_cases a : U.coeff z = 0
  · apply g z; simpa [a] using ne
  exact h z a

lemma Tiny.neg (h : Tiny r U) : Tiny r (-U) := by
  intro z ne
  apply h z; simpa using ne

lemma Tiny.sub (h : Tiny r U) (g : Tiny r V) : Tiny r (U-V) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma factor {z : ℂ} (hz : (U*V).coeff z ≠ 0) :
    ∃ x y : ℂ, U.coeff x ≠ 0 ∧ V.coeff y ≠ 0 ∧ x*y=z := by
  classical
  obtain ⟨x,hx,y,hy,e⟩ := Finset.mem_mul.mp
    (MonoidAlgebra.support_coeff_mul_subset U V (Finsupp.mem_support_iff.mpr hz))
  exact ⟨x,y,Finsupp.mem_support_iff.mp hx,Finsupp.mem_support_iff.mp hy,e⟩

lemma Tiny.product (g : Tiny r V)
    (h : ∀ z : ℂ, U.coeff z ≠ 0 → ‖z‖ ≤ r) :
    Tiny (r^2) (U*V) := by
  intro z hz
  obtain ⟨x,y,hx,hy,rfl⟩ := factor hz
  rw [Complex.norm_mul,sq]
  calc
    _ ≤ r*‖y‖ := mul_le_mul_of_nonneg_right (h x hx) (norm_nonneg _)
    _ < _ := mul_lt_mul_of_pos_left (g y hy) ((norm_nonneg y).trans_lt (g y hy))

lemma Tiny.square (h : Tiny r U) : Tiny (r^2) (U^2) := by
  rw [sq U]; exact h.product (fun z hz => (h z hz).le)

lemma Tiny.error (h : Tiny r U) (hlt : R < r) :
    ∃ L : ℝ, R ≤ L ∧ L < r ∧ ∃ C : ℝ, ∀ m, (moment m U).re ≤ C * L^m := by
  obtain ⟨L,hle,hl,hs⟩ : ∃ L : ℝ, R ≤ L ∧ L < r ∧ ∀ z ∈ U.coeff.support, ‖z‖ ≤ L := by
    by_cases hn : U.coeff.support.Nonempty
    · obtain ⟨x,hx,f⟩ := Finset.exists_max_image _ norm hn
      exact ⟨_,le_max_left _ _,max_lt hlt (h x (Finsupp.mem_support_iff.mp hx)),
        fun y hy => (f y hy).trans (le_max_right ..)⟩
    exact ⟨R,le_rfl,hlt,fun z hz => (hn ⟨z,hz⟩).elim⟩
  refine ⟨L,hle,hl, ∑ z ∈ U.coeff.support, ‖(U.coeff z : ℂ)‖,fun m => ?_⟩
  rw [moment_eq_sum,Complex.re_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun z hz => (Complex.re_le_norm _).trans ?_
  rw [Complex.norm_mul,Complex.norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hs z hz) _) (norm_nonneg _)

variable {q d n : ℕ} {X Y : Profile} {z : ℂ}

lemma Test.bound (g : Test q d n X Y) (hq : 0 < q)
    (ht : Tiny ‖z‖ V) (hz : eAtom z ≤ B d X Y + V) (hc : Tiny ‖z‖ (C d X)) :
    ‖z‖ ^2 ≤ q := by
  by_contra! hlt
  obtain ⟨S,loss,mom⟩ := g.certificate hq
  let T := B d X Y + V
  have tt : 0 ≤ T := (eAtom_nonneg z).trans hz
  have mem : z ∈ T.coeff.support := Finsupp.mem_support_iff.mpr ((eAtom_le tt).mp hz)
  obtain ⟨w,hw,max⟩ := Finset.exists_max_image _ norm ⟨_,mem⟩
  have b := max z mem
  have v := ht.mono b
  have small : Tiny (‖w‖^2) (T^2 - (B d X Y^2 - C d X^2)) := by
    have p : Tiny (‖w‖^2) (T*V) := v.product
      (fun y hy => max y (Finsupp.mem_support_iff.mpr hy))
    rw [show B d X Y = T-V by unfold T; ring]
    convert ((p.add p).sub v.square).add (hc.mono b).square using 1
    ring
  obtain ⟨L,hle,hl,D,hD⟩ := small.error
    (hlt.trans_le (pow_le_pow_left₀ (norm_nonneg _) b 2))
  apply hl.not_ge
  have dom : eAtom (w^2) ≤ S + (T^2 - (B d X Y^2-C d X^2)) := by
    have le := (eAtom_le tt).mpr (Finsupp.mem_support_iff.mp hw)
    rw [sq w,map_mul]
    refine (mul_le_mul le le (eAtom_nonneg _) tt).trans ?_
    rw [← sq,add_sub_left_comm]
    exact le_add_of_nonneg_right (sub_nonneg.mpr loss)
  rw [← Complex.norm_pow]
  refine norm_le_of_moment_re_le (C:=2*n + D)
    ((show 0 < (q:ℝ) by exact_mod_cast hq).trans_le hle) ?_ dom
  intro m hm
  rw [map_add,Complex.add_re,add_mul]
  exact add_le_add ((mom m hm).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle _) (by positivity))) (hD m)

lemma telescoping (X : Profile) {b : ℕ} {P : Profile} (pb : IsProj b P) (i : ℤ) :
    pc i (X*P) - pc (i-2) (X*P) = pc i X - pc (i-2*(b+1:ℤ)) X := by
  have top : P - P*stamp 2 1 = 1 - stamp (2*(b+1:ℤ)) 1 := by
    apply pc_ext; intro j
    rw [map_sub,pc_mul_stamp,mul_one,pb,pb,map_sub,pc_one,pc_stamp]
    simp only [Int.even_iff]
    split_ifs <;> first | omega | simp
  have eq := congrArg (fun A => pc i (X*A)) top
  rwa [mul_sub,mul_sub,map_sub, ← mul_assoc,pc_mul_stamp,map_sub,pc_mul_stamp,
    mul_one,mul_one,mul_one] at eq

/-- A peak at greatest offset b leads to a bound when testing the
product with projective b-space. -/
lemma offset_bound (hq : 0 < q) {b : ℕ} {P : Profile} (pb : IsProj b P)
    {i : ℤ} (hi : i = (d:ℤ)+b ∨ i = (d:ℤ)-b)
    (hz : eAtom z ≤ pc i X)
    (off : ∀ j : ℤ, j < (d:ℤ)-b ∨ (d:ℤ)+b < j → Tiny ‖z‖ (pc j X))
    (g : Test q (d+b) n (X*P) Y) :
    ‖z‖ ^ 2 ≤ q := by
  let m : ℤ := (d+b:ℕ)
  have hc : Tiny ‖z‖ (C m (X*P)) := by
    rw [C,show m-1=m+1-2 by omega,telescoping X pb]
    exact (off _ (by omega)).sub (off _ (by omega))
  rcases hi with h|h
  · rw [show i=m by omega] at hz
    refine g.bound hq (off (m-2*(b+1:ℤ)) (by omega)) (hz.trans ?_) hc
    rw [← sub_le_iff_le_add,← telescoping X pb,B,sub_right_comm (pc m Y),
      sub_le_sub_iff_right,le_sub_iff_add_le]
    exact g.toSectionWL.opposite
  · rw [show i=m+2-2*(b+1:ℤ) by omega] at hz
    refine g.bound hq (off (m+2) (by omega)) (hz.trans ?_) hc
    rw [← sub_le_iff_le_add, ← neg_sub, ← telescoping X pb,add_sub_cancel_right,
      neg_sub,B,sub_le_sub_iff_right,le_sub_iff_add_le]
    exact (pc_line_mul m (X*P)) ▸ g.middle

lemma factor_coeff {i : ℤ} (hz : (pc i (X*Y)).coeff z ≠ 0) :
    ∃ j : ℤ, ∃ x y : ℂ, (pc j X).coeff x ≠ 0 ∧ (pc (i-j) Y).coeff y ≠ 0 ∧ x*y=z := by
  rw [pc_mul,MonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply] at hz
  obtain ⟨j,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  exact ⟨j,factor h⟩

lemma peak (d : ℕ) (hx : ∀ i, 0 ≤ pc i X) {i} (hz : eAtom z ≤ pc i X) :
    ∃ (j : ℤ) (w : ℂ), eAtom w ≤ pc j X ∧ ‖z‖ ≤ ‖w‖ ∧
      (∀ l y, (pc l X).coeff y ≠ 0 → ‖y‖ ≤ ‖w‖) ∧
      ∀ l : ℤ, (j-d).natAbs < (l-d).natAbs → Tiny ‖w‖ (pc l X) := by
  let s := X.coeff.support.sigma (fun j => (pc j X).coeff.support)
  have mem j y : ⟨j,y⟩ ∈ s ↔ (pc j X).coeff y ≠ 0 := by
    simp only [s,Finset.mem_sigma,Finsupp.mem_support_iff,and_iff_right_iff_imp]
    intro h e; exact h (by rw [show pc j X = 0 from e]; rfl)
  have zmem := (mem i z).mpr ((eAtom_le (hx _)).mp hz)
  obtain ⟨a,ha,max⟩ := Finset.exists_max_image s (fun v => ‖v.2‖) ⟨_,zmem⟩
  obtain ⟨⟨j,w⟩,h,max'⟩ := Finset.exists_max_image (s.filter (fun v => ‖v.2‖ = ‖a.2‖))
    (fun v => (v.1-d).natAbs) ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨hm,eq⟩ := Finset.mem_filter.mp h
  refine ⟨j,w,(eAtom_le (hx _)).mpr ((mem j w).mp hm), (max _ zmem).trans_eq eq.symm,
    fun l y h => (max _ ((mem _ _).mpr h)).trans_eq eq.symm, ?_⟩
  intro l lt y hy
  have my := (mem l y).mpr hy
  change ‖w‖ = ‖a.2‖ at eq
  rw [eq]
  exact (max _ my).lt_of_ne
    (fun e => lt.not_ge (max' _ (Finset.mem_filter.mpr ⟨my,e⟩)))

lemma peak_bound (hq : 0 < q)
    (sym : Symm d X) (hx : ∀ i, 0 ≤ pc i X) (neg : ∀ i < 0, pc i X = 0)
    (test : ∀ b ≤ d+d, Even b → ∃ P Y n, IsProj b P ∧ Test q (d+d+b) n (X*X*P) Y)
    {i} (hz : eAtom z ≤ pc i X) :
    ‖z‖ ≤ q := by
  obtain ⟨j,w,hw,zw,max,off⟩ := peak d hx hz
  apply zw.trans
  let a := (j-d).natAbs
  have bound : a ≤ d := by
    by_contra! h
    have e : pc j X = 0 := by
      by_cases lt : j < 0
      · exact neg _ lt
      rw [← sym.eqn,neg _ (by omega),map_zero]
    exact ((eAtom_le (hx _)).mp hw) (by rw [e];rfl)
  obtain ⟨P,Y,n,pb,g⟩ := test (a+a) (by omega) ⟨a,rfl⟩
  have mem : eAtom (w*w) ≤ pc (j+j) (X*X) := by
    rw [map_mul]
    exact (mul_le_mul hw hw (eAtom_nonneg _) (hx _)).trans (coeff_summand_le hx hx j j)
  have one : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  by_cases h : ‖w‖ < 1
  · exact h.le.trans one
  have pos : 0 < ‖w‖ := one_pos.trans_le (not_lt.mp h)
  apply le_trans (show ‖w‖ ≤ ‖w*w‖^2 by
    rw [Complex.norm_mul,← sq, ← pow_mul]
    exact le_self_pow₀ (not_lt.mp h) (by decide))
  refine offset_bound hq pb (by omega) mem ?_ g
  intro l hl u hu
  obtain ⟨i,x,y,hx,hy,rfl⟩ := factor_coeff hu
  rw [Complex.norm_mul,Complex.norm_mul]
  by_cases hi : a < (i-d).natAbs
  · exact (mul_le_mul_of_nonneg_left (max _ _ hy) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right (off _ hi _ hx) pos)
  exact (mul_le_mul_of_nonneg_right (max _ _ hx) (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left (off _ (by omega) _ hy) pos)

end OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity
