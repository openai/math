module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Pair
public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices.DRead

/-!
# Defect relative to an algebra
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices

open CategoryTheory Filter Topology

variable {k : Type} [Field k] {R B C : CommAlgCat.{0} k} {P : Patch R} {A : Atlas R P}
  {s t u : P.Tile} (T : TilePrices A)

open Forms Sites

variable {f : B ⟶ A.F s}

/-- Upper defect: excess after allowing arbitrary domination by base terms. -/
def δ (f : B ⟶ A.F s) (x : Trop k (A.F s)) : ℝ :=
  ⨅ a, T.val s ((x - Trop.map f.hom a) ⊔ 0)

variable {x y : Trop k (A.F s)} {c : ℝ}

lemma le_δ (h : ∀ a, c ≤ T.val s ((x - Trop.map f.hom a) ⊔ 0)) :
    c ≤ T.δ f x := le_ciInf h

lemma δ_nonneg (f : B ⟶ A.F s) (x) : 0 ≤ T.δ f x :=
  T.le_δ (fun _ => (T.val s).nonneg le_sup_right)

lemma δ_le (f : B ⟶ A.F s) (x a) :
    T.δ f x ≤ T.val s ((x - Trop.map f.hom a) ⊔ 0) :=
  ciInf_le ⟨0,Set.forall_mem_range.mpr (fun _ => (T.val s).nonneg le_sup_right)⟩ _

lemma δ_le_of (a) (hy : 0 ≤ y) (h : x ≤ Trop.map f.hom a + y) :
    T.δ f x ≤ T.val s y :=
  (T.δ_le f x a).trans ((T.val s).mono (sup_le (sub_le_iff_le_add'.mpr h) hy))

lemma δ_small (h : T.δ f x < c) :
    ∃ a, T.val s ((x - Trop.map f.hom a) ⊔ 0) < c :=
  exists_lt_of_ciInf_lt h


lemma δ_cap (f : B ⟶ A.F s) (x) : T.δ f x ≤ T.val s (x ⊔ 0) := by
  simpa using T.δ_le f x 0

lemma δ_mono (f : B ⟶ A.F s) : Monotone (T.δ f) := by
  intro x y h
  exact T.le_δ (fun a => (T.δ_le _ _ a).trans ((T.val _).mono (by gcongr)))

lemma δ_base (a) (h : x ≤ Trop.map f.hom a) : T.δ f x ≤ 0 :=
  (T.δ_le f x a).trans (by rw [sup_eq_right.mpr (sub_nonpos.mpr h),map_zero])

lemma δ_add (f : B ⟶ A.F s) (x y) :
    T.δ f (x+y) ≤ T.δ f x + T.δ f y := by
  apply sub_le_iff_le_add.mp
  apply T.le_δ; intro a
  rw [sub_le_comm]
  apply T.le_δ; intro b
  rw [sub_le_iff_le_add',← map_add]
  apply T.δ_le_of (a+b) (add_nonneg le_sup_right le_sup_right)
  rw [map_add,add_add_add_comm]
  exact add_le_add (sub_le_iff_le_add'.mp le_sup_left) (sub_le_iff_le_add'.mp le_sup_left)

lemma δ_sup (f : B ⟶ A.F s) (x y) :
    T.δ f (x ⊔ y) ≤ T.δ f x + T.δ f y := by
  apply sub_le_iff_le_add.mp
  apply T.le_δ; intro a
  rw [sub_le_comm]
  apply T.le_δ; intro b
  rw [sub_le_iff_le_add',← map_add]
  apply T.δ_le_of (a ⊔ b) (add_nonneg le_sup_right le_sup_right)
  rw [Trop.map_sup, sup_add]
  apply sup_le_sup
  · exact sub_le_iff_le_add'.mp (le_sup_left.trans (le_add_of_nonneg_right le_sup_right))
  · exact sub_le_iff_le_add'.mp (le_sup_left.trans (le_add_of_nonneg_left le_sup_right))

lemma δ_scale (f : B ⟶ A.F s) {q : ℚ} (hq : 0 < q) (x) :
    T.δ f (q • x) ≤ q * T.δ f x := by
  rw [← div_le_iff₀' (by exact_mod_cast hq)]
  apply T.le_δ; intro a
  rw [div_le_iff₀' (by exact_mod_cast hq),← Rat.smul_def,← map_smul]
  apply T.δ_le_of (q • a) (smul_nonneg hq.le le_sup_right)
  rw [map_smul,← smul_add]
  exact smul_le_smul_of_nonneg_left (sub_le_iff_le_add'.mp le_sup_left) hq.le

lemma δ_cut (f : B ⟶ A.F s) (x) (h : t ≤ s) :
    T.δ (f ≫ A.res h) (A.resT h x) ≤ T.δ f x := by
  apply T.le_δ; intro a
  refine (T.δ_le _ _ a).trans (le_trans ?_ (T.mono le_sup_right h))
  unfold Atlas.resT
  rw [Trop.map_sup,map_sub,map_zero,← Trop.map_comp]; exact le_rfl

lemma δ_split (f : B ⟶ A.F s) (x) (d : Split s t u) :
    T.δ f x ≤ T.δ (f ≫ A.res d.left) (A.resT d.left x) +
      T.δ (f ≫ A.res d.right) (A.resT d.right x) := by
  apply sub_le_iff_le_add.mp
  apply T.le_δ; intro a
  rw [sub_le_comm]
  apply T.le_δ; intro b
  rw [sub_le_iff_le_add']
  refine (T.δ_le _ _ (a ⊔ b)).trans ?_
  rw [T.split d]
  apply add_le_add <;> apply (T.val _).mono <;> unfold Atlas.resT <;>
    rw [Trop.map_sup,map_zero,map_sub,← Trop.map_comp] <;>
    apply sup_le_sup _ le_rfl <;> apply sub_le_sub_left <;> apply Trop.map_mono
  · exact le_sup_left
  · exact le_sup_right

lemma closed_test {d : Deco C} {g : C ⟶ A.F s} (hg : Wide d g)
    {m} (hm : d.Trusted m) (f : B ⟶ A.F s) (y : Trop k (A.F s)) :
    m.Closed {x | T.δ f (Trop.pair k (g x) - y) ≤ 0} := by
  apply T.closed hg hm
  intro x
  exact ⟨(Trop.pair k (g x)-y) ⊔ 0, fun z t h e =>
    (T.δ_split _ _ (split_cut h)).trans (add_le_add
      ((T.δ_cap _ _).trans (by unfold Atlas.resT; rw [Trop.map_sup,map_zero]))
      (le_trans (by
        unfold Atlas.resT
        rw [map_sub,map_sub,Trop.map_pair,Trop.map_pair]
        exact (congrArg (fun a => T.δ _ (Trop.pair k a - _)) e).le) (T.δ_cut ..)))⟩

open Trop (pair)

lemma pair_induction (P : Trop k B → Prop)
    (mono : ∀ x y, P y → x ≤ y → P x)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (hp : ∀ b, P (pair k b)) (x) : P x := by
  obtain ⟨_,_,h⟩ := Trop.exists_abs_le_sum_pair x
  exact mono x _ (Finset.sum_induction _ P add zero (fun _ _ => hp _)) ((le_abs_self x).trans h)

lemma denom {i : B ⟶ C} {a} (hi : IsPrincipal i.op a)
    {D : CommAlgCat.{0} k} {f : B ⟶ D} {g : C ⟶ D} (sq : i ≫ g = f)
    {z} (e : f a * z = 1) (x) :
    ∃ b, ∃ (n : ℕ), Trop.map g.hom x ≤ Trop.map f.hom b + n • pair k z := by
  induction x using pair_induction with
  | mono _ _ h hx => obtain ⟨_,_,h⟩ := h; exact ⟨_,_,(Trop.map_mono _ hx).trans h⟩
  | zero => exact ⟨0,0,by simp⟩
  | add _ _ h h' =>
    obtain ⟨b,n,h⟩ := h
    obtain ⟨c,m,h'⟩ := h'
    refine ⟨b+c,n+m,?_⟩
    rw [map_add,map_add,add_smul,add_add_add_comm (Trop.map _ _)]
    exact add_le_add h h'
  | hp b =>
    let := i.hom.toRingHom.toAlgebra
    have : IsLocalization.Away a C := hi
    obtain ⟨n,x,h⟩ := IsLocalization.Away.surj a b
    have hx := congrArg g (show b * (i a)^n = i x from h)
    rw [map_mul,map_pow,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,sq] at hx
    have hb : g b = f x * z^n := by rw [← hx,mul_assoc,← mul_pow,e,one_pow,mul_one]
    refine ⟨pair k x,n,?_⟩
    rw [Trop.map_pair,Trop.map_pair,← Trop.pair_pow]
    change pair k (g b) ≤ _
    rw [hb]; exact Trop.pair_mul_le ..

/-- Elements paying a fixed denominator exponent form an additive subgroup. -/
def club (f : B ⟶ A.F s) (g : C ⟶ A.F s) (z : A.F s) (n : ℕ) : AddSubgroup C where
  carrier := {x | T.δ f (pair k (g x) - n • pair k z) ≤ 0}
  zero_mem' := by
    simp only [Set.mem_ofPred,map_zero,Trop.pair_zero]
    exact T.δ_base 0 (by simpa using nsmul_nonneg (Trop.pair_nonneg k z) n)
  add_mem' := by
    intro x y hx hy; simp only [Set.mem_ofPred] at *
    apply le_trans _ (add_nonpos hx hy)
    apply le_trans _ (T.δ_sup ..)
    apply T.δ_mono
    rw [map_add, ← sup_sub]
    exact sub_le_sub_right (Trop.pair_add_le_sup ..) _
  neg_mem' := by
    intro x hx; simpa using hx

variable {d : Deco C} {g : C ⟶ A.F s} {i : B ⟶ C} {a : B}

/-- A single denominator exponent for a packed list. -/
lemma club_pack (hg : Wide d g) (hi : IsPrincipal i.op a) (sq : i ≫ g = f)
    {z} (e : f a * z = 1) {m} (hm : d.Trusted m) {x : ℕ → C} (hx : m.Packable x) :
    ∃ n, ∀ j, x j ∈ T.club f g z n := by
  obtain ⟨_,hx⟩ := hx
  have hW (c : C) : ∃ n, c ∈ T.club f g z n := by
    obtain ⟨b,n,h⟩ := denom hi sq e (pair k c)
    rw [Trop.map_pair] at h
    exact ⟨n,T.δ_base b (sub_le_iff_le_add.mpr h)⟩
  obtain ⟨n,_,_,h⟩ := hx.baire (fun n => T.club f g z n) hW (fun _ => T.closed_test hg hm _ _)
  refine ⟨n,fun j => ?_⟩
  obtain ⟨_,_,_,_,hu,eqn⟩ := h j
  rw [eqn]
  exact sum_mem (fun l _ => sub_mem (hu l).1 (hu l).2)

lemma δ_club {z} {n} {x : C} (h : ∀ j : ℕ, x^j ∈ T.club f g z n) :
    T.δ f (pair k (g x)) ≤ 0 := by
  by_contra! hp
  let c := T.δ f (n • pair k z)
  let b := T.δ f (pair k (g x))
  obtain ⟨j,hj⟩ := exists_nat_gt (c/b)
  have jp : 0 < j := by
    have := lt_of_le_of_lt (div_nonneg (T.δ_nonneg ..) hp.le) hj
    exact_mod_cast this
  have hx : T.δ f (pair k (g (x^j))-n • pair k z) ≤ 0 := h j
  rw [map_pow,Trop.pair_pow] at hx
  have hz : T.δ f (j • pair k (g x)) ≤ c := by
    simpa using (T.δ_add f _ _).trans (add_le_add_left hx c)
  have hh := T.δ_scale f (q := (j:ℚ)⁻¹) (by positivity) (j • pair k (g x))
  conv_lhs at hh => rw [← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ (by positivity)]
  rw [Rat.cast_inv,Rat.cast_natCast,← div_eq_inv_mul,le_div_iff₀' (by positivity)] at hh
  exact not_lt_of_ge (hh.trans hz) ((div_lt_iff₀ hp).mp hj)

lemma δ_pb (hg : Wide d g) (hi : IsPrincipal i.op a) (sq : i ≫ g = f)
    {x : C} (hx : x ∈ d.pb) : T.δ f (pair k (g x)) ≤ 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with h | ⟨m,hm,h⟩
    · have hp := Trop.pair_pow k (g x) 2
      rw [pow_two,← map_mul,h.eq,two_smul] at hp
      exact T.δ_base 0 (by
        rw [map_zero]
        exact (add_left_cancel (hp.symm.trans (add_zero _).symm)).le)
    · have hu : IsUnit (f a) := sq ▸ hi.map_unit.map g.hom
      obtain ⟨_,h⟩ := T.club_pack hg hi sq hu.mul_val_inv hm h
      exact T.δ_club h
  | algebraMap r =>
    rw [show g (algebraMap k C r) = _ from g.hom.commutes r]
    exact T.δ_base 0 (by simp)
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (T.δ_mono _ (Trop.pair_add_le ..)).trans ((T.δ_add ..).trans (add_nonpos hx hy))
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact (T.δ_mono _ (Trop.pair_mul_le ..)).trans ((T.δ_add ..).trans (add_nonpos hx hy))

lemma δ_pb_term (hg : Wide d g) (hi : IsPrincipal i.op a) (sq : i ≫ g = f)
    (x : Trop k d.Pb) : T.δ f (Trop.map (d.inc ≫ g).hom x) ≤ 0 := by
  induction x using pair_induction with
  | mono x y hy h => exact (T.δ_mono _ (Trop.map_mono _ h)).trans hy
  | zero => exact T.δ_base 0 (by simp)
  | add x y hx hy => rw [map_add]; exact (T.δ_add ..).trans (add_nonpos hx hy)
  | hp b => rw [Trop.map_pair]; exact T.δ_pb hg hi sq b.property
end OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices
