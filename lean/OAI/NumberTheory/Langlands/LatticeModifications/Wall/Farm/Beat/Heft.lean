module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Beat
import OAI.NumberTheory.Langlands.AG.QIdeal.Radicals

/-! # Vertical valuation inequalities -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
open _root_.CategoryTheory AG Space Filter

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Farm O}

namespace Beat

def Heft (I : QIdeal X.space) : Prop :=
  I.FG ∧ I.vanishing ⊆ X.param.sec.zeroSet

def timebar (X : Farm O) : QIdeal X.space := QIdeal.spanOne X.param.sec

lemma vanishing_timebar (X : Farm O) : (timebar X).vanishing = X.param.sec.zeroSet :=
  van_one _

lemma heft_timebar : Heft (timebar X) := ⟨QIdeal.fg_spanOne _, (vanishing_timebar _).le⟩

lemma timebar_price (z : X.param.Touch) : X.testVal (timebar X) z = 1 := by
  rw [testVal,timebar,QIdeal.val_spanOne]
  exact (z.A.vIdeal_span z.hx).trans z.norm

variable {I J : QIdeal X.space} (z : X.param.Touch)

lemma nonneg (I) : 0 ≤ X.testVal I z := z.A.vIdeal_nonneg _

lemma center : z.center ∈ X.param.sec.zeroSet := by
  rw [← vanishing_timebar]
  change (timebar X).val z.x ≤ IsLocalRing.maximalIdeal _
  apply IsLocalRing.le_maximalIdeal
  intro e
  have := timebar_price z
  rw [testVal,e,z.A.vIdeal_top] at this
  exact zero_ne_one this

lemma free (h : z.center ∉ I.vanishing) : X.testVal I z = 0 := by
  have : I.val z.x = ⊤ := not_not.mp (fun ne => h (IsLocalRing.le_maximalIdeal ne))
  rw [testVal,this,z.A.vIdeal_top]
lemma Heft.nz (h : Heft I) : I.val z.x ≠ ⊥ := by
  exact VHeight.ofIdeal_ne h.2 z.A z.x z.hx

variable [ChartedAPI R.k] in
lemma Heft.bound (h : Heft J) (c : Charted X.space)
    (sub : I.vanishing ⊆ J.vanishing) (M : ℝ) {u : ℝ} (pu : 0 < u) :
    ∀ᶠ K in atTop, ∀ z, M * X.testVal I z ≤ K * (u * X.testVal J z) := by
  obtain ⟨b,p,r⟩ := QIdeal.valuation_domination c h.1 sub
  filter_upwards [eventually_ge_atTop (max M 0 * b / u)] with K k z
  have g := (div_le_iff₀ pu).mp k
  calc
    _ ≤ max M 0 * X.testVal I z :=
      mul_le_mul_of_nonneg_right (le_max_left ..) (nonneg ..)
    _ ≤ max M 0 * (b * X.testVal J z) :=
      mul_le_mul_of_nonneg_left (r z.A z.x (h.nz z)) (le_max_right ..)
    _ ≤ _ := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right g (nonneg ..)

lemma van_sup (I J : QIdeal X.space) :
    (I ⊔ J).vanishing = I.vanishing ∩ J.vanishing := by
  ext x; cases x; simp only [QIdeal.mem_vanishing,QIdeal.val_sup,sup_le_iff,Set.mem_inter_iff]

lemma sup_or : X.testVal (I ⊔ J) z = X.testVal I z ∨ X.testVal (I ⊔ J) z = X.testVal J z := by
  unfold testVal
  rw [QIdeal.val_sup]
  rcases total_of (· ≤ ·) (I.val z.x) (J.val z.x) with le|le
  · exact .inr (congrArg _ (sup_eq_right.mpr le))
  · exact .inl (congrArg _ (sup_eq_left.mpr le))

lemma add_price (p : Heft I) (q : Heft J) :
    X.testVal (I * J) z = X.testVal I z + X.testVal J z := by
  obtain ⟨x,n,e⟩ := z.A.exists_gen (p.1 z.x) (p.nz z)
  obtain ⟨y,m,g⟩ := z.A.exists_gen (q.1 z.x) (q.nz z)
  unfold testVal
  rw [QIdeal.val_mul,e,g,Ideal.span_singleton_mul_span_singleton,z.A.vIdeal_span (mul_ne_zero n m),
    z.A.vIdeal_span n,z.A.vIdeal_span m,z.A.ι_mul,
    z.A.val_mul (z.A.ι_eq_zero.not.mpr n) (z.A.ι_eq_zero.not.mpr m)]

variable {α : Type*}

lemma roll {s : Set α} (fs : s.Finite) (g : α → QIdeal X.space)
    (h : ∀ i ∈ s, Heft (g i)) :
    ∃ (I : QIdeal X.space) (M : ℝ), Heft I ∧ (∀ i ∈ s, (g i).vanishing ⊆ I.vanishing) ∧
      0 < M ∧ ∀ z, 0 < X.testVal I z →
        ∃ i ∈ s, X.testVal I z ≤ M * X.testVal (g i) z := by
  induction s,fs using Set.Finite.induction_on with
  | empty =>
    refine ⟨⊤,1,⟨QIdeal.fg_top, ?_⟩, by simp, zero_lt_one, ?_⟩
    · intro x
      cases x with
      | point A x p =>
        intro h
        exact (p.isPrime.ne_top (top_le_iff.mp h)).elim
    · intro z
      change 0 < z.A.vIdeal ⊤ → _
      rw [z.A.vIdeal_top]
      exact fun hz => (lt_irrefl _ hz).elim
  | @insert i s _ _ ih =>
    have u := h i (Set.mem_insert ..)
    obtain ⟨I,M,v,w,pos,l⟩ := ih fun j hj => h j (Set.mem_insert_of_mem _ hj)
    have eq : (g i * I).vanishing = (g i).vanishing ∪ I.vanishing := by
      apply compl_injective; rw [Set.compl_union]; exact QIdeal.good_mul ..
    refine ⟨g i * I,max 2 (2 * M),⟨u.1.mul v.1,by rw [eq]; exact Set.union_subset u.2 v.2⟩,?_,
      (by norm_num : (0:ℝ) < 2).trans_le (le_max_left ..),?_⟩
    · rw [eq]
      rintro j (rfl|hj)
      · exact Set.subset_union_left
      · exact (w j hj).trans Set.subset_union_right
    · intro z
      rw [add_price z u v]
      intro p
      rcases le_total (X.testVal I z) (X.testVal (g i) z) with e|e
      · exact ⟨i,Set.mem_insert ..,le_trans (by linarith only [e])
          (mul_le_mul_of_nonneg_right (le_max_left ..) (nonneg ..))⟩
      · obtain ⟨j,hj,b⟩ := l z (by linarith only [p,e])
        exact ⟨j,Set.mem_insert_of_mem _ hj,le_trans (by linarith only [e,b])
          (mul_le_mul_of_nonneg_right (le_max_right ..) (nonneg ..))⟩

lemma covering [ChartedAPI R.k] (c : Charted X.space)
    {s : Set α} (fs : s.Finite)
    {g : α → QIdeal X.space} (h : ∀ i ∈ s, Heft (g i))
    (cov : ∀ x ∈ I.vanishing, ∃ i ∈ s, x ∈ (g i).vanishing) (N : ℝ) :
    ∀ᶠ K in atTop, ∀ z, 0 < N * X.testVal I z →
      ∃ i ∈ s, N * X.testVal I z ≤ K * X.testVal (g i) z := by
  obtain ⟨P,M,p,w,m,f⟩ := roll fs g h
  have e : I.vanishing ⊆ P.vanishing := by
    intro x hx
    obtain ⟨i,hi,mem⟩ := cov x hx
    exact w i hi mem
  filter_upwards [p.bound c e N (inv_pos.mpr m),eventually_ge_atTop (0:ℝ)] with K k pk z hp
  specialize k z
  obtain ⟨i,hi,q⟩ := f z (pos_of_mul_pos_right (pos_of_mul_pos_right (hp.trans_le k) pk)
    (inv_pos.mpr m).le)
  exact ⟨i,hi,k.trans (mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ m).mpr q) pk)⟩

end Beat
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm
