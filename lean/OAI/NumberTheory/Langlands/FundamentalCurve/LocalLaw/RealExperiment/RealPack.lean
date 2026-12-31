module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RealExperiment.RealTrial
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Gluing

/-!
# Cloning and packing for finite trials
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology _root_.MeasureTheory
open scoped ENNReal Pointwise

variable {D : Type} [Group D] [MetricSpace D] [MeasurableSpace D] [Setup D]
  [BallGeometry D] [AtInfinity D]

namespace RealExperiment

variable (E : RealExperiment D)
variable {I J K : Type} [Finite I] [Finite J] [Finite K]

def fare (u : (E.trial I).space) (i j : I) (x : D) := (E.fee i j u x).toReal

lemma fare_cont (i j : I) :
    Continuous (fun p : _ × D => E.fare p.1 i j p.2) :=
  continuous_iff_continuousAt.mpr fun p =>
    (ENNReal.tendsto_toReal (E.fee_fin i j p.1 p.2).ne).comp ((E.continuity i j).tendsto p)

lemma fare_at (i j : I) (x : D) : Continuous (fun u => E.fare u i j x) :=
  (E.fare_cont i j).comp (continuous_id.prodMk continuous_const)

variable (u : (E.trial I).space)

lemma ofReal_fare (i j) (x : D) : ENNReal.ofReal (E.fare u i j x) = E.fee i j u x :=
  ENNReal.ofReal_toReal (E.fee_fin i j u x).ne

lemma fare_self (i : I) : E.fare u i i 1 = 0 := by
  unfold fare fee
  rw [(E.rt u).same_zero i, ENNReal.toReal_zero]

lemma fare_nonneg (i j) (x : D) : 0 ≤ E.fare u i j x := ENNReal.toReal_nonneg

lemma fare_bound (i j) (x : D) : E.fare u i j x ≤ 1 + radial x := by
  refine (ENNReal.ofReal_le_ofReal_iff (add_nonneg zero_le_one (radial_pos x).le)).mp ?_
  rw [ofReal_fare, ENNReal.ofReal_add zero_le_one (radial_pos x).le, ENNReal.ofReal_one]
  exact E.bound ..

lemma fare_rev (i j : I) (x : D) :
    E.fare u i j x = radial x * E.fare u j i x⁻¹ := by
  unfold fare fee
  rw [(E.rt u).flipE,radius,ENNReal.toReal_mul,ENNReal.toReal_ofReal (radial_pos _).le]

lemma fare_symm (i j : I) : E.fare u i j 1 = E.fare u j i 1 := by
  simpa using E.fare_rev u i j 1

lemma fare_tri (i j k : I) (x y : D) :
    E.fare u i k (x*y) ≤ E.fare u i j x + radial x * E.fare u j k y := by
  have p := mul_nonneg (radial_pos x).le (E.fare_nonneg u j k y)
  have q := E.fare_nonneg u i j x
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg q p),
    ENNReal.ofReal_add q p, ENNReal.ofReal_mul (radial_pos _).le]
  simp_rw [ofReal_fare]
  exact (E.rt u).stepE ..

lemma fare_dist_tri (i j k : I) :
    E.fare u i k 1 ≤ E.fare u i j 1 + E.fare u j k 1 := by
  simpa using E.fare_tri u i j k 1 1

lemma fare_lip (i j i' j' : I) (x : D) :
    E.fare u i j x ≤ E.fare u i i' 1 + (E.fare u i' j' x + radial x * E.fare u j' j 1) := by
  have h := E.fare_tri u i i' j 1 x
  rw [one_mul,radial_one,one_mul] at h
  exact h.trans (add_le_add le_rfl (by simpa using E.fare_tri u i' j' j x 1))

lemma fare_dup (i j i' j' : I)
    (hi : E.fare u i i' 1 = 0) (hj : E.fare u j j' 1 = 0) :
    E.fare u i j = E.fare u i' j' := by
  funext x
  apply le_antisymm
  · simpa [hi,E.fare_symm u j' j,hj] using E.fare_lip u i j i' j' x
  · simpa [hj,E.fare_symm u i' i,hi] using E.fare_lip u i' j' i j x

lemma project (f : J ↪ I) :
    ∃ v, ∀ i j, E.fare v i j = E.fare u (f i) (f j) := by
  obtain ⟨v,h⟩ := E.ordinary.restrict (fun _ => zero_lt_one)
    (x := fun _ => 1) f (fun _ => rfl) u
  exact ⟨v, fun i j => congrArg (fun m x => (costE m x).toReal) (h i j)⟩

lemma combine (v : (E.trial J).space) (f : I ↪ K) (g : J ↪ K)
    (hd : (range f ∩ range g).Subsingleton) :
    ∃ w, (∀ i j, E.fare w (f i) (f j) = E.fare u i j) ∧
      (∀ i j, E.fare w (g i) (g j) = E.fare v i j) := by
  obtain ⟨w,h,k⟩ := E.ordinary.join (fun _ => zero_lt_one)
    f g (fun _ => rfl) (fun _ => rfl) hd u v
  exact ⟨w, fun i j => congrArg (fun m x => (costE m x).toReal) (h i j),
    fun i j => congrArg (fun m x => (costE m x).toReal) (k i j)⟩

lemma copies (f : J → I) (s : Finset J) :
    ∃ w : (E.trial (I ⊕ ↥s)).space, (∀ i j, E.fare w (.inl i) (.inl j) = E.fare u i j) ∧
      ∀ i : ↥s, E.fare w (.inr i) (.inl (f i)) 1 = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let e : I ⊕ ↥(∅ : Finset J) ↪ I :=
      ⟨Sum.elim id isEmptyElim, by
        rintro (_|i) (_|j)
        · exact fun e => congrArg Sum.inl e
        · exact isEmptyElim j
        · exact isEmptyElim i
        · exact isEmptyElim i⟩
    obtain ⟨v,h⟩ := E.project u e
    exact ⟨v,fun i j => h _ _,isEmptyElim⟩
  | @insert j s n ih =>
    obtain ⟨w,a,b⟩ := ih
    obtain ⟨v,c⟩ := E.clone
    have cz : E.fare v 0 1 1 = 0 := by rw [fare,c,ENNReal.toReal_zero]
    let emb (i : ↥s) : ↥(insert j s) := ⟨i,Finset.mem_insert_of_mem i.property⟩
    let h : I ⊕ ↥s ↪ I ⊕ ↥(insert j s) :=
      Function.Embedding.sumMap (.refl _) ⟨emb, fun _ _ e =>
        Subtype.ext (congrArg (fun i : ↥(insert j s) => i.val) e)⟩
    let g : Fin 2 ↪ I ⊕ ↥(insert j s) :=
      ⟨![Sum.inr ⟨j,Finset.mem_insert_self ..⟩,Sum.inl (f j)], by
        intro i k; fin_cases i <;> fin_cases k <;> simp⟩
    have hd : (range h ∩ range g).Subsingleton := by
      refine subsingleton_singleton (a := Sum.inl (f j)) |>.anti ?_
      rintro _ ⟨⟨i,e⟩,k,rfl⟩
      fin_cases k
      · cases i with
        | inl => cases e
        | inr i =>
          have eq : i.val = j := congrArg Subtype.val (Sum.inr.inj e)
          exact (n (by rw [← eq]; exact i.property)).elim
      · rfl
    obtain ⟨z,hz,gz⟩ := E.combine w v h g hd
    refine ⟨z, fun i k => (hz (.inl i) (.inl k)).trans (a i k), ?_⟩
    rintro ⟨k,hk⟩
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact (congrFun (gz 0 1) 1).trans cz
    · exact (congrFun (hz (.inr ⟨k,hk⟩) (.inl (f k))) 1).trans (b ⟨k,hk⟩)

lemma reindex (f : J → I) :
    ∃ v, ∀ i j, E.fare v i j = E.fare u (f i) (f j) := by
  let := Fintype.ofFinite J
  obtain ⟨w,h,c⟩ := E.copies u f Finset.univ
  let g : J ↪ (I ⊕ ↥(Finset.univ : Finset J)) :=
    ⟨fun j => Sum.inr ⟨j,Finset.mem_univ _⟩, fun _ _ e => congrArg Subtype.val (Sum.inr.inj e)⟩
  obtain ⟨v,a⟩ := E.project w g
  exact ⟨v,fun i j => (a i j).trans
    ((E.fare_dup w _ _ _ _ (c _) (c _)).trans (h (f i) (f j)))⟩

lemma expect_project (f : J ↪ I) {g : (J → J → D → ℝ) → ℝ} (cg : Continuous g) :
    (E.trial I).mean.expect (fun v => g (fun i j => E.fare v (f i) (f j))) =
    (E.trial J).mean.expect (fun v => g (E.fare v)) := by
  refine (E.ordinary.expect_pad (fun _ => zero_lt_one) f (fun _ => rfl)
    (cg.comp (continuous_pi fun _ => continuous_pi fun _ => continuous_pi fun _ =>
      E.fare_at ..)) (fun v w h => ?_)).symm
  change g (E.fare v) = _
  exact congrArg g (funext fun i => funext fun j =>
    congrArg (fun m x => (costE m x).toReal) (h i j))

/-- Independence when the factors depend only on indicated subarrays. -/
lemma expect_indep {f g : (E.trial I).space → ℝ} {S T : Set I} (hd : (S ∩ T).Subsingleton)
    (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ x y, (∀ i ∈ S, ∀ j ∈ S, E.fare x i j = E.fare y i j) → f x = f y)
    (hg : ∀ x y, (∀ i ∈ T, ∀ j ∈ T, E.fare x i j = E.fare y i j) → g x = g y) :
    (E.trial I).mean.expect (fun v => f v * g v) =
    (E.trial I).mean.expect f * (E.trial I).mean.expect g :=
  Edges.Glue.indep (E.ordinary.glue _ (fun _ => zero_lt_one))
    (E.ordinary.good _ (fun _ => zero_lt_one)) hd cf cg
    (fun x y h => hf x y (fun i hi j hj => congrArg (fun m x => (costE m x).toReal) (h i hi j hj)))
    (fun x y h => hg x y (fun i hi j hj => congrArg (fun m x => (costE m x).toReal) (h i hi j hj)))

def oneMean (f : ℝ → ℝ) :=
  (E.trial (Fin 2)).mean.expect (fun v => f (E.fare v 0 1 1))

lemma expect_one (i j : I) (ne : i ≠ j) {f : ℝ → ℝ} (cf : Continuous f) :
    (E.trial I).mean.expect (fun v => f (E.fare v i j 1)) = E.oneMean f :=
  E.expect_project
    (⟨![i,j], by intro k l; fin_cases k <;> fin_cases l <;> simp [ne,Ne.symm ne]⟩ : Fin 2 ↪ I)
    (g := fun e => f (e 0 1 1)) (cf.comp (by fun_prop))

lemma oneMean_pos {f : ℝ → ℝ} (cf : Continuous f) (nn : 0 ≤ f) (p : 0 < f 0) :
    0 < E.oneMean f := by
  obtain ⟨w,h⟩ := E.clone
  exact (E.trial _).full _ (cf.comp (E.fare_at ..)) (fun _ => nn _)
    ⟨w,show 0 < f (E.fare w 0 1 1) by simpa [fare,h]⟩

lemma conditioned {F : (E.trial I).space → ℝ} {f : ℝ → ℝ} {S : Set I}
    (cf : Continuous f) (cF : Continuous F)
    (hF : ∀ x y, (∀ i ∈ S, ∀ j ∈ S, E.fare x i j = E.fare y i j) → F x = F y)
    {i j : I} (hi : i ∈ S) (hj : j ∉ S) :
    (E.trial I).mean.expect (fun v => F v * f (E.fare v i j 1)) =
      (E.trial I).mean.expect F * E.oneMean f := by
  rw [← E.expect_one i j (by rintro rfl; contradiction) cf]
  refine E.expect_indep (T := {i,j}) ?_ cF (cf.comp (E.fare_at ..)) hF
    (fun x y h => congrArg f (congrFun (h i (by simp) j (by simp)) _))
  refine (subsingleton_singleton (a := i)).anti ?_
  rintro k ⟨n,rfl|e⟩
  · rfl
  · rw [mem_singleton_iff] at e
    exact (hj (e ▸ n)).elim

private lemma sep_factor {a : ℝ} (h : Pairwise (fun i j => a < E.fare u i j 1)) :
    ∃ F : (I → I → D → ℝ) → ℝ, Continuous F ∧ 0 ≤ F ∧ 0 < F (E.fare u) ∧
      ∀ v, F v ≠ 0 → Pairwise (fun i j => a < v i j 1) := by
  let P := {p : I × I // p.1 ≠ p.2}
  let := Fintype.ofFinite P
  refine ⟨fun x => ∏ p : P, max (x p.val.1 p.val.2 1 - a) 0,
    by fun_prop,fun _ => Finset.prod_nonneg fun _ _ => le_max_right ..,
    Finset.prod_pos (fun p _ => lt_max_of_lt_left (sub_pos.mpr (h p.property))),?_⟩
  intro v ne i j hij
  by_contra! no
  exact ne (Finset.prod_eq_zero (Finset.mem_univ (⟨(i,j),hij⟩ : P))
    (max_eq_right (sub_nonpos.mpr no)))

lemma packed_bound {n : ℕ} (u : (E.trial (Fin n)).space) {r : ℝ}
    (h : Pairwise (fun i j => r+r < E.fare u i j 1))
    {f : ℝ → ℝ} (cf : Continuous f) (b : ∀ x, f x ≤ 1)
    (s : ∀ x, f x ≠ 0 → x ≤ r) :
    n * E.oneMean f ≤ 1 := by
  obtain ⟨F,cF,nF,pF,hF⟩ := E.sep_factor u h
  let I := Option (Fin n)
  let a : Fin n ↪ I := ⟨some,Option.some_injective _⟩
  let g (v : (E.trial I).space) := F (fun i j => E.fare v (a i) (a j))
  have cg : Continuous g := cF.comp (continuous_pi fun _ => continuous_pi fun _ =>
    continuous_pi fun _ => E.fare_at ..)
  let m := (E.trial I).mean
  have pos : 0 < m.expect g := by
    unfold m g
    rw [E.expect_project a cF]
    exact (E.trial _).full _ (cF.comp (continuous_pi fun _ => continuous_pi fun _ =>
      continuous_pi fun _ => E.fare_at ..)) (fun _ => nF _) ⟨u,pF⟩
  apply le_of_mul_le_mul_left _ pos
  let q (i : Fin n) (v) := f (E.fare v (a i) none 1)
  have e (i) : m.expect (fun v => g v * q i v) = m.expect g * E.oneMean f :=
    E.conditioned (S := range a) cf cg
      (fun x y h => congrArg F (funext fun i => funext fun j =>
        h _ ⟨i,rfl⟩ _ ⟨j,rfl⟩)) ⟨i,rfl⟩ (by rintro ⟨_,h⟩; cases h)
  rw [mul_one]
  calc
    _ = m.expect (fun v => ∑ i, g v * q i v) := by
      rw [Mean.expect_sum]
      simp_rw [e]
      simp [mul_left_comm (m.expect g) (n:ℝ)]
    _ ≤ _ := by
      refine m.mono (continuous_finsetSum _ (fun _ _ => cg.mul (cf.comp (E.fare_at ..)))) cg
        (fun v => ?_)
      rw [← Finset.mul_sum]
      by_cases z : g v = 0
      · simp [z]
      refine mul_le_of_le_one_right (nF _) ?_
      by_cases l : ∀ i, q i v = 0
      · simp [l]
      obtain ⟨i,p⟩ := not_forall.mp l
      rw [Finset.sum_eq_single i]
      · exact b _
      · intro j _ ne
        by_contra pj
        apply (hF _ z ne).not_ge
        exact (E.fare_dist_tri v _ none _).trans (add_le_add (s _ pj)
          ((E.fare_symm v ..).trans_le (s _ p)))
      · simp

lemma no_pack {a : ℝ} (ha : 0 < a) :
    ∃ n : ℕ, ∀ u : (E.trial (Fin n)).space, ¬ Pairwise (fun i j => a < E.fare u i j 1) := by
  let f x := min (max 0 (a/2-x)) 1
  have c : Continuous f := by unfold f; fun_prop
  have p := E.oneMean_pos c (fun x => le_min (le_max_left ..) zero_le_one)
    (by simp [f,ha])
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / E.oneMean f)
  refine ⟨n,fun u h => ((div_lt_iff₀ p).mp hn).not_ge ?_⟩
  refine E.packed_bound (r:=a/2) u (by simpa using h) c (fun _ => min_le_right ..)
    (fun x hx => ?_)
  by_contra! l
  exact hx (by simp [f,max_eq_left (sub_nonpos.mpr l.le)])

end RealExperiment

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
