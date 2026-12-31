module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RealExperiment.OrbitKernel.RootCondition

/-!
# Recovering the law from anchored clone kernels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology _root_.MeasureTheory
open scoped ENNReal Pointwise

variable {D : Type} [Group D] [MetricSpace D] [MeasurableSpace D] [Setup D]
  [BallGeometry D] [AtInfinity D]

namespace RealExperiment.OrbitKernel

variable {E : RealExperiment D} {G : Type} [Group G] [TopologicalSpace G]
variable {O : E.OrbitKernel G}
variable {I J K : Type} [Finite I] [Finite J] [Finite K]

variable {m : Mean (I → G)} (h : O.Calibrated m)

include h in
lemma Calibrated.eval {F : Rec D I → ℝ} (c : Continuous F) :
    m.expect (fun y => F (O.record y)) = (E.trial I).mean.expect (fun u => F (E.fare u)) := by
  let a := (E.trial I).mean.expect (fun u => F (E.fare u))
  let B (r : Rec D (Empty ⊕ I)) := F (extract Sum.inr r) - a
  have q : Centered E B := by
    intro A _ e W cw hw
    let f (u : (E.trial (A ⊕ I)).space) := F (extract Sum.inr (E.fare u))
    change (E.trial _).mean.expect (fun u => W u * (f u - a)) = _
    simp_rw [mul_sub,Mean.expect_sub,Mean.expect_mul_const]
    have cf : Continuous f := c.comp ((extract_cont Sum.inr).comp
      (continuous_pi fun _ => continuous_pi fun _ => continuous_pi fun _ => E.fare_at ..))
    have eq : (E.trial _).mean.expect f = a := E.expect_project .inr c
    rw [← eq, sub_eq_zero]
    refine E.expect_indep (S:=range Sum.inl) (T:=range Sum.inr)
      (by rintro _ ⟨⟨_,rfl⟩,_,he⟩; cases he) cw cf ?_ ?_
    · intro u v l; exact hw u v
        (funext fun i => funext fun j => l _ ⟨i,rfl⟩ _ ⟨j,rfl⟩)
    · intro u v l
      exact congrArg F (funext fun i => funext fun j => l _ ⟨i,rfl⟩ _ ⟨j,rfl⟩)
  have r : m.expect (fun y => F (O.record y) - a) = 0 :=
    h ((c.comp (extract_cont Sum.inr)).sub continuous_const) q Empty.elim
  rw [Mean.expect_sub, Mean.expect_const, sub_eq_zero] at r
  exact r

variable (E) {f : ℝ → ℝ}

private lemma cond_product (cf : Continuous f) (e : I → J)
    (W : (E.trial (J ⊕ I)).space → ℝ) (cw : Continuous W)
    (hw : ∀ u v, extract Sum.inl (E.fare u) = extract Sum.inl (E.fare v) → W u = W v)
    (s : Finset I) :
    (E.trial _).mean.expect (fun u => W u * ∏ i ∈ s, f (E.fare u (.inl (e i)) (.inr i) 1)) =
    (E.trial _).mean.expect W * E.oneMean f ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi,pow_succ, ← mul_assoc, ← ih]
    simp_rw [Finset.prod_insert hi, mul_left_comm (W _)]
    -- want f last
    let g u := W u * ∏ j ∈ s, f (E.fare u (.inl (e j)) (.inr j) 1)
    change (E.trial _).mean.expect (fun u => f (E.fare u (.inl (e i)) (.inr i) 1) * g u) =
      (E.trial _).mean.expect g * _
    simp_rw [mul_comm _ (g _)]
    have cg : Continuous g :=
      cw.mul (continuous_finsetProd s (fun _ _ => cf.comp (E.fare_at ..)))
    let S := ({Sum.inr i} : Set (J ⊕ I))ᶜ
    have l (j) : Sum.inl j ∈ S := by simp [S]
    refine E.conditioned (S:=S) cf cg ?_ (l _) (by simp [S])
    intro u v eq
    exact congrArg₂ (·*·)
      (hw u v (funext fun _ => funext fun _ => eq _ (l _) _ (l _)))
      (Finset.prod_congr rfl fun j hj => congrArg f (congrFun
        (eq _ (l _) _ (show Sum.inr j ∈ S from
          fun e' => hi ((Sum.inr.inj (mem_singleton_iff.mp e')) ▸ hj))) _))

variable {E}

include h in
lemma Calibrated.mass (cf : Continuous f) (s : Finset I) (x : I → G) :
    m.expect (fun y => ∏ i ∈ s, f (O.k (x i) (y i) 1)) = E.oneMean f ^ s.card := by
  let F (r : Rec D (I ⊕ I)) :=
    (∏ i ∈ s, f (r (.inl i) (.inr i) 1)) - E.oneMean f ^ s.card
  have c : Continuous F := by unfold F; fun_prop
  have q : Centered E F := by
    intro A _ e W cw hw
    unfold F
    simp_rw [mul_sub,Mean.expect_sub, Mean.expect_mul_const]
    exact sub_eq_zero.mpr (cond_product E cf e W cw hw s)
  have r : m.expect (fun y => (∏ i ∈ s, f (O.k (x i) (y i) 1)) - E.oneMean f ^ s.card) = 0 :=
    h c q x
  rwa [Mean.expect_sub,Mean.expect_const,sub_eq_zero] at r

private lemma smooth {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] {m : Mean X}
    {F : X → ℝ} (c : Continuous F) (b : ℝ)
    (w : X → X → ℝ) (cw : Continuous (Function.uncurry w)) (nw : ∀ x y, 0 ≤ w x y)
    (inv : ∀ a x y, w (a*x) (a*y) = w x y)
    {p : ℝ} (r : ∀ x, m.expect (w x) = p) (pos : 0 < p)
    (e : ∀ x y, w x y ≠ 0 → F x ≤ F y + b) :
    (Haar X).expect F ≤ m.expect F + b := by
  let H := Haar X
  have q (y) : H.expect (fun x => w x y) = H.expect (fun x => w x 1) :=
    calc
      _ = H.expect (fun x => w (y*x) y) :=
        (haar_left y (cw.comp (continuous_id.prodMk continuous_const))).symm
      _ = _ := H.congr (fun x => by simpa using inv y x 1)
  have t := Mean.swap H m cw
  change H.expect (fun x => m.expect (w x)) =
    m.expect (fun y => H.expect (fun x => w x y)) at t
  rw [H.congr r, m.congr q, Mean.expect_const, Mean.expect_const] at t
  apply le_of_mul_le_mul_right _ pos
  calc
    _ = H.expect (fun x => m.expect (fun y => F x * w x y)) := by
      simp_rw [Mean.expect_const_mul,r,Mean.expect_mul_const]; rfl
    _ = m.expect (fun y => H.expect (fun x => F x * w x y)) :=
      Mean.swap H m ((c.comp continuous_fst).mul cw)
    _ ≤ m.expect (fun y => (F y + b) * p) := by
      refine m.mono (H.continuous_mean ((c.comp continuous_snd).mul (cw.comp continuous_swap)))
        ((c.add continuous_const).mul continuous_const) (fun y => ?_)
      rw [t, ← q y, ← H.expect_const_mul]
      have cy : Continuous (fun x => w x y) :=
        cw.comp (continuous_id.prodMk continuous_const)
      refine H.mono (c.mul cy) (continuous_const.mul cy) (fun x => ?_)
      by_cases z : w x y = 0
      · simp [z]
      exact mul_le_mul_of_nonneg_right (e x y z) (nw x y)
    _ = _ := by rw [Mean.expect_mul_const,Mean.expect_add,Mean.expect_const]

variable [CompactSpace G]

omit [Finite I] in
lemma near_record {F : (I → G) → ℝ} (c : Continuous F)
    (e : ∀ x y, O.record x = O.record y → F x = F y)
    {b : ℝ} (p : 0 < b) :
    ∃ a : ℝ, 0 < a ∧ ∀ x y, (∀ i, O.k (x i) (y i) 1 < a) → F x ≤ F y + b := by
  by_contra! no
  choose! x y l u using no
  let U := Ultrafilter.of (𝓝[>] (0:ℝ))
  obtain ⟨X,tx⟩ := ultra_exists U x
  obtain ⟨Y,ty⟩ := ultra_exists U y
  have pos : ∀ᶠ a in (U : Filter ℝ), 0 < a := Ultrafilter.of_le _ self_mem_nhdsWithin
  have le := le_of_tendsto_of_tendsto (((c.tendsto _).comp ty).add_const b)
    ((c.tendsto _).comp tx) (pos.mono fun a ha => (u a ha).le)
  refine (lt_add_of_pos_right (F Y) p).not_ge (le.trans_eq (e X Y (O.record_dup X Y (fun i => ?_))))
  refine le_antisymm ?_ (O.exact_kernel.bound ..).1
  have t := ((continuous_pi_iff.mp O.continuous 1).tendsto (X i,Y i)).comp
    ((tendsto_pi_nhds.mp tx i).prodMk_nhds (tendsto_pi_nhds.mp ty i))
  exact le_of_tendsto_of_tendsto t
    (tendsto_id.mono_left ((Ultrafilter.of_le _).trans nhdsWithin_le_nhds))
    (pos.mono fun a ha => (l a ha i).le)

variable [T2Space G] [IsTopologicalGroup G]

include h in
lemma Calibrated.haar_le {F : (I → G) → ℝ} (c : Continuous F)
    (e : ∀ x y, O.record x = O.record y → F x = F y) :
    (Haar _).expect F ≤ m.expect F := by
  let := Fintype.ofFinite I
  apply le_of_forall_pos_le_add
  intro b p
  obtain ⟨a,ha,l⟩ := near_record c e p
  let f x := max (a-x) 0
  have cf : Continuous f := by unfold f; fun_prop
  have nn : 0 ≤ f := fun _ => le_max_right ..
  refine smooth c b (fun x y => ∏ i, f (O.k (x i) (y i) 1)) ?_
    (fun _ _ => Finset.prod_nonneg (fun _ _ => nn _))
    (fun a x y => by simp [O.gauge])
    (h.mass cf Finset.univ) (pow_pos (E.oneMean_pos cf nn (by simpa [f])) _) ?_
  · exact continuous_finsetProd _ (fun i _ => cf.comp
      ((continuous_pi_iff.mp O.continuous 1).comp
        (show Continuous (fun t : (I → G) × (I → G) => (t.1 i,t.2 i)) by fun_prop)))
  · intro x y ne
    refine l x y (fun i => ?_)
    by_contra! bad
    exact ne (Finset.prod_eq_zero (Finset.mem_univ i)
      (max_eq_right (sub_nonpos.mpr bad)))

variable (O)

/-- Trial fares have the law of the costs between iid Haar states. -/
lemma orbit_law {F : Rec D I → ℝ} (c : Continuous F) :
    (Haar _).expect (fun x => F (O.record x)) =
      (E.trial I).mean.expect (fun u => F (E.fare u)) := by
  obtain ⟨m,h⟩ := O.exists_calibrated I
  rw [← h.eval c]
  refine le_antisymm (h.haar_le (c.comp O.record_cont) (fun _ _ => congrArg F)) ?_
  rw [← neg_le_neg_iff, ← Mean.expect_neg, ← Mean.expect_neg]
  exact h.haar_le (c.comp O.record_cont).neg (fun _ _ e => congrArg (fun r => -F r) e)

/-- Transfer even without ambient fare observables. -/
lemma orbit_test {f : (I → G) → ℝ} (cf : Continuous f) {g}
    (e : ∀ x u, (∀ i j, O.k (x i) (x j) = E.fare u i j) → f x = g u) :
    (Haar _).expect f = (E.trial I).mean.expect g := by
  let r (p : I × I × D) (t : Rec D I) := t p.1 p.2.1 p.2.2
  have cr (p) : Continuous (r p) := by unfold r; fun_prop
  have hr : SameCalls (Haar _) (E.trial I).mean
      (fun p x => r p (O.record x)) (fun p u => r p (E.fare u)) := by
    intro _ _ p c
    exact O.orbit_law ((continuous_const.sub
      (continuous_finsetSum _ (fun i _ => cr (p i)))).max continuous_const)
  exact SameCalls.upgrade hr (fun p => (cr p).comp O.record_cont)
    (fun p => E.fare_at ..) (full_haar _) (E.trial I).full cf
    (fun x u h => e x u (fun i j => funext fun t => h (i,j,t)))

end RealExperiment.OrbitKernel

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
