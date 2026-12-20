module
public import OAI.NumberTheory.ShaFiniteness.Op.Approx
public import OAI.NumberTheory.ShaFiniteness.Op.Division

/-! # Operator approximation at a fixed prime -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA Growth

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {A B : Op S K G}

/-- Support and scalar pattern inherited by an approximation. -/
structure Like (A B : Op S K G) : Prop where
  supported {s} : B.Supported s → A.Supported s
  scalar : B.Scalar → A.Scalar

variable {C : Op S K G}

theorem Like.pure (h : A.Like B) (k : B.Pure) : A.Pure := h.supported k

theorem Like.refl (A : Op S K G) : A.Like A := ⟨id,id⟩
theorem Like.trans (h : A.Like B) (k : B.Like C) : A.Like C :=
  ⟨fun hx => h.supported (k.supported hx), h.scalar ∘ k.scalar⟩

theorem like_zero (B : Op S K G) : (0 : Op S K G).Like B :=
  ⟨fun _ => supported_zero _, fun _ => scalar_zero'⟩

theorem Like.add (h : A.Like C) (k : B.Like C) : (A+B).Like C :=
  ⟨fun hx => (h.supported hx).add (k.supported hx), fun hx => (h.scalar hx).add (k.scalar hx)⟩

theorem Like.neg (h : A.Like B) : (-A).Like B :=
  ⟨fun hx => (h.supported hx).neg, fun hx => (h.scalar hx).neg⟩

theorem Like.sub (h : A.Like C) (k : B.Like C) : (A-B).Like C := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem Like.scalar_mul (h : A.Like C) (k : B.Scalar) : (B*A).Like C := by
  obtain ⟨_,rfl⟩ := k
  exact ⟨fun hx => (h.supported hx).scalar_mul _, fun hx => (scalar_scalar _).mul (h.scalar hx)⟩

theorem Like.supp (h : A.Like B) (k : B.FiniteSupport) : A.FiniteSupport := by
  obtain ⟨s,hs,k⟩ := k; exact ⟨s,hs,h.supported k⟩

theorem like_sum {ι : Type*} {s : Finset ι} {f : ι → Op S K G} (h : ∀ i ∈ s, (f i).Like A) :
    (∑ i ∈ s, f i).Like A := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact like_zero _
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

open Classical
variable [NumberField K] {p : Nat.Primes}

private theorem approx_at (v : FinEmb K p) (r : ℝ) (hr : 0 ≤ r)
    (he : ∀ v : FinEmb K p, ∃ x, ‖v x‖ = Real.exp (-r)) (x : K) :
    ∃ y : K, (x = 0 → y = 0) ∧ (‖v x‖ ≤ 1 →
      IsIntegral ℤ y ∧
      (∀ w : Arch K, ‖w y‖ ≤ Real.exp (adelicCost K + r)) ∧
      ‖v (x-y)‖ ≤ Real.exp (-r) ∧
      ∀ w : FinEmb K p, VPlace.mk w ≠ VPlace.mk v → ‖w y‖ ≤ Real.exp (-r)) := by
  by_cases hx : ‖v x‖ ≤ 1; swap
  · exact ⟨0, fun _ => rfl, fun h => (hx h).elim⟩
  by_cases hx0 : x = 0
  · subst x; exact ⟨0, fun _ => rfl, fun _ => ⟨isIntegral_zero, by simp [Real.exp_nonneg]⟩⟩
  let t (u : VPlace K p) := if u = VPlace.mk v then x else 0
  obtain ⟨y,_,hi,ha,h⟩ := Approx.approx (fun _ => r) t (adelicCost K + r)
    (fun _ => hr) he (by
      intro w
      unfold t
      split
      · rename_i e; rwa [VPlace.mk_eq_mk.mp e]
      · simp) (by simp [←Finset.sum_mul, VPlace.sum_weight])
  refine ⟨y,fun e => (hx0 e).elim,fun _ => ⟨hi,ha,?_,?_⟩⟩
  · rw [←neg_sub y x, map_neg, norm_neg]
    simpa [t] using h v
  · intro w e
    simpa [t,e] using h w

private theorem coeff_map (A : Op S K G) (f : fixed K ⟶ᵢ fixed K) (hf : f 0 = 0) :
    ∃ B : Op S K G, ∀ i j g, B.coeff i j g = f (A.coeff i j g) := by
  standardize with hf
  exact ⟨A.map (fun a => MonoidAlgebra.ofCoeff (a.coeff.mapRange f hf)), fun _ _ _ => rfl⟩

private theorem like_of_map {f : fixed K ⟶ᵢ fixed K} (hf : f 0 = 0)
    (he : ∀ i j g, B.coeff i j g = f (A.coeff i j g)) : B.Like A where
  supported h := by
    standardize with hf he h
    intro i j g hne
    apply h i j g
    intro e; exact hne (by rw [he,e,hf])
  scalar h := by
    obtain ⟨x,rfl⟩ := h
    refine ⟨f x, ext fun i j g => ?_⟩
    rw [he, coeff_scalar, coeff_scalar]
    split
    · rfl
    · exact hf

@[internal] private def elsewhere (v : FinEmb K p) (y : Hy K) (r : ℝˢ) : Prop :=
  ★(∀ w : FinEmb K p, VPlace.mk w ≠ VPlace.mk v → ‖w y‖ ≤ Real.exp (-r))

private theorem approx_at_h (v : FinEmb K p) (r : ℝˢ) (hr : 0 ≤ r)
    (he : ★(∀ v : FinEmb K p, ∃ x, ‖v x‖ = Real.exp (-r))) :
    ∃ f : fixed K ⟶ᵢ fixed K, f 0 = 0 ∧ ∀ x, vn v x ≤ 1 →
      hIntegral (f x) ∧
      archBdd (f x) (std (adelicCost K) + r) ∧
      vn v (x-f x) ≤ hexp (-r) ∧ elsewhere v (f x) r := by
  standardize with hr he
  choose f h k using approx_at v r hr he
  exact ⟨f, h 0 rfl, k⟩

private theorem realized_aux {x : Hy K} {r : ℝˢ} (h : ∀ v : FinEmb K p, vn v x = hexp (-r)) :
    ★(∀ v : FinEmb K p, ∃ x, ‖v x‖ = Real.exp (-r)) := by
  have e (v : Hy (FinEmb K p)) : ★(‖v x‖ = Real.exp (-r)) := by
    obtain ⟨w,rfl⟩ := MW.StdFinite.surj v
    have hw := h w
    standardize with hw; exact hw
  standardize with e
  exact fun v => ⟨x,e v⟩

variable {v : FinEmb K p} {d : ℝ}

/-- Bounded representative of a digit at one place, zero at the other places. -/
theorem Local.crt (h : A.Local v) (n : ℕˢ) [Fits S n] (hd : 0 ≤ d) :
    ∃ B : Op S K G, B.Like A ∧ B.Good n ∧ B.cost n ≤ d ∧
      (A-B).DivAt n v d ∧
      ∀ w : FinEmb K p, VPlace.mk w ≠ VPlace.mk v → B.DivAt n w d := by
  have hn := Fits.large S (n := n)
  obtain ⟨f,hf,ha⟩ := approx_at_h v (qLog n p d) (qLog_nonneg hn p hd)
    (realized_aux (vn_qScalar n p d))
  obtain ⟨B,he⟩ := coeff_map A f hf
  have hl := like_of_map hf he
  have k := fun i j g => ha _ (integralAt_iff.mp h.integral i j g)
  simp only [←he] at k
  have hb := bdd_iff.mpr (fun i j g => (k i j g).2.1)
  obtain ⟨hg,hc⟩ := hb.good (hl.supp h.supp) (integral_iff.mpr (fun i j g => (k i j g).1))
    (by simpa [add_div] using (st_std_div hn (adelicCost K)).add (qLog_hasSt hn p d)) hd
  refine ⟨B,hl,hg,hc,divAt_iff.mpr ?_,fun w hw => divAt_iff.mpr ?_⟩
  · intro i j g
    rw [coeff_sub]
    exact (k i j g).2.2.1
  · intro i j g
    have e := (k i j g).2.2.2
    standardize with e
    exact e w hw

theorem divAt_sum {n : ℕˢ} {ι : Type*} {s : Finset ι} {f : ι → Op S K G}
    (h : ∀ i ∈ s, (f i).DivAt n v d) : (∑ i ∈ s, f i).DivAt n v d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]; exact h.1.add (ih h.2)

theorem crt (h : ∀ v : FinEmb K p, A.Local v) (n : ℕˢ) [Fits S n] (hd : 0 ≤ d) :
    ∃ B : Op S K G, B.Like A ∧ B.Good n ∧ B.cost n ≤ d ∧
      ∀ v : FinEmb K p, (A-B).DivAt n v d := by
  choose B hl hg hc he hz using fun u : VPlace K p => (h u.rep).crt n hd
  refine ⟨∑ u, B u, like_sum (fun _ _ => hl _), good_sum (fun _ _ => hg _),
    cost_sum_le (fun _ _ => hg _) hd (fun _ _ => hc _), fun v => ?_⟩
  rw [←Finset.add_sum_erase _ _ (Finset.mem_univ (VPlace.mk v)), ←sub_sub]
  refine ((he (VPlace.mk v)).congr (VPlace.mk_rep _)).sub (divAt_sum ?_)
  intro u hu
  refine hz u v ?_
  rw [VPlace.mk_rep]
  exact Ne.symm (Finset.mem_erase.mp hu).1

theorem crt_one (v : FinEmb K p) (n : ℕˢ) [Fits S n] (hd : 0 ≤ d) :
    ∃ B : Op S K G, B.Scalar ∧ B.Good n ∧ B.cost n ≤ d ∧
      (1-B).DivAt n v d ∧
      ∀ w : FinEmb K p, VPlace.mk w ≠ VPlace.mk v → B.DivAt n w d := by
  obtain ⟨B,hl,h⟩ := ((good_one (n := n) (S := S) (G := G)).local v).crt n hd
  exact ⟨B, hl.scalar scalar_one', h⟩

private theorem small_finite (v : FinEmb K p) (r : ℝ) (hr : 0 ≤ r)
    (he : ∀ v : FinEmb K p, ∃ x, ‖v x‖ = Real.exp (-r)) :
    ∃ x : K, x ≠ 0 ∧ IsIntegral ℤ x ∧
      (∀ w : Arch K, ‖w x‖ ≤ Real.exp (adelicCost K + (VPlace.mk v).weight * r)) ∧
      ‖v x‖ ≤ Real.exp (-r) := by
  obtain ⟨x,hx,hi,ha,h⟩ := Approx.approx (fun u => if u = VPlace.mk v then r else 0)
    (fun _ => 0) (adelicCost K + (VPlace.mk v).weight * r)
    (fun _ => by split <;> simp [hr])
    (by intro w; split; exact he w; exact ⟨1, by simp⟩)
    (by simp)
    (by simp)
  exact ⟨x,hx,hi,ha,by simpa using h v⟩

theorem small_scalar (v : FinEmb K p) (n : ℕˢ) [Fits S n] [Nonempty S] (hd : 0 ≤ d) :
    ∃ B : Op S K G, B ≠ 0 ∧ B.Scalar ∧ B.Good n ∧
      B.cost n ≤ (VPlace.mk v).weight * d ∧ B.DivAt n v d := by
  have hn := Fits.large S (n := n)
  have hr := qLog_nonneg hn p hd
  have he := realized_aux (vn_qScalar (K := K) n p d)
  obtain ⟨x,hx,hi,ha,h⟩ : ∃ x : Hy K, x ≠ 0 ∧ hIntegral x ∧
      archBdd x (std (adelicCost K) + std (VPlace.mk v).weight * qLog n p d) ∧
      vn v x ≤ hexp (-qLog n p d) := by
    standardize with hr he
    exact small_finite v _ hr he
  refine ⟨scalar x, scalar_ne_zero hx, scalar_scalar _, ?_⟩
  have st : HasSt ((std (adelicCost K) + std (VPlace.mk v).weight * qLog n p d) / n)
      ((VPlace.mk v).weight * d) := by
    rw [add_div, mul_div_assoc]
    simpa using (st_std_div hn (adelicCost K)).add
      ((HasSt.of_std (VPlace.mk v).weight).mul (qLog_hasSt hn p d))
  obtain ⟨hg,hc⟩ := (bdd_scalar (S := S) (G := G) ha).good (pure_scalar _).supp
    (integral_scalar hi) st (mul_nonneg (VPlace.weight_pos _).le hd)
  exact ⟨hg,hc,scalar_divAt_iff.mpr h⟩

end OAI.NumberTheory.ShaFiniteness.Op
