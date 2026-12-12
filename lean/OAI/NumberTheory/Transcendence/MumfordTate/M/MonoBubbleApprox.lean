module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoBubble
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoBubbleGraph
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Bubble.Graph

open Polynomial
open scoped unitInterval

variable {m : ℕ} (G : Graph m)

private def Rep (f : C(Fin m × I, ℂ)) : Prop :=
  ∃ (n : ℕ) (P : ℚ[X]), ∀ x, aeval (G.z x) P = f x * aeval (G.z x) G.D ^ n

private def reps : Subring C(Fin m × I, ℂ) where
  carrier := {f | G.Rep f}
  zero_mem' := ⟨0, 0, fun _ ↦ by simp⟩
  one_mem' := ⟨0, 1, fun _ ↦ by simp⟩
  neg_mem' := by
    rintro f ⟨n, P, h⟩
    exact ⟨n, -P, fun _ ↦ by simp [h]⟩
  mul_mem' := by
    rintro f g ⟨n, P, h⟩ ⟨n', P', h'⟩
    refine ⟨n+n', P*P', fun x ↦ ?_⟩
    rw [map_mul, h, h', ContinuousMap.mul_apply, pow_add]
    ring
  add_mem' := by
    rintro f g ⟨n, P, h⟩ ⟨n', P', h'⟩
    refine ⟨n+n', P * G.D ^ n' + P' * G.D ^ n, fun x ↦ ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, h, h', ContinuousMap.add_apply, pow_add]
    ring

private def closedReps : Subring C(Fin m × I, ℂ) :=
  G.reps.topologicalClosure

private lemma of_rep {f} (h : G.Rep f) : f ∈ G.closedReps := subset_closure h

private lemma z_mem : G.z ∈ G.closedReps :=
  of_rep _ ⟨0, X, fun _ ↦ by simp⟩

private lemma const_mem (r : ℝ) : ContinuousMap.const _ (r : ℂ) ∈ G.closedReps := by
  have hc : Continuous (fun x : ℝ ↦ ContinuousMap.const (Fin m × I) (x : ℂ)) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (Complex.continuous_ofReal.comp continuous_fst)
  refine Rat.denseRange_cast.induction_on r
    (G.reps.isClosed_topologicalClosure.preimage hc) (fun q ↦ ?_)
  exact G.of_rep ⟨0, C q, fun _ ↦ by simp⟩

private lemma of_approx {f : C(Fin m × I, ℂ)}
    (h : ∀ ε : ℝ, 0 < ε → ∃ g ∈ G.closedReps, ∀ x, dist (f x) (g x) < ε) :
    f ∈ G.closedReps := by
  apply G.reps.isClosed_topologicalClosure.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g, hg, he⟩ := h ε hε
  exact ⟨g, hg, (ContinuousMap.dist_lt_iff hε).mpr he⟩

private def slot (r : C(I, ℝ)) : C(Fin m × I, ℂ) :=
  ⟨_, Complex.continuous_ofReal.comp (r.continuous.comp continuous_snd)⟩

private lemma slot_mem (r : C(I, ℝ)) : slot r ∈ G.closedReps := by
  let time : C(Fin m × I, ℂ) := slot ⟨_, continuous_subtype_val⟩
  have ht : time ∈ G.closedReps := by
    obtain ⟨q, hq⟩ := G.parametrized
    exact G.of_rep ⟨1, q, fun x ↦ by rw [pow_one, ← div_eq_iff (G.good x)]; exact hq x⟩
  let w (p : ℝ[X]) : C(Fin m × I, ℂ) :=
    slot ⟨_, p.continuous.comp continuous_subtype_val⟩
  have hw (p) (x) : w p x = ((p.eval (x.2 : ℝ) : ℝ) : ℂ) := rfl
  have wp (p : ℝ[X]) : w p ∈ G.closedReps := by
    induction p using Polynomial.induction_on with
    | C a =>
      rw [show w (C a) = ContinuousMap.const _ (a : ℂ) from ContinuousMap.ext fun x ↦ by simp [hw]]
      exact G.const_mem a
    | add p q hp hq =>
      rw [show w (p+q) = w p + w q from ContinuousMap.ext fun x ↦ by simp [hw]]
      exact G.closedReps.add_mem hp hq
    | monomial n a ih =>
      rw [show w (C a * X ^ (n+1)) = w (C a * X ^ n) * time from ContinuousMap.ext fun x ↦ by
        simp only [ContinuousMap.mul_apply, hw, pow_succ, ← mul_assoc, eval_mul, eval_X,
          Complex.ofReal_mul]; rfl]
      exact G.closedReps.mul_mem ih ht
  refine G.of_approx fun ε hε ↦ ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 r ε hε
  rw [← dist_eq_norm, dist_comm, ContinuousMap.dist_lt_iff hε] at hp
  exact ⟨w p, wp p, fun x ↦ by
    rw [hw]
    change dist ((r x.2 : ℝ) : ℂ) _ < ε
    rw [Complex.isometry_ofReal.dist_eq]
    exact hp _⟩

private lemma one_point (x : Fin m × I) (v : ℂ) :
    ∃ g ∈ G.closedReps, g x = v := by
  let a := v.im / (G.z x).im
  exact ⟨_, G.closedReps.add_mem (G.const_mem (v.re - a * (G.z x).re))
    (G.closedReps.mul_mem (G.const_mem a) G.z_mem), by
      apply Complex.ext
      · simp
      · simp [a, (G.upper x).ne']⟩

open scoped ComplexConjugate

private lemma separator (y : Fin m × I) :
    ∃ g ∈ G.closedReps, ∀ x, g x = 0 ↔ G.z x = G.z y := by
  let b := G.z y
  refine ⟨_, G.closedReps.add_mem
    (G.closedReps.mul_mem G.z_mem (G.closedReps.sub_mem G.z_mem (G.const_mem (b.re + b.re))))
    (G.const_mem (Complex.normSq b)), fun x ↦ ?_⟩
  have hx : G.z x ≠ conj b := by
    intro h
    have hp := G.upper x
    rw [h, Complex.conj_im] at hp
    exact (neg_neg_of_pos (G.upper y)).not_gt hp
  change G.z x * (G.z x - ((b.re + b.re : ℝ) : ℂ)) + (Complex.normSq b : ℂ) = 0 ↔ G.z x = b
  rw [show ((b.re + b.re : ℝ) : ℂ) = b + conj b by apply Complex.ext <;> simp, ← Complex.mul_conj]
  rw [show G.z x * _ + _ = (G.z x - b) * (G.z x - conj b) by ring,
    mul_eq_zero, sub_eq_zero, sub_eq_zero, or_iff_left hx]

private lemma pure {g : C(Fin m × I, ℂ)} (hg : g ∈ G.closedReps)
    {x y : Fin m × I} (h : G.z x = G.z y) : g x = g y := by
  have hc (x : Fin m × I) : Continuous (fun g : C(Fin m × I, ℂ) ↦ g x) :=
    continuous_eval_const _
  apply (isClosed_eq (hc x) (hc y)).closure_subset
  refine closure_mono (show (G.reps : Set C(Fin m × I, ℂ)) ⊆ _ from ?_) hg
  rintro f ⟨n, P, hP⟩
  apply mul_right_cancel₀ (pow_ne_zero n (G.good y))
  rw [← hP, ← h, hP]

private lemma interpolation (t : I) (s : Finset (Fin m)) (f : Fin m → ℂ)
    (hf : ∀ j k, G.z (j, t) = G.z (k, t) → f j = f k) :
    ∃ g ∈ G.closedReps, ∀ j ∈ s, g (j, t) = f j := by
  induction s using Finset.induction_on generalizing f with
  | empty => exact ⟨0, G.closedReps.zero_mem, by simp⟩
  | @insert j s _ ih =>
    obtain ⟨u, hu, eu⟩ := G.one_point (j, t) (f j)
    obtain ⟨e, he, ee⟩ := G.separator (j, t)
    obtain ⟨v, hv, ev⟩ := ih (fun k ↦ (f k - u (k, t)) / e (k, t)) (by
      intro k l h
      rw [hf k l h, G.pure hu h, G.pure he h])
    refine ⟨_, G.closedReps.add_mem hu (G.closedReps.mul_mem hv he), fun k hk ↦ ?_⟩
    rw [ContinuousMap.add_apply, ContinuousMap.mul_apply]
    by_cases h : G.z (k, t) = G.z (j, t)
    · rw [(ee _).mpr h, mul_zero, add_zero, G.pure hu h, eu, hf k j h]
    · have hk' := (Finset.mem_insert.mp hk).resolve_left (fun h' ↦ h (by rw [h']))
      rw [ev k hk', div_mul_cancel₀ _ (mt (ee _).mp h), add_sub_cancel]

private lemma mem_closed (f : C(Fin m × I, ℂ))
    (hf : ∀ t j k, G.z (j, t) = G.z (k, t) → f (j, t) = f (k, t)) :
    f ∈ G.closedReps := by
  classical
  refine G.of_approx fun ε hε ↦ ?_
  let U (g : G.closedReps) := ⋂ j, {t | dist (g.val (j, t)) (f (j, t)) < ε}
  have ho (g) : IsOpen (U g) := by
    refine isOpen_iInter_of_finite (fun j ↦ isOpen_lt ?_ continuous_const)
    exact (g.val.continuous.comp (continuous_const.prodMk continuous_id)).dist
      (f.continuous.comp (continuous_const.prodMk continuous_id))
  have hc : Set.univ ⊆ ⋃ g, U g := by
    intro t _
    obtain ⟨g, hg, e⟩ := G.interpolation t Finset.univ (fun j ↦ f (j, t)) (hf t)
    exact Set.mem_iUnion.mpr ⟨⟨g, hg⟩, Set.mem_iInter.mpr fun j ↦ by
      change dist (g _) _ < _
      rwa [e j (Finset.mem_univ j), dist_self]⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : s ↦ U i.val) (fun i ↦ ho _) (by rw [Set.iUnion_subtype]; exact hs)
  refine ⟨∑ i : s, slot (ρ i) * i.val.val,
    G.closedReps.sum_mem fun i _ ↦ G.closedReps.mul_mem (G.slot_mem _) i.val.property, ?_⟩
  rintro ⟨j, t⟩
  rw [ContinuousMap.sum_apply, dist_comm]
  have eq (i : s) : (slot (m := m) (ρ i) * i.val.val) (j, t) = (ρ i t) • i.val.val (j, t) :=
    Complex.real_smul.symm
  simp_rw [eq]
  have sum : ∑ i, ρ i t = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (Set.mem_univ t)
  let y (i : s) := if ρ i t = 0 then f (j, t) else i.val.val (j, t)
  have e (i : s) : ρ i t • i.val.val (j, t) = ρ i t • y i := by
    unfold y
    split
    · rename_i h; rw [h, zero_smul, zero_smul]
    · rfl
  rw [Finset.sum_congr rfl (fun i _ ↦ e i)]
  apply (convex_ball (f (j, t)) ε).sum_mem (fun i _ ↦ ρ.nonneg i t) sum
  intro i _
  unfold y
  split
  · exact Metric.mem_ball_self hε
  · rename_i h
    exact Set.mem_iInter.mp (hρ i (subset_tsupport _ h)) j

open Filter

lemma z_ne_zero (p) : G.z p ≠ 0 :=
  fun h ↦ (G.upper p).ne' (by rw [h, Complex.zero_im])

/-- Approximate by rational functions, with common denominator
`X * D ^ n` and prescribed numerator at zero. -/
lemma eventually_approx (f : C(Fin m × I, ℂ))
    (h₀ : ∀ j k, f (j, 0) = f (k, 0)) (h₁ : ∀ j k, f (j, 1) = f (k, 1))
    (u : ℚ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ P : ℚ[X], P.eval 0 = u ∧ ∀ p,
      dist (f p) (aeval (G.z p) P / aeval (G.z p) (X * G.D ^ n)) < ε := by
  let g : C(Fin m × I, ℂ) :=
    ⟨fun p ↦ f p - u / G.z p,
      f.continuous.sub (continuous_const.div G.z.continuous G.z_ne_zero)⟩
  have hg : g ∈ G.closedReps := G.mem_closed _ (by
    intro t j k e
    change f _ - _ = f _ - _
    suffices f (j, t) = f (k, t) by rw [this, e]
    by_cases ht : t = 0
    · rw [ht, h₀ j k]
    by_cases ht' : t = 1
    · rw [ht', h₁ j k]
    exact congrArg (fun i ↦ f (i, t)) (G.inj t ht ht' e))
  obtain ⟨v, ⟨k, p, hp⟩, hv⟩ := Metric.mem_closure_iff.mp hg ε hε
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨X * p * G.D ^ r + C u * G.D ^ (k+r), by simp [G.eval_zero], fun x ↦ ?_⟩
  rw [map_add, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
    aeval_C, aeval_X, hp, add_div]
  have hz := G.z_ne_zero x
  have hd := G.good x
  have e := (ContinuousMap.dist_lt_iff hε).mp hv x
  change dist (f x - (algebraMap ℚ ℂ) u / G.z x) (v x) < ε at e
  rw [dist_eq_norm] at e ⊢
  convert! e using 2
  rw [pow_add]
  field_simp
  ring

end OAI.NumberTheory.Transcendence.MumfordTate.M.Bubble.Graph

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Polynomial Curves Path.Homotopic.Quotient
open scoped unitInterval

/-- Capturing loops by approximating a graph mapped to the target. -/
lemma captures_approx {E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace S] {W : Set E} {n : ℕ} {x : W}
    (p : Fin (n+1) → Path x x) (h : mk (p 0) = .refl x)
    (f : C(S, W)) {a b : S} (q : Fin (n+1) → Path a b)
    (hs : ∀ i t, segment ℝ (p i t : E) (f (q i t) : E) ⊆ W) :
    Captures f (fun j : Fin n ↦ mk (p j.succ)) := by
  let u (i) (t) := Path.segment (p i t : E) (f (q i t) : E)
  have um (i t s) : u i t s ∈ W := hs i t (by rw [← Path.range_segment]; exact ⟨s, rfl⟩)
  let r : Path x (f a) :=
    { toFun := fun s ↦ ⟨_, um 0 0 s⟩
      continuous_toFun := (u 0 0).continuous.subtype_mk _
      source' := Subtype.ext (by simp [u])
      target' := Subtype.ext (by simp [u]) }
  let s : Path x (f b) :=
    { toFun := fun s ↦ ⟨_, um 0 1 s⟩
      continuous_toFun := (u 0 1).continuous.subtype_mk _
      source' := Subtype.ext (by simp [u])
      target' := Subtype.ext (by simp [u]) }
  have e (i) : (mk r).trans ((mk (q i)).map f) = (mk (p i)).trans (mk s) := by
    have cu : Continuous (fun z : I × I ↦ u i z.2 z.1) := by
      simp only [u, Path.segment_apply, AffineMap.lineMap_apply_module]
      exact ((continuous_const.sub continuous_fst.subtype_val).smul
        ((p i).continuous.comp continuous_snd).subtype_val).add
        (continuous_fst.subtype_val.smul
          (f.continuous.comp ((q i).continuous.comp continuous_snd)).subtype_val)
    refine path_square (p i) ((q i).map f.continuous) r s
      ⟨fun z ↦ ⟨_, um i z.2 z.1⟩, cu.subtype_mk _⟩ ?_ ?_ ?_ ?_
    · exact fun t ↦ Subtype.ext (u i t).source
    · exact fun t ↦ Subtype.ext (u i t).target
    · exact fun t ↦ Subtype.ext (by change u i 0 t = u 0 0 t; simp [u])
    · exact fun t ↦ Subtype.ext (by change u i 1 t = u 0 1 t; simp [u])
  refine ⟨a, mk r, fun j ↦ ⟨(mk (q j.succ)).trans (mk (q 0)).symm, ?_⟩⟩
  rw [πpath.map_trans, πpath.map_symm, ← trans_assoc, e, trans_assoc]
  rw [← show _ = mk s from (e 0).trans (by rw [h, refl_trans]), trans_assoc,
    trans_symm, trans_refl]

open Filter

theorem BubbleTheorem.assemblyStep : BubbleTheorem := by
  intro ι _ W hW x n γ u v
  let := Fintype.ofFinite ι
  let g : Fin (n+1) → πpath x x := Fin.cases (.refl x) γ
  choose p hp using (fun i ↦ mk_surjective (g i))
  have pz : mk (p 0) = .refl x := hp 0
  let P (q : Fin (n+1) × I) := (p q.1 q.2).val
  have c : Continuous P := continuous_prod_of_discrete_left.mpr
    fun i ↦ (p i).continuous.subtype_val
  obtain ⟨ε, hε, h⟩ := (isCompact_range c).exists_thickening_subset_open hW (by
    rintro _ ⟨q, rfl⟩; exact (p q.1 q.2).property)
  obtain ⟨G⟩ := Bubble.graph (n+1)
  have h₀ (i j) : P (i, 0) = P (j, 0) := by simp [P]
  have h₁ (i j) : P (i, 1) = P (j, 1) := by simp [P]
  have a (l : (ι → ℂ) × ℂ → ℂ) (cl : Continuous l) (w : ℚ) :
      ∀ᶠ k : ℕ in atTop, ∃ F : ℚ[X], F.eval 0 = w ∧ ∀ q,
        dist (l (P q)) (aeval (G.z q) F / aeval (G.z q) (X * G.D ^ k)) < ε :=
    G.eventually_approx ⟨l ∘ P, cl.comp c⟩
      (fun i j ↦ congrArg l (h₀ i j)) (fun i j ↦ congrArg l (h₁ i j)) w ε hε
  obtain ⟨k, ⟨R, eR, hR⟩, ha⟩ := ((a Prod.snd continuous_snd v).and
    (eventually_all.mpr (fun i ↦ a (fun x ↦ x.1 i)
      ((continuous_apply i).comp continuous_fst) (u i)))).exists
  choose F eF hF using ha
  let b : Bubble ι := ⟨X * G.D ^ k, F, R⟩
  refine ⟨b, by simp [b], eF, eR, ?_⟩
  have hs (q) : segment ℝ (P q) (b.val (G.z q)) ⊆ W := by
    have d : dist (P q) (b.val (G.z q)) < ε := by
      rw [Prod.dist_eq]
      exact max_lt ((dist_pi_lt_iff hε).mpr fun i ↦ hF i q) (hR q)
    intro y hy
    apply h
    exact Metric.mem_thickening_iff.mpr ⟨_, Set.mem_range_self q,
      (convex_ball _ _).segment_subset (Metric.mem_ball_self hε) (Metric.mem_ball'.mpr d) hy⟩
  have hz (q) : G.z q ∈ b.safe W :=
    ⟨by simp [b, G.good, G.z_ne_zero], hs q (right_mem_segment ..)⟩
  let q (i) : Path (⟨_, hz (0, 0)⟩ : b.safe W) ⟨_, hz (0, 1)⟩ :=
    { toFun := fun t ↦ ⟨_, hz (i, t)⟩
      continuous_toFun := (G.z.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
      source' := Subtype.ext (G.start _ _)
      target' := Subtype.ext (G.finish _ _) }
  have e : γ = fun j ↦ mk (p j.succ) := by funext j; simp [hp, g]
  exact e ▸ captures_approx p pz (b.map W) q (fun i t ↦ hs (i, t))

end OAI.NumberTheory.Transcendence.MumfordTate.M
