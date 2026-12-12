import OAI.Topology.Shrinking.BingCriterion

/-!
A radial contraction collapses a compact star-shaped set inside a ball. A slow cutoff controls
the effect on a null family of nearby compact sets.
-/

namespace OAI.Topology.Shrinking

open Set Function _root_.Topology TopologicalSpace Filter Metric

noncomputable section

namespace AvoidingFamily
variable {X : Type*} [MetricSpace X] {A : Set X} {C : Set (Set X)}

lemma uniform_near_set (a : IsCompact A) (b : A.Nonempty) (v : AvoidingFamily A C) {δ : ℝ}
    (h : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ S ∈ C, ∀ x ∈ S, infDist x A < ε → ∀ y ∈ S, infDist y A < δ := by
  obtain ⟨f, k, o, -, W⟩ := v.exists_small_nhds (half_pos h) (show univ ∈ 𝓝ˢ A from univ_mem)
  obtain ⟨d, e, E⟩ := a.exists_thickening_subset_open o (subset_of_mem_nhdsSet k)
  refine ⟨min (δ/2) d, lt_min (half_pos h) e, fun S u x b' t y v => ?_⟩
  have P := W S u (fun m => disjoint_left.mp m (E ((mem_thickening_iff_infDist_lt b).mpr
    (lt_of_lt_of_le t (min_le_right ..)))) b')
  have p : dist y x < δ/2 := P y v x b'
  have q := t.trans_le (min_le_left ..)
  exact infDist_le_infDist_add_dist.trans_lt (by linarith)

private structure SmallOscillationCutoff (A : Set X) (C : Set (Set X)) (d r s : ℝ) where
  toFun : ℝ → ℝ
  cont : Continuous toFun
  mono : Monotone toFun
  zero : toFun 0 = 0
  constant_above (x : ℝ) : s ≤ x → toFun x = r
  oscillation_bound (S : Set X) (u : S ∈ C) (x y : X) : x ∈ S → y ∈ S → toFun (infDist x A) - toFun (infDist y A) ≤ d

private lemma ramp {r w : ℝ} (t : r < w) :
    ∃ f : ℝ → ℝ, Continuous f ∧ Monotone f ∧ (∀ x ≤ r, f x = 0) ∧ (∀ x ≥ w, f x = 1) ∧
      (∀ x, f x ∈ Icc 0 1) ∧ (∀ x > r, 0 < f x) := by
  let f (x : ℝ) := max 0 (min 1 ((x-r)/(w-r)))
  refine ⟨f, by unfold f; fun_prop, fun x y h => ?_, fun x p => ?_, fun x p => ?_, fun x => ?_, fun x u => ?_⟩
  · unfold f; gcongr
  · exact max_eq_left ((min_le_right ..).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr p)
          (sub_nonneg.mpr t.le)))
  · unfold f; rw [min_eq_left ((one_le_div (sub_pos.mpr t)).mpr (by linarith))]; simp
  · exact ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  · exact lt_of_lt_of_le (lt_min zero_lt_one (div_pos (sub_pos.mpr u) (sub_pos.mpr t)))
      (le_max_right ..)

private theorem exists_smallOscillationCutoff (a : IsCompact A) (b : A.Nonempty)
    (v : AvoidingFamily A C) {s : ℝ}
    (d : 0 < s) (n : ℕ) : Nonempty (SmallOscillationCutoff A C 1 n s) := by
  induction n generalizing s with
  | zero => exact ⟨⟨fun _ => 0,continuous_const,monotone_const,rfl,fun x h => by simp, fun S u x y h k => by simp⟩⟩
  | succ n i =>
    obtain ⟨e, h, j⟩ := uniform_near_set a b v (half_pos d)
    obtain ⟨p⟩ := i (lt_min h (half_pos d))
    let W := min e (s/2)
    obtain ⟨f, k, v, q, r, A0, -⟩ := ramp (half_lt_self d)
    have H (S : Set X) (u : S ∈ C) : (∀ x ∈ S, p.toFun (infDist x A) = n) ∨
        ∀ x ∈ S, f (infDist x A) = 0 := by
      by_cases m : ∃ x ∈ S, infDist x A < W
      · obtain ⟨x, X, j'⟩ := m; exact Or.inr (fun y t => q _ (j S u x X (j'.trans_le (min_le_left ..)) y t).le)
      exact Or.inl (fun x k => p.constant_above _ (le_of_not_gt (fun h => m ⟨x, k, h⟩)))
    refine ⟨{
      toFun := fun x => p.toFun x + f x
      cont := p.cont.add k
      mono := p.mono.add v
      zero := by rw [p.zero,q 0 (half_pos d).le, add_zero]
      constant_above := ?t
      oscillation_bound := ?u }⟩
    case t =>
      intro x h; rw [Nat.cast_add_one, p.constant_above x ((min_le_right ..).trans ((half_le_self d.le).trans h)), r x h]
    case u =>
      intro S b x y c d
      rcases H S b with t|t
      · have q := (A0 (infDist x A)).2; have r := (A0 (infDist y A)).1
        have h := t x c; have k := t y d; linarith
      simpa [t x c, t y d] using (p.oscillation_bound S b x y c d)

theorem exists_cutoff (a : IsCompact A) (b : A.Nonempty) (v : AvoidingFamily A C) {s ε : ℝ}
    (d : 0 < s) (e : 0 < ε) :
    ∃ f : ℝ → ℝ, Continuous f ∧ Monotone f ∧ f 0 = 0 ∧ (∀ x ≥ s, f x = 1) ∧
      (∀ x > 0, 0 < f x) ∧ ∀ S ∈ C, ∀ x ∈ S, ∀ y ∈ S, |f (infDist x A) - f (infDist y A)| ≤ ε := by
  obtain ⟨n, h⟩ := exists_nat_gt (2/ε)
  obtain ⟨p⟩ := exists_smallOscillationCutoff a b v d n
  obtain ⟨f, k, u, q, r, w, t⟩ := ramp d
  let g (x : ℝ) := (p.toFun x + f x)/(n+1)
  have o : 0 < (n:ℝ)+1 := by positivity
  refine ⟨g, p.cont.add k |>.div_const _, (p.mono.add u).div_const o.le, ?_, ?_, ?_,
      fun S v x X y Y => ?_⟩
  · unfold g; rw [p.zero, q 0 le_rfl]; simp
  · intro x h; unfold g; rw [p.constant_above x h, r x h, div_self o.ne']
  · intro x v; exact div_pos (add_pos_of_nonneg_of_pos (p.zero ▸ p.mono v.le) (t x v)) o
  have H {x y v u : ℝ} (b : x-y ≤ 1) (c : v-u ≤ 1) :
      (x+v)/((n : ℝ)+1) - (y+u)/(n+1) ≤ ε := by
    rw [← sub_div, div_le_iff₀ o]; have m := (div_lt_iff₀ e).mp h; linarith
  apply abs_le.mpr; constructor
  · have a := H (p.oscillation_bound _ v y x Y X) (show f (infDist y A) - f (infDist x A) ≤ 1 from
      by linarith [(w (infDist x A)).1,(w (infDist y A)).2])
    unfold g; linarith
  apply H (p.oscillation_bound _ v x y X Y); linarith [(w (infDist y A)).1, (w (infDist x A)).2]

end AvoidingFamily
end

end OAI.Topology.Shrinking

namespace OAI.Topology.Shrinking

open Set Function _root_.Topology TopologicalSpace Filter Metric
open scoped unitInterval

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A : Set (Cell.Ball E)}

private def contractBall (x : Cell.Ball E) (t : I) : Cell.Ball E := by
  refine ⟨t.val • x.val, mem_closedBall_zero_iff.mpr ?_⟩
  rw [norm_smul_of_nonneg t.prop.1]; simpa using mul_le_mul t.prop.2 (Cell.ball_bound x) (norm_nonneg _) zero_le_one

omit [FiniteDimensional ℝ E] in
private lemma dist_contractBall (x y : Cell.Ball E) (t : I) :
    dist (contractBall x t) (contractBall y t) = t.val * dist x y := by
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  change ‖_ • x.val-t.val • y.val‖ = _; rw [← smul_sub, norm_smul_of_nonneg t.prop.1]

structure CompactStarSet (A : Set (Cell.Ball E)) : Prop where
  compact : IsCompact A
  center_mem : Cell.center ∈ A
  radial_mem (x y : Cell.Ball E) (t : I) : x ∈ A → t.val • x.val = y.val → y ∈ A

namespace CompactStarSet

variable (s : CompactStarSet A)

include s in
omit [FiniteDimensional ℝ E] in
private theorem infDist_le (x y : Cell.Ball E) (t : I) (c : t.val • x.val = y.val) :
    infDist y A ≤ infDist x A := by
  obtain ⟨z, v, b⟩ := s.compact.exists_infDist_eq_dist ⟨Cell.center, s.center_mem⟩ x
  rw [← show contractBall x t = y from Subtype.ext c, b]
  apply le_trans (infDist_le_dist_of_mem (s.radial_mem z (contractBall z t) t v rfl))
  rw [dist_contractBall]; simpa using mul_le_mul_of_nonneg_right t.prop.2 (show 0 ≤ dist x z from dist_nonneg)

structure RadialFactor where
  factor : Cell.Ball E → ℝ
  bound (x) : factor x ∈ Icc 0 1
  cont : Continuous factor
  boundary_eq_one (x) (h : x ∈ (Cell.ballBoundary : Set (Cell.Ball E))) : factor x = 1
  radial_mono (x y : Cell.Ball E) (t : I) (c : t.val • x.val = y.val) : factor y ≤ factor x

namespace RadialFactor
variable (p : RadialFactor (E := E)) {x y : Cell.Ball E}

def scale (x : Cell.Ball E) := contractBall x ⟨p.factor x, p.bound x⟩

omit [FiniteDimensional ℝ E] in
theorem coe_scale : (p.scale x).val = p.factor x • x.val := rfl

omit [FiniteDimensional ℝ E] in
theorem continuous_scale : Continuous p.scale := (p.cont.smul continuous_subtype_val).subtype_mk _

omit [FiniteDimensional ℝ E] in
theorem scale_center : p.scale Cell.center = Cell.center := Subtype.ext (smul_zero ..)

omit [FiniteDimensional ℝ E] in
theorem surjective_scale (y : Cell.Ball E) : ∃ x, p.scale x = y := by
  by_cases m : y.val = 0
  · exact ⟨Cell.center, p.scale_center.trans (Subtype.ext m.symm)⟩
  let α := ‖y.val‖
  have h : 0 < α := norm_pos_iff.mpr m
  have V : ‖α⁻¹ • y.val‖ = 1 := by rw [norm_smul_of_nonneg (inv_nonneg.mpr h.le)]; exact inv_mul_cancel₀ h.ne'
  let x : Cell.Ball E := ⟨α⁻¹ • y.val, mem_closedBall_zero_iff.mpr V.le⟩
  let f (s : I) : ℝ := p.factor (contractBall x s) * s.val
  have W : f 0 = 0 := mul_zero ..
  have i : contractBall x 1 = x := Subtype.ext (one_smul ..)
  have v : f 1 = 1 := by unfold f; rw [i,p.boundary_eq_one _ V]; simp
  obtain ⟨t, -, u⟩ := intermediate_value_Icc (show (0 : I) ≤ 1 from zero_le_one)
    (show ContinuousOn f _ from (p.cont.comp ((continuous_subtype_val.smul continuous_const).subtype_mk
      (fun t : I => (contractBall x t).prop)) |>.mul continuous_subtype_val).continuousOn)
    (show α ∈ Icc (f 0) _ from ⟨W.symm ▸ h.le, v.symm ▸ Cell.ball_bound y⟩)
  refine ⟨contractBall x t, Subtype.ext ?_⟩
  change _ • (t.val • (α⁻¹ • y.val)) = _; rw [smul_smul, (show p.factor (contractBall x t) * _ = _ from u), smul_inv_smul₀ h.ne']

-- Use monotone factor, no angular-coordinate Lipschitz estimate necessary.
omit [FiniteDimensional ℝ E] in
theorem inj_of_pos (a : 0 < p.factor x) (b : 0 < p.factor y) (f : p.scale x = p.scale y) :
    x = y := by
  have d (x y : Cell.Ball E) (a : 0 < p.factor x) (b : 0 < p.factor y) (f : p.scale x = p.scale y)
      (t : p.factor x ≤ p.factor y) :
      x = y := by
    have k : p.factor x • x.val = p.factor y • y.val := congrArg Subtype.val f
    let z : I := ⟨p.factor x/p.factor y, div_nonneg a.le b.le, (div_le_one b).mpr t⟩
    have u : z.val • x.val = y.val := by
      change (p.factor x/p.factor y) • x.val = _; rw [div_eq_inv_mul, mul_smul, k, inv_smul_smul₀ b.ne']
    obtain m : p.factor x = p.factor y := le_antisymm t (p.radial_mono x y z u)
    rw [m] at k; exact Subtype.ext (smul_right_injective E b.ne' k)
  rcases le_total (p.factor x) (p.factor y) with t|t; exact d _ _ a b f t; exact (d _ _ b a f.symm t).symm

end RadialFactor

include s in
theorem collapsible (r : A ⊆ Cell.ballBoundaryᶜ) : Collapsible A := by
  intro C c U u ε h
  let E' := ε/3
  have i : 0 < E' := by unfold E'; linarith
  obtain ⟨V, f, o, m, b⟩ :=
    c.exists_small_nhds i (inter_mem u (Cell.isClosed_ballBoundary.isOpen_compl.mem_nhdsSet.mpr r))
  obtain ⟨a, d, F⟩ := (s.compact).exists_thickening_subset_open o (subset_of_mem_nhdsSet f)
  have w (x : Cell.Ball E) (k : infDist x A < a) : x ∈ V :=
    F ((mem_thickening_iff_infDist_lt ⟨Cell.center, s.center_mem⟩).2 k)
  obtain ⟨φ, k, t, T, v, M, D⟩ :=
    AvoidingFamily.exists_cutoff s.compact ⟨Cell.center, s.center_mem⟩ c d i
  let g (x : Cell.Ball E) := φ (infDist x A)
  have c (x) (m : x ∉ V) : g x = 1 := v _ (le_of_not_gt (fun t => m (w x t)))
  let p : RadialFactor (E := E) := {
    factor := g
    cont := k.comp (continuous_infDist_pt _)
    bound := fun x => ⟨T ▸ t infDist_nonneg, by
      by_cases h : infDist x A ≤ a
      · exact t h |>.trans (le_of_eq (v a le_rfl))
      exact le_of_eq (v _ (le_of_not_ge h))⟩
    boundary_eq_one := fun x h => c _ (fun t => (m t).2 h)
    radial_mono := fun x y v a => t (infDist_le s x y v a) }
  have fix (x) (e : x ∉ V) : p.scale x = x :=
    Subtype.ext (by rw [RadialFactor.coe_scale, show p.factor x = 1 from c x e, one_smul])
  have A0 x (u : x ∈ A) : p.factor x = 0 := (congrArg φ (infDist_zero_of_mem u)).trans T
  have P0 x (u : x ∉ A) : 0 < p.factor x :=
    M _ ((s.compact.isClosed.notMem_iff_infDist_pos ⟨Cell.center, s.center_mem⟩).mp u)
  have N x : p.scale x = Cell.center ↔ x ∈ A := by
    constructor
    · intro k; by_contra e
      apply e
      have i : p.factor x • x.val = 0 := congrArg Subtype.val k
      have d : x = Cell.center :=
        Subtype.ext ((smul_right_injective E (P0 x e).ne') (i.trans (smul_zero ..).symm))
      exact d.symm ▸ s.center_mem
    intro k; exact Subtype.ext (by rw [RadialFactor.coe_scale, A0 _ k, zero_smul]; rfl)
  refine ⟨p.scale, ⟨p.continuous_scale, p.surjective_scale, ?_⟩, ?_,
      fun x e => fix x (fun t => e (m t).1), ?_⟩
  · intro x y; constructor
    · intro u; have v : x∈ A ↔ y∈ A := by rw [← N,← N,u]
      by_cases t : y ∈ A; exact Or.inr ⟨v.mpr t, t⟩; exact Or.inl (p.inj_of_pos (P0 _ (mt v.mp t)) (P0 _ t) u)
    rintro (rfl|h); rfl; rw [(N x).2 h.1, (N y).2 h.2]
  · intro ε h
    let δ := min 1 (ε/2)
    have δ0 : 0 < δ := lt_min zero_lt_one (half_pos h)
    have δ1 : δ ≤ 1 := min_le_left ..
    let q : RadialFactor (E := E) := {
      factor := fun x => max δ (p.factor x)
      cont := continuous_const.max p.cont
      bound := fun x => ⟨δ0.le.trans (le_max_left ..), max_le δ1 (p.bound x).2⟩
      boundary_eq_one := fun x t=> by rw [p.boundary_eq_one x t,max_eq_right δ1]
      radial_mono := fun x y t m => max_le_max le_rfl (p.radial_mono x y t m) }
    have m0 (x) : 0 < q.factor x := δ0.trans_le (le_max_left ..)
    refine ⟨(Equiv.ofBijective _ ⟨fun x y => q.inj_of_pos (m0 x) (m0 y),
            q.surjective_scale⟩).toHomeomorphOfContinuousClosed
      q.continuous_scale q.continuous_scale.isClosedMap, fun x t => ?_, fun x => ?_⟩
    · have v := c x (fun k => t (m k).1)
      change q.scale x = x; apply Subtype.ext; rw [RadialFactor.coe_scale, show q.factor x = 1 from by
        dsimp only [q, p]; rw [v, max_eq_right δ1], one_smul]
    change dist (q.scale x) (p.scale x) < ε
    have h' : 0 ≤ q.factor x - p.factor x := sub_nonneg.mpr (le_max_right ..)
    have d' : q.factor x - p.factor x ≤ δ := by
      apply sub_le_iff_le_add.mpr; exact max_le (le_add_of_nonneg_right (p.bound x).1) (le_add_of_nonneg_left δ0.le)
    rw [Subtype.dist_eq, dist_eq_norm, RadialFactor.coe_scale, RadialFactor.coe_scale, ← sub_smul,
        norm_smul_of_nonneg h']
    apply lt_of_le_of_lt (mul_le_mul d' (Cell.ball_bound x) (norm_nonneg _) δ0.le)
    simpa only [mul_one] using lt_of_le_of_lt (min_le_right 1 (ε/2)) (half_lt_self h)
  intro S s'; by_cases a : Disjoint V S
  · exact Or.inr (fun x h => fix _ (disjoint_right.mp a h))
  refine Or.inl (fun x X y Y => ?_)
  have e1 (c : ℝ) (m : 0 ≤ c) : dist (c • x.val) (c • y.val) = c * dist x y := by
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul_of_nonneg m]
  have i0 : dist (p.factor x • y.val) (p.factor y • y.val) ≤ E' := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    simpa using mul_le_mul (D S s' x X y Y) (Cell.ball_bound y) (norm_nonneg _) i.le
  rw [Subtype.dist_eq, RadialFactor.coe_scale, RadialFactor.coe_scale]
  apply lt_of_le_of_lt (dist_triangle _ (p.factor x • y.val) _)
  rw [e1 _ (p.bound x).1]
  have h1 : dist x y < E' := b S s' a x X y Y
  have h2 := mul_le_mul_of_nonneg_right (p.bound x).2 (show 0 ≤ dist x y from dist_nonneg)
  unfold E' at *; linarith

end CompactStarSet

end

end OAI.Topology.Shrinking
