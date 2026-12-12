import OAI.Topology.Schoenflies.PolygonalApproximation

/-!
Moving the vertex of an ear onto its opposite chord gives an isotopy to a simple polygon with one
fewer vertex.
-/

namespace OAI.Topology.Schoenflies

noncomputable section
open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Function Complex RealInnerProductSpace

variable {n : ℕ} {f : PlaneCurve} {c : PeriodicPartition n}
namespace PeriodicPartition
variable (c)

def slope (f : PlaneCurve) (k : ℤ) : ℂ :=
  (c.knots (k+1) - c.knots k)⁻¹ • (f (c.knots (k+1))-f (c.knots k))

end PeriodicPartition

namespace IsPiecewiseLinear
variable (u : IsPiecewiseLinear c f)
include u
lemma sub_eq_smul_slope {x y : ℝ} {k : ℤ} (h : x ∈ c.interval k) (p : y ∈ c.interval k) :
    f x - f y = (x-y) • c.slope f k := by
 rw [show f x = c.interpolate (f∘c.knots) k x from (congrFun u.eq_polygonalCurve x).trans
     (c.polygonalCurve_eq _ h), show f y = c.interpolate (f∘c.knots) k
     y from (congrFun u.eq_polygonalCurve y).trans (c.polygonalCurve_eq _ p)]
 unfold PeriodicPartition.slope PeriodicPartition.interpolate PeriodicPartition.fraction; dsimp only [Function.comp_apply]
 field_simp [(sub_pos.mpr (c.knot_lt_succ k)).ne']; module

lemma norm_slope_pos (hn : 2 ≤ n) (t : IsJordanCurve f) (k : ℤ) : 0 < ‖c.slope f k‖ := by
 apply norm_pos_iff.mpr
 intro z
 apply t.injective_mod_period _ _ (c.knot_lt_succ k) _ (sub_eq_zero.mp
     ((u.sub_eq_smul_slope (c.left_mem_interval _) (c.right_mem_interval _)).trans (by simp [z])))
 rw [← c.add_period]
 exact c.strictMono (show k+1 < k+n by omega)

open RealInnerProductSpace in
private lemma slopes_not_opposite {k l : ℤ} (h : k+1 = l) (N : 3 ≤ n) (q : IsJordanCurve f) :
    ‖c.slope f l‖ • c.slope f k ≠ ‖c.slope f k‖ • (-c.slope f l) := by
 intro Z
 let m := c.knots l
 let U := c.knots k; let V := c.knots (l+1)
 let P := c.slope f k; let Q := c.slope f l
 have z : ‖Q‖ • P = -(‖P‖ • Q) := by rw [← smul_neg]; exact Z
 have a : 0 < ‖P‖ := u.norm_slope_pos (by omega) q _
 have b : 0 < ‖Q‖ := u.norm_slope_pos (by omega) q _
 let x := (m-U)/‖Q‖
 let y := (V-m)/‖P‖
 have m0 : U < m := c.strictMono (show k < l by omega)
 have m1 : m < V := c.knot_lt_succ l
 have m2 : V < U+1 := by
   change c.knots (l+1) < c.knots k+1
   rw [← c.add_period]; apply c.strictMono; omega
 let t := min x y
 have p : 0 < t := lt_min (div_pos (sub_pos.mpr m0) b) (div_pos (sub_pos.mpr m1) a)
 let r := m-t*‖Q‖
 let s := m+t*‖P‖
 have i0 : r < m := sub_lt_self _ (mul_pos p b)
 have i1 : m < s := lt_add_of_pos_right _ (mul_pos p a)
 have i2 : U ≤ r := by
    dsimp only [r]; linarith [(le_div_iff₀ b).mp (show t ≤ x from min_le_left ..)]
 have i3 : s ≤ V := by
    dsimp only [s]; linarith [(le_div_iff₀ a).mp (show t ≤ y from min_le_right ..)]
 have t' := u.sub_eq_smul_slope (c.left_mem_interval l) (show s ∈ c.interval l from ⟨i1.le, i3⟩)
 have x' :=
   u.sub_eq_smul_slope (c.right_mem_interval k) (show r ∈ c.interval k from ⟨i2, h ▸ i0.le⟩)
 apply q.injective_mod_period r s (by linarith) (by linarith)
 rw [h] at x'
 change f m-f r = _ • P at x'
 change f m-f s = _ • Q at t'
 apply sub_right_inj.mp (show f m-f r = f m-f s from ?_)
 rw [t', x', show m-r = t * ‖Q‖ by dsimp only [r];ring, show m-s = -(t*‖P‖) by dsimp only [s];ring]
 simp only [mul_smul, z, neg_smul, smul_neg]

lemma exists_positive_projection (t : IsJordanCurve f) (N : 3 ≤ n) (k l : ℤ) (d : k+1 = l) :
    ∃ ℓ : ℂ→L[ℝ]ℝ,
     0 < ℓ (c.slope f k) ∧ 0 < ℓ (c.slope f l) := by
 let a := c.slope f k
 let b := c.slope f l
 have P := u.slopes_not_opposite d N t
 have q : ‖a‖*‖b‖+⟪a, b⟫ > 0 := by
   have h : ⟪a, -b⟫< ‖a‖*‖-b‖ := inner_lt_norm_mul_iff_real.mpr (by rw [norm_neg]; exact P)
   rw [norm_neg, inner_neg_right] at h; linarith
 have i : 0 < ‖a‖ := u.norm_slope_pos (by omega) t _
 have j : 0 < ‖b‖ := u.norm_slope_pos (by omega) t _
 refine ⟨innerSL ℝ (‖b‖ • a + ‖a‖ • b), ?_, ?_⟩
 · change 0 < ⟪_, a⟫
   rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_mul_norm, real_inner_comm a b]; nlinarith
 change 0<⟪_, b⟫
 rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_mul_norm]; nlinarith

end IsPiecewiseLinear

private lemma slope_bound_on_intervals {F : ℝ→PlaneCurve} (k l : ℤ) (i : k+1 = l) (t : ℝ)
    (S : IsPiecewiseLinear c (F t))
    {ℓ : ℂ→L[ℝ]ℝ} {e : ℝ} (p : e ≤ ℓ (c.slope (F t) k)) (q : e ≤ ℓ (c.slope (F t) l)) :
    ∀ x ∈ Set.Icc (c.knots k) (c.knots (l+1)), ∀ y ∈ Set.Icc (c.knots k) (c.knots (l+1)),
      x ≤ y → e*(y-x) ≤ ℓ (F t y)-ℓ (F t x) := by
 have K {r : ℤ}{x y : ℝ} (u : e≤ℓ (c.slope (F t) r)) (h : x ∈ c.interval r) (w : y ∈ c.interval r)
     (p : x ≤ y) :
    e*(y-x) ≤ ℓ (F t y)-ℓ (F t x) := by
   rw [←map_sub, S.sub_eq_smul_slope w h, map_smul, smul_eq_mul]; nlinarith
 intro x m y n d
 by_cases v : x ≥ c.knots l
 · exact K q ⟨v, m.2⟩ ⟨v.trans d, n.2⟩ d
 push Not at v
 rcases le_total y (c.knots l) with e|u
 · exact K p (show x ∈ c.interval k from ⟨m.1, i ▸ v.le⟩) ⟨n.1, i ▸ e⟩ d
 have h :=
   K p (show x ∈ c.interval k from ⟨m.1, i ▸ v.le⟩) (show c.knots l ∈
       c.interval k from i ▸ c.right_mem_interval _) v.le
 have w := K q (c.left_mem_interval l) (show y ∈ c.interval l from ⟨u, n.2⟩) u
 linarith

lemma RegularIsotopy.of_piecewiseLinear {F : ℝ→ PlaneCurve} (d : 3 ≤ n)
    (U : ∀ t ∈ unitIntervalSet, IsPiecewiseLinear c (F t)) (V : ∀t ∈ unitIntervalSet,
      IsJordanCurve (F t))
    (q : ContinuousOn (Function.uncurry F) (unitIntervalSet ×ˢ univ)) : RegularIsotopy F := by
 refine ⟨q, V, fun t v s => ?_⟩
 obtain ⟨i, a, k⟩ := c.exists_interval s
 obtain ⟨ℓ, x, y⟩ := (U t v).exists_positive_projection (V t v) d (i-1) i (by omega)
 let Q := min (ℓ (c.slope (F t) (i-1))) (ℓ (c.slope (F t) i))/2
 have p : 0 < Q := half_pos (lt_min x y)
 have j (x : ℤ) : ContinuousOn (fun t => ℓ (c.slope (F t) x)) unitIntervalSet := by
    have z (u : ℝ) : ContinuousOn (fun t => F t u) unitIntervalSet :=
      q.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h, mem_univ _⟩)
    exact ℓ.continuous.comp_continuousOn ((show ContinuousOn (fun t :
            ℝ => (c.knots (x+1)-c.knots x)⁻¹) _ from continuousOn_const).smul
        ((z (c.knots (x+1))).sub (z (c.knots x))))
 let N:Set ℝ:= unitIntervalSet ∩ {t| Q<ℓ (c.slope (F t) (i-1)) ∧ Q<ℓ (c.slope (F t) i)}
 let M := Ioo (c.knots (i-1)) (c.knots (i+1))
 refine ⟨N, M, ?_, Ioo_mem_nhds ((c.strictMono (show i-1 < i by omega)).trans_le a) k, ℓ, Q, p, ?_⟩
 · apply inter_mem self_mem_nhdsWithin
   have H : Q < min (ℓ (c.slope (F t) (i-1))) (ℓ (c.slope (F t) i)) := by unfold Q at *; linarith
   filter_upwards [(j (i-1) t v) (Ioi_mem_nhds (lt_min_iff.mp H).1),
       (j i t v) (Ioi_mem_nhds (lt_min_iff.mp H).2)] with t h v using And.intro h v
 · intro t w u U' v' vZ
   exact slope_bound_on_intervals (i-1) i (by omega) t (U t w.1) w.2.1.le w.2.2.le u
     (Ioo_subset_Icc_self U') v' (Ioo_subset_Icc_self vZ)

end

end OAI.Topology.Schoenflies

namespace OAI.Topology.Schoenflies

open Set Function Filter _root_.Topology Metric
open scoped ContDiff NNReal _root_.Topology Function Complex
noncomputable section

variable {f g h : PlaneCurve}

lemma HasPositiveSecants.reparam {a : ℝ→ ℝ} {F : ℝ→PlaneCurve} {t x : ℝ}
    (s : HasPositiveSecants F (a t) x)
   (q : Tendsto a (𝓝[unitIntervalSet] t) (𝓝[unitIntervalSet] (a t))) : HasPositiveSecants
     (F∘a) t x := by
 obtain ⟨N, M, v, m, ℓ, e, u, h⟩ := s
 exact ⟨a ⁻¹' N, M, q v, m, ℓ, e, u, fun t k => h _ k⟩

lemma RegularIsotopy.reparam {F : ℝ→ PlaneCurve} (f : RegularIsotopy F) {a : ℝ→ℝ}
    (c : ContinuousOn a unitIntervalSet) (d : MapsTo a unitIntervalSet unitIntervalSet) :
    RegularIsotopy (F∘a) := by
 refine ⟨?_, fun t k => f.curve _ (d k), fun t k x => (f.positive_secants _ (d k) x).reparam ?_⟩
 · exact f.cont.comp ( (c.comp continuous_fst.continuousOn mapsTo_fst_prod).prodMk
       continuous_snd.continuousOn) (fun z k => ⟨d k.1, k.2⟩ )
 · exact (c t k).tendsto_nhdsWithin d

private def startTime (t : ℝ) : ℝ := min 1 (3*t)

private def endTime (t : ℝ) : ℝ := max 0 (3*t-2)

private theorem startTime_mapsTo : MapsTo startTime unitIntervalSet unitIntervalSet := by
 intro t v; exact ⟨le_min zero_le_one (by linarith [v.1]), min_le_left ..⟩

private theorem endTime_mapsTo : MapsTo endTime unitIntervalSet unitIntervalSet := by
 intro t v; exact ⟨le_max_left .., max_le zero_le_one (by linarith [v.2])⟩

private lemma RegularIsotopy.positive_secants_congr {F G : ℝ→PlaneCurve} {r : ℝ} {p : Set ℝ}
    (q : EqOn F G p)
      {x : ℝ} (s : HasPositiveSecants F x r) (h : p∈𝓝[unitIntervalSet] x) :
        HasPositiveSecants G x r := by
  obtain ⟨N, M, v, m, l, e, u, k⟩ := s
  exact ⟨N∩p, M, inter_mem v h, m, l, e, u, fun t v => by rw[← q v.2]; exact k t v.1⟩

lemma RegularlyIsotopic.trans (p : RegularlyIsotopic f g) (q : RegularlyIsotopic g h) :
    RegularlyIsotopic f h := by
 classical
 obtain ⟨F, a, b, c⟩ := p
 obtain ⟨G, u, v, l⟩ := q
 let F' := F ∘ startTime; let G' := G ∘ endTime
 have f0 : RegularIsotopy F' := a.reparam (by unfold startTime; fun_prop) startTime_mapsTo
 have f1 : RegularIsotopy G' := u.reparam (by unfold endTime; fun_prop) endTime_mapsTo
 let V := fun x : ℝ => if x ≤ 1/2 then F' x else G' x
 have cau {x : ℝ} (h : x < 2/3 ∧ 1/3 < x) : F' x = G' x := by
   dsimp [F', G', startTime, endTime]
   rw [min_eq_left (by linarith [h.2]), max_eq_left (by linarith [h.1]), c, v]
 have P : EqOn F' V (Iio (2/3)) := by
   intro x u
   by_cases p : x ≤ 1/2
   · exact (ite_eq_left p).symm
   exact Eq.trans (cau (show x < 2/3 ∧ 1/3 < x from ⟨u, by linarith [lt_of_not_ge p]⟩))
     (ite_eq_right p).symm
 have Q : EqOn G' V (Ioi (1/3)) := by
   intro x u
   by_cases p : x ≤ 1/2
   · exact Eq.trans (cau (show x < 2/3 ∧ 1/3 < x from ⟨by linarith, u⟩)).symm (ite_eq_left p).symm
   exact (ite_eq_right p).symm
 refine ⟨V, ⟨?_, fun x i => ?_, fun x i y => ?_⟩, ?_, ?_⟩
 · intro z h
   by_cases q : z.1 ≤ 1/2
   · apply (f0.cont z h).congr_of_eventuallyEq_of_mem _ h
     filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt
           (Iio_mem_nhds (show z.1 < 2/3 by linarith)))] with t j
     exact (congrFun (P j) t.2).symm
   · apply (f1.cont z h).congr_of_eventuallyEq_of_mem _ h
     filter_upwards [nhdsWithin_le_nhds (continuous_fst.continuousAt
           (Ioi_mem_nhds (show 1/3 < z.1 by linarith [lt_of_not_ge q])))] with t j
     exact (congrFun (Q j) t.2).symm
 · by_cases p : x ≤ 1/2
   · rw [← P (show x < 2/3 by linarith)]; exact f0.curve _ i
   rw [← Q (show 1/3 < x by linarith [lt_of_not_ge p])]; exact f1.curve _ i
 · by_cases p : x ≤ 1/2
   · exact RegularIsotopy.positive_secants_congr P (f0.positive_secants _ i y)
       (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith)))
   exact RegularIsotopy.positive_secants_congr Q (f1.positive_secants _ i y)
     (nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith [lt_of_not_ge p])))
 · dsimp [V, F', startTime]; norm_num [b]
 dsimp [V, G', endTime]; norm_num [l]

end

end OAI.Topology.Schoenflies

namespace OAI.Topology.Schoenflies

open scoped ContDiff NNReal _root_.Topology Function Complex
open Set Function Filter _root_.Topology Metric
noncomputable section

variable {n : ℕ} {c : PeriodicPartition n} {f g h : PlaneCurve}

private def earFraction (c : PeriodicPartition n) : ℝ :=
  (c.knots 0 - c.knots (-1))/(c.knots 1 - c.knots (-1))

private def chordPoint (c : PeriodicPartition n) (f : PlaneCurve) : ℂ :=
  (1 - earFraction c) • f (c.knots (-1)) + earFraction c • f (c.knots 1)

private theorem earFraction_mem (c : PeriodicPartition n) : earFraction c ∈ Ioo 0 1 := by
 have X : c.knots (-1) < c.knots 1 := c.strictMono (by norm_num)
 exact ⟨div_pos (sub_pos.mpr (c.strictMono (by norm_num))) (sub_pos.mpr X),
     (div_lt_one (sub_pos.mpr X)).mpr (by linarith [c.strictMono (show (0 : ℤ) < 1 by norm_num)])⟩

private def flattenedVertex (c : PeriodicPartition n) (f : PlaneCurve) (k : ℤ) : ℂ := by
 classical exact if f (c.knots k) = f (c.knots 0) then chordPoint c f else f (c.knots k)

private theorem flattenedVertex_periodic {c : PeriodicPartition n} (p : Periodic f 1) :
    Periodic (flattenedVertex c f) (n : ℤ) := by
 intro i; simp only [flattenedVertex, c.add_period, p (c.knots i)]

private theorem flattenedVertex_of_ne (x : IsJordanCurve f) {i : ℤ} (h : 0 < i) (v : i < (n : ℤ)) :
    flattenedVertex c f i = f (c.knots i) := by
 have t : i < (0:ℤ)+n := by simpa using v
 exact ite_eq_right ((x.injective_mod_period _ _ (c.strictMono h)
       ((c.add_period 0) ▸ (c.strictMono t))).symm)

@[simp] private theorem flattenedVertex_zero (c : PeriodicPartition n) (f : PlaneCurve) :
    flattenedVertex c f 0 = chordPoint c f := by
  simp[flattenedVertex]

@[simp] private theorem flattenedVertex_one (r : IsJordanCurve f) (h : 3 ≤ n) :
    flattenedVertex c f 1 = f (c.knots 1) :=
  flattenedVertex_of_ne r (by norm_num) (by omega)

@[simp] private theorem flattenedVertex_neg_one (r : IsJordanCurve f) (h : 3 ≤ n) :
    flattenedVertex c f (-1) = f (c.knots (-1)) := by
 have t : (0:ℤ)< -1+n := by omega
 exact ite_eq_right (r.injective_mod_period _ _ (c.strictMono (by norm_num))
     ((c.add_period (-1)) ▸ c.strictMono t))

private abbrev flattenEar (c : PeriodicPartition n) (f : PlaneCurve) :=
  c.polygonalCurve (flattenedVertex c f)

private lemma flattenEar_off_arc (q : IsJordanCurve f) (u : IsPiecewiseLinear c f) (r : 3 ≤ n) :
 EqOn (flattenEar c f) f (Icc (c.knots 1) (c.knots (-1+n))) := by
 intro x hx
 obtain ⟨k, h, v⟩ := c.exists_interval x
 have kl : (1 : ℤ) ≤ k := by
    have H : 1 < k+1 := c.strictMono.lt_iff_lt.mp (lt_of_le_of_lt hx.1 v)
    omega
 have ku : k ≤ -1+n := c.strictMono.le_iff_le.mp (h.trans hx.2)
 rcases lt_or_eq_of_le ku with i|i
 · let h0 : x ∈ c.interval k := ⟨h, v.le⟩
   refine (c.polygonalCurve_eq _ h0).trans (Eq.trans ?_
       (((congrFun u.eq_polygonalCurve x).trans (c.polygonalCurve_eq _ h0)).symm))
   simp only [PeriodicPartition.interpolate, Function.comp_apply, flattenedVertex_of_ne (c := c)
       (i := k) q (by omega) (by omega), flattenedVertex_of_ne (c := c) (i := k+1) q (by omega)
       (by omega)]
 subst k
 have v0 : x = c.knots (-1+n) := le_antisymm hx.2 h
 unfold flattenEar; rw [v0, c.polygonalCurve_knot]; exact flattenedVertex_of_ne q (by omega) (by omega)

private lemma slope_flattenEar (k : ℤ) (q : IsJordanCurve f) (_u : IsPiecewiseLinear c f)
    (r : 3 ≤ n)
   (h : k = -1 ∨ k = 0) : c.slope (flattenEar c f) k = (c.knots 1-c.knots (-1))⁻¹ •
     (f (c.knots 1)-f (c.knots (-1))) := by
 unfold PeriodicPartition.slope
 let K := c.knots 0 - c.knots (-1); let L := c.knots 1 - c.knots 0
 have A : 0 < K := sub_pos.mpr (c.strictMono (by norm_num)); have B : 0 < L := sub_pos.mpr (c.strictMono (by norm_num));
 have e : c.knots 1-c.knots (-1)=K+L := by dsimp[K,L]; ring
 have T : 0<K+L:=by linarith
 rcases h with h|h
 · subst h; simp only [Int.reduceNeg, neg_add_cancel, c.polygonalCurve_knot, flattenedVertex_neg_one q r, flattenedVertex_zero, chordPoint, earFraction]
   rw [e]; change K⁻¹ • ((1-(K/(K+L))) • _ + (K/(K+L)) • _- _) = _
   have h {y z : ℂ} : K⁻¹ • ((1-(K/(K+L))) • y + (K/(K+L)) • z-y) = (K+L)⁻¹ • (z-y) := by
     apply Complex.ext <;> simp only [Complex.smul_im, Complex.sub_im, Complex.add_im, Complex.smul_re, Complex.sub_re, Complex.add_re, smul_eq_mul] <;> field_simp <;> ring
   exact h
 subst h; simp only [zero_add, c.polygonalCurve_knot, flattenedVertex_zero, flattenedVertex_one q r, chordPoint, earFraction]
 rw [e]; change L⁻¹ • (_-((1-(K/(K+L))) • _ + (K/(K+L)) • _)) = _
 have h {y z : ℂ} : L⁻¹ • (z-((1-(K/(K+L))) • y + (K/(K+L)) • z)) = (K+L)⁻¹ • (z-y) := by
    apply Complex.ext <;> simp only [Complex.smul_im, Complex.sub_im, Complex.add_im, Complex.smul_re, Complex.sub_re, Complex.add_re, smul_eq_mul] <;> field_simp <;> ring
 exact h

-- Consecutive slopes not vary on short interval.
lemma IsPiecewiseLinear.flattenEar_sub {f : PlaneCurve} (u : IsPiecewiseLinear c f)
    (p : IsJordanCurve f) (r : 4 ≤ n)
   {x y : ℝ} (h : x ∈ Set.Icc (c.knots (-1)) (c.knots 1))(j : y ∈ Set.Icc (c.knots (-1))
       (c.knots 1)) :
   flattenEar c f x - flattenEar c f y =
      (x-y) • ( (c.knots 1-c.knots (-1))⁻¹ • (f (c.knots 1)-f (c.knots (-1)))) := by
 let g := flattenEar c f; let v := ((c.knots 1-c.knots (-1))⁻¹ • (f (c.knots 1)-f (c.knots (-1))))
 have A (x : ℝ) (h : x ∈ Set.Icc (c.knots (-1)) (c.knots 1)) :
     g x = g (c.knots 0)+(x-c.knots 0) • v := by
   have S {k} (a : k = -1 ∨ k = 0) (w : x ∈ c.interval k) (m : c.knots 0 ∈ c.interval k) :
       g x-g (c.knots 0) = (x-c.knots 0) • v := by
     rw [(c.piecewiseLinear_polygonalCurve (flattenedVertex c f)).sub_eq_smul_slope w m]
     exact congrArg _ (slope_flattenEar k p u (by omega) a)

   rcases le_total x (c.knots 0) with k|k
   all_goals rw [add_comm (g (c.knots 0))]

   · exact eq_add_of_sub_eq (S (Or.inl rfl) (show x ∈ c.interval (-1) from ⟨h.1, by simpa using k⟩)
         (by simpa only [neg_add_cancel] using c.right_mem_interval (-1)))
   · exact eq_add_of_sub_eq (S (Or.inr rfl) (show x ∈ c.interval 0 from ⟨k, by simpa using h.2⟩)
         (c.left_mem_interval 0))
 change g x-g y = (x-y) • v
 rw [A x h, A y j, show x-y = (x-c.knots 0)-(y-c.knots 0) by ring]; module

namespace DualBasis
variable {v w : ℂ} {e f : ℝ}

lemma exists_functional (d : cross v w ≠ 0) (x y : ℝ) : ∃ ξ : ℂ→L[ℝ]ℝ, ξ v = x ∧ ξ w = y := by
 let a : ℝ := x*w.im-y*v.im
 let b : ℝ := v.re*y-w.re*x
 refine ⟨(a/cross v w) • Complex.reCLM + (b/cross v w) • Complex.imCLM, ?_, ?_⟩
 all_goals simp only [add_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
 all_goals field_simp
 all_goals dsimp [cross, a, b]; ring

end DualBasis

private lemma ne_of_injOn {x : ℝ} (p : Periodic f 1) (h : InjOn f (Ico x (x+1))) {a b : ℝ}
    (u : a < b) (v : b < a+1) :
    f a ≠ f b := by
 intro e

 let k : ℤ := ⌊a-x⌋
 have m : x≤ a-(k:ℝ) := by dsimp[k]; linarith [Int.floor_le (a-x)]
 have w : a-(k:ℝ)< x+1:= by dsimp[k]; linarith [Int.lt_floor_add_one (a-x)]
 have R (x : ℝ)(k : ℤ) : f (x-(k : ℝ)) = f x := by
   simpa [sub_eq_add_neg, zsmul_eq_mul] using p.zsmul (-k) x
 by_cases n : b-(k : ℝ) < x+1
 · exact (show a - k ≠ b-(k : ℝ) from by intro h; linarith) (h ⟨m, w⟩ ⟨by linarith, n⟩ (by rwa [R, R]))
 have j : b-(k+1 : ℤ) ∈ Ico x (x+1) := by
   push Not at n
   push_cast; constructor <;> linarith
 have X := h ⟨m, w⟩ j (show f _ = f _ by rwa[R, R]); push_cast at X; linarith

private lemma exists_chord_projection (x : IsJordanCurve f) (u : IsPiecewiseLinear c f)
    (k : InGeneralPosition c f) (h : 4 ≤ n) :
 ∃ ℓ : ℂ→L[ℝ]ℝ, ∀ t ∈ Icc (c.knots (-1)) (c.knots 1),
    ℓ (f t) = ℓ (f (c.knots (-1)))+(t-c.knots (-1)) ∧ ℓ (flattenEar c f t)=ℓ (f t) := by
 let A := f (c.knots (-1)); let B := f (c.knots 0); let C := f (c.knots 1)
 obtain ⟨ℓ, L, H⟩ :
     ∃ ℓ : ℂ→L[ℝ]ℝ, ℓ (B-A) = c.knots 0-c.knots (-1) ∧ ℓ (C-A) = c.knots 1-c.knots (-1) :=
   DualBasis.exists_functional (k (-1) 0 1 (by norm_num) (by norm_num) (by omega)) _ _
 have a : flattenEar c f (c.knots (-1))=A := by unfold flattenEar; rw [PeriodicPartition.polygonalCurve_knot, flattenedVertex_neg_one x (by omega)]
 have v (t : ℝ)(b : t ∈ Set.Icc (c.knots (-1)) (c.knots 1)) :
     ℓ (flattenEar c f t) = ℓ A + (t-c.knots (-1)) := by
   have y := u.flattenEar_sub x h b (left_mem_Icc.mpr (c.strictMono.monotone (by norm_num)))
   have j : ℓ (f (c.knots 1)-f (c.knots (-1))) = _ := H
   rw [← a]
   have z := congrArg ℓ y
   simp only [map_sub, map_smul, smul_eq_mul] at L H z j
   have Q : c.knots 1 - c.knots (-1) ≠ 0 := (sub_pos.mpr (c.strictMono (by norm_num))).ne'
   unfold A B C at *
   rw[j, inv_mul_cancel₀ Q, mul_one] at z; linarith
 refine ⟨ℓ, fun t b => ?_⟩
 have R : ℓ (f t) = ℓ (f (c.knots (-1))) + (t-c.knots (-1)) := by
    have M {k : ℤ} (h : ℓ (c.slope f k) = 1) (v : t ∈ c.interval k) :
        ℓ (f t)=ℓ (f (c.knots k))+ (t-c.knots k) := by
       rw [← sub_eq_iff_eq_add']
       have m := congrArg ℓ (u.sub_eq_smul_slope v (c.left_mem_interval k)); simp only [map_sub, map_smul, h, smul_eq_mul, mul_one] at m; linarith
    rcases le_total t (c.knots 0) with p|q
    · have U : ℓ (c.slope f (-1)) = 1 := by
         unfold PeriodicPartition.slope; simp only [neg_add_cancel, map_smul, smul_eq_mul]
         erw [L]; exact inv_mul_cancel₀ (sub_pos.mpr (c.strictMono (by norm_num))).ne'
      exact M U ⟨b.1, by simpa using p⟩
    · have L' : c.knots 0-c.knots (-1) = ℓ (f (c.knots 0))-ℓ (f (c.knots (-1))) :=
        ((map_sub ℓ B A).symm.trans L).symm
      have H' : ℓ (f (c.knots 1))- ℓ (f (c.knots 0)) = c.knots 1-c.knots 0 := by
         have B : ℓ (f (c.knots 1))-ℓ (f (c.knots (-1))) = c.knots 1-c.knots (-1) := (map_sub ℓ C A).symm.trans H; linarith
      have U : ℓ (c.slope f 0) = 1 := by
         unfold PeriodicPartition.slope; simp only [zero_add, map_smul, smul_eq_mul, map_sub, H']; exact inv_mul_cancel₀ (sub_pos.mpr (c.strictMono (by norm_num))).ne'
      rw[M U (show t ∈ c.interval 0 from ⟨q, by simpa using b.2⟩)]
      linarith
 exact ⟨R, (v t b).trans R.symm⟩

private lemma mem_earTriangle (r : 4 ≤ n) (q : IsJordanCurve f) (k : IsPiecewiseLinear c f) (t : ℝ)
    (u : t ∈ Set.Icc (c.knots (-1)) (c.knots 1)) :
    f t ∈ earTriangle c f 0 ∧ flattenEar c f t ∈ earTriangle c f 0 := by
 let U := earTriangle c f 0
 let A := c.knots (-1); let Z := c.knots 0; let B := c.knots 1
 have Q := convex_convexHull ℝ ({f A, f Z, f B} : Set ℂ)
 have D : convexHull ℝ ({f A,f Z,f B} : Set ℂ)=U := by simp [A,B,Z,U,earTriangle]
 rw [D] at Q
 have I {x : ℝ}(p : x ∈ ({A, Z, B} : Set ℝ)) : f x ∈ U := by
    rw [←D]; apply subset_convexHull; rcases (show x=A∨x=Z∨x=B from p) with p|p|p <;> simp [p]
 have J {x : ℤ} {L : PlaneCurve} (u : t ∈ c.interval x)(h : IsPiecewiseLinear c L)(v :
       L (c.knots x) ∈ U)(w : L (c.knots (x+1)) ∈ U) :
     L t ∈ U := by
    have Q0 := c.fraction_mem u
    have s := Q v w (sub_nonneg.mpr Q0.2) Q0.1 (sub_add_cancel ..)
    rw [←(h.affine_on_interval x _ Q0)] at s; exact (c.point_fraction t x) ▸ s
 have e (i : ℤ) : flattenEar c f (c.knots i) = flattenedVertex c f i := c.polygonalCurve_knot ..
 have m : flattenedVertex c f 0 ∈ U := by
   obtain ⟨p, v⟩ := earFraction_mem c
   rw [flattenedVertex_zero]; exact Q (I (.inl rfl)) (I (.inr (.inr rfl))) (sub_nonneg.mpr v.le) p.le (sub_add_cancel ..)
 rcases le_total t Z with p|p
 · have u : t ∈ c.interval (-1) := ⟨u.1, by simpa [Z] using p⟩
   constructor
   · refine J u k (I (.inl rfl)) (I (.inr (.inl ?_))); simp [Z]
   refine J u (c.piecewiseLinear_polygonalCurve _) ?_ ?_
   · rw[e, flattenedVertex_neg_one q (by omega)]; exact I (.inl rfl)
   rw[e]; simpa only [neg_add_cancel] using m
 have v : t ∈ c.interval 0 := ⟨p, by simpa using u.2⟩
 constructor
 · exact J v k (I (.inr (.inl rfl))) (by simpa only [zero_add] using I (x := B) (.inr (.inr rfl)))
 refine J v (c.piecewiseLinear_polygonalCurve _) ?_ ?_
 · rw [e]; exact m
 rw [e, zero_add, flattenedVertex_one q (by omega)]; exact I (.inr (.inr rfl))

private def flattening (c : PeriodicPartition n) (f : PlaneCurve) (r : ℝ) : PlaneCurve :=
  (1-r)• f + r • flattenEar c f

private lemma flattening_periodic (h : IsJordanCurve f) (r : ℝ) :
    Periodic (flattening c f r) 1 := by
 intro z; simp only [flattening, Pi.add_apply, Pi.smul_apply, h.period z, (c.periodic_polygonalCurve _ (flattenedVertex_periodic h.period)) z]

private lemma eq_of_eq_at_time (h : IsJordanCurve f) (p : IsPiecewiseLinear c f) (r : 4 ≤ n)
    (t : ℝ) :
    EqOn (flattening c f t) f (Set.Icc (c.knots 1) (c.knots (-1+n))) := by
 intro x k; simp only [flattening, Pi.add_apply, Pi.smul_apply, flattenEar_off_arc h p (by omega) k]
 module

private lemma flattening_injective {t : ℝ} (x : t ∈ unitIntervalSet) (u : IsPiecewiseLinear c f)
    (p : IsJordanCurve f)
    (k : InGeneralPosition c f) (h : 4 ≤ n) (d : IsEar c f 0) : ∀ a b : ℝ, a < b → b < a+1 →
      flattening c f t a ≠ flattening c f t b := by
 let A := c.knots (-1); let X := c.knots 1; let Y := c.knots (-1+n)
 obtain ⟨ℓ, L⟩ := exists_chord_projection p u k h
 have M (s : ℝ) (v : s ∈ Set.Icc A X) : ℓ (flattening c f t s) = ℓ (f A)+ (s-A) := by
    have H := L s v; simp only [flattening, Pi.add_apply, Pi.smul_apply, map_add, map_smul, H.2, H.1, smul_eq_mul]; dsimp only [A]; ring
 have Z (s : ℝ)(v : s ∈ Set.Icc A X) : flattening c f t s ∈ earTriangle c f 0 := by
    obtain ⟨a, b⟩ := mem_earTriangle h p u s v
    exact convex_convexHull _ _ a b (sub_nonneg.mpr x.2) x.1 (sub_add_cancel ..)
 have B (s : ℝ)(v : s ∈ Set.Ioo X Y) : flattening c f t s ∉ earTriangle c f 0 := by
    rw [eq_of_eq_at_time p u h _ (Ioo_subset_Icc_self v : s ∈ Set.Icc X Y)]
    exact d s (by simpa only [zero_add, zero_sub] using v)
 have G : Y = A+1 := c.add_period (-1)
 intro y z v yv
 apply ne_of_injOn (flattening_periodic p t) (x := A) ?_ v yv
 intro a i b j eq
 rw [← G] at i j
 by_cases e : a ≤ X <;> by_cases r : b ≤ X
 · linarith [(M a ⟨i.1, e⟩), (M b ⟨j.1, r⟩), show ℓ (flattening c f t a)=ℓ (flattening c f t b) from congrArg ℓ eq]
 · exact False.elim (B b ⟨lt_of_not_ge r, j.2⟩ (eq ▸ Z a ⟨i.1, e⟩))
 · exact False.elim (B a ⟨lt_of_not_ge e, i.2⟩ (eq.symm ▸ Z b ⟨j.1, r⟩))
 push Not at *
 rw [eq_of_eq_at_time p u h t (show a ∈ Set.Icc X Y from ⟨e.le, i.2.le⟩),
     eq_of_eq_at_time p u h t (show b ∈ Set.Icc X Y from ⟨r.le, j.2.le⟩)] at eq
 by_contra q
 cases lt_or_gt_of_ne q with
 | inl w=> exact p.injective_mod_period _ _ w (by linarith [j.2,i.1]) eq
 | inr w=> exact p.injective_mod_period _ _ w (by linarith [i.2,j.1]) eq.symm

private lemma isotopic_flattenEar (h : 4 ≤ n) (f : PlaneCurve) (q : IsJordanCurve f)
    (p : IsPiecewiseLinear c f) (k : InGeneralPosition c f) (d : IsEar c f 0) :
    RegularlyIsotopic f (flattenEar c f) := by
 unfold RegularlyIsotopic
 refine ⟨flattening c f, RegularIsotopy.of_piecewiseLinear (c := c) (by omega) (fun t i => ?_)
     (fun t i => ⟨flattening_periodic q t, ?_, flattening_injective i p q k h d⟩)
     ?_, by simp[flattening], by simp[flattening]⟩
 · refine ⟨fun z v h => ?_⟩
   simp only [flattening, Pi.add_apply, Pi.smul_apply, p.affine_on_interval z v h,
       (c.piecewiseLinear_polygonalCurve (flattenedVertex c f)).affine_on_interval z v h]
   module
 · exact (continuous_const.smul q.cont).add (continuous_const.smul (c.continuous_polygonalCurve _))
 apply Continuous.continuousOn
 show Continuous (fun x : ℝ×ℝ => (1-x.1) • f x.2 + x.1 • flattenEar c f x.2)
 exact ((continuous_const.sub continuous_fst).smul (q.cont.comp continuous_snd)).add
   (continuous_fst.smul ((c.continuous_polygonalCurve _).comp continuous_snd))

private def skipVertex (n : ℕ) (i : ℤ) := i+1+i/n

private lemma skipVertex_add_period (h : 3 ≤ n) (i : ℤ) :
    skipVertex n (i+n) = skipVertex n i+(n+1 : ℤ) := by
 unfold skipVertex; have p := Int.add_mul_ediv_right i 1 (show (n : ℤ) ≠ 0 from by omega); rw [one_mul] at p; rw [p]; omega

private lemma skipVertex_add_mul (h : 3 ≤ n) (i k : ℤ) :
    skipVertex n (i+k*n) = skipVertex n i+k*(n+1) := by
 unfold skipVertex; rw[Int.add_mul_ediv_right _ _ (by omega)]; ring

private lemma skipVertex_strictMono (h : 3 ≤ n) : StrictMono (skipVertex n) := by
 intro i j m; unfold skipVertex
 have := Int.ediv_le_ediv (show 0 < (n : ℤ) by omega) m.le; omega

private lemma skipVertex_eq (_h : 3 ≤ n) {i : ℤ} (u : 0 ≤ i) (v : i < (n : ℤ)) :
    skipVertex n i = i+1 := by
  simp [skipVertex, Int.ediv_eq_zero_of_lt u v]

private def removeKnot (c : PeriodicPartition (n+1)) (h : 3 ≤ n) : PeriodicPartition n where
 knots i := c.knots (skipVertex n i)
 strictMono := c.strictMono.comp (skipVertex_strictMono h)
 add_period i:= by simp only [skipVertex_add_period h, ← Nat.cast_add_one]; exact c.add_period _

private lemma exists_residue (r : 3 ≤ n) (k : ℤ) : ∃ i j : ℤ, 0 ≤ i ∧ i < (n : ℤ) ∧ k = i+j*n := by
 refine ⟨k%n, k/n, Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega), ?_⟩
 rw [mul_comm, add_comm]; exact (Int.mul_ediv_add_emod ..).symm

private lemma exists_shifted_residue (r : 3 ≤ n) (k : ℤ) :
    ∃ i j : ℤ, -1 ≤ i ∧ i < (n : ℤ)-1 ∧ k = i+j*n := by
 obtain ⟨i, t, a, b, e⟩ := exists_residue r (k+1); exact ⟨i-1, t, by omega, by omega, by omega⟩

private lemma skipVertex_neg_one (h : 3 ≤ n) : skipVertex n (-1)=-1 := by
 have u : skipVertex n (-1+n) = skipVertex n (-1)+(n+1 : ℤ) := skipVertex_add_period h _
 rw [skipVertex_eq h (by omega) (by omega)] at u; omega

private lemma piecewiseLinear_removeKnot {c : PeriodicPartition (n+1)} (γ : IsJordanCurve f)
    (S : IsPiecewiseLinear c f) (r : 3 ≤ n) :
    IsPiecewiseLinear (removeKnot c r) (flattenEar c f) := by
 let g := flattenEar c f
 have v : Periodic g 1 := c.periodic_polygonalCurve _ (flattenedVertex_periodic γ.period)
 have u (x:ℝ)(j:ℤ) : g (x+j)=g x := by simpa [zsmul_eq_mul] using v.zsmul j x
 have k (x : ℤ) (a : -1 ≤ x) (b : x < (n : ℤ)-1) (t : ℝ)(h : t ∈ unitIntervalSet) :
     g ((removeKnot c r).point x t) = (1-t) • g ((removeKnot c r).knots x)+t • g
       ((removeKnot c r).knots (x+1)) := by
   unfold PeriodicPartition.point
   change g (((1-t)*c.knots (skipVertex n x)+ t*c.knots (skipVertex n (x+1)))) =
     (1-t) • g (c.knots (skipVertex n x))+ t • g (c.knots (skipVertex n (x+1)))
   rcases a.eq_or_lt with a|a
   · subst a
     rw [skipVertex_neg_one r, skipVertex_eq r (by omega : (-1 : ℤ)+1 ≥ 0)
         (by omega : (-1 : ℤ)+1 < n)]
     rw [show (-1 : ℤ)+1+1 = 1 from by norm_num]
     let A := c.knots (-1); let B := c.knots 1
     have z : A < B := c.strictMono (show (-1 : ℤ) < 1 by omega)
     have d (x : ℝ) (g : x ∈ Set.Icc A B) := S.flattenEar_sub γ (by omega) g (left_mem_Icc.mpr z.le)
     have V := d ((1-t)*A+t*B) (by constructor <;> nlinarith[h.1, h.2]); have W := d B (right_mem_Icc.mpr z.le)
     change g _ - g A = ((1-t)*A+t*B-A) • _ at V
     change g B - g A = (B-A) • _ at W
     change g _ = (1-t) • g A+ t • g B

     suffices U:g ((1-t)*A+t*B)-g A=t • (g B-g A) by rw [eq_add_of_sub_eq U]; module
     rw[V, W]; module
   have l : 0 ≤ x := by omega
   rw[skipVertex_eq r l (by omega), skipVertex_eq r (by omega : 0 ≤ x+1 )
       (by omega : x+1 < (n : ℤ))]
   exact (c.piecewiseLinear_polygonalCurve (flattenedVertex c f)).affine_on_interval (x+1) t h
 refine ⟨fun x t h => ?_⟩
 obtain ⟨i, j, a, b, y⟩ := exists_shifted_residue r x
 let C := removeKnot c r
 change g _ = (1-t) • g (C.knots x)+ t • g (C.knots (x+1))
 change g (((1-t)*C.knots x)+t*C.knots (x+1)) = _
 simp only [y, show i+j*n+1 = i+1+j*n from by ring, C.add_mul_period]
 rw [show (1-t)*(C.knots i+(j : ℝ))+_ = ((1-t)*C.knots i+t*C.knots (i+1)) + (j : ℝ) from ?_]
 · simp only [u]; exact k i a b t h
 ring

private lemma generalPosition_removeKnot {c : PeriodicPartition (n+1)} (P : IsJordanCurve f)
    (q : InGeneralPosition c f) (r : 3 ≤ n) :
    InGeneralPosition (removeKnot c r) (flattenEar c f) := by
 let s := flattenEar c f
 have X := c.periodic_polygonalCurve _ (flattenedVertex_periodic (c := c) P.period)
 have H (x : ℤ) : s ((removeKnot c r).knots x) = f (c.knots (skipVertex n x)) := by
   obtain ⟨i, j, a, b, u⟩ := exists_residue r x
   change c.polygonalCurve _ (c.knots (skipVertex n x)) = _; rw [u, skipVertex_add_mul r, ← Nat.cast_add_one, c.period X, c.period P.period]
   have iV := skipVertex_eq r a b
   rw [PeriodicPartition.polygonalCurve_knot]; rw [iV]; exact flattenedVertex_of_ne P (by omega) (by omega)
 intro i j k u v w
 dsimp only [s] at H; simp only [H]
 apply q
 · exact skipVertex_strictMono r u
 · exact skipVertex_strictMono r v
 erw [← skipVertex_add_period r]; exact skipVertex_strictMono r w

private lemma remove_first_ear (h : 3 ≤ n) (c : PeriodicPartition (n+1)) (f : PlaneCurve)
    (q : IsSimplePolygon c f) (D : IsEar c f 0) :
    ∃ d : PeriodicPartition n, ∃ g : PlaneCurve, RegularlyIsotopic f g ∧ IsSimplePolygon d g := by
 let g := flattenEar c f
 obtain ⟨p, S, V⟩ := q
 have W := isotopic_flattenEar (c := c) (by omega) f p S V D
 refine ⟨removeKnot c h, g, W, ⟨?_, piecewiseLinear_removeKnot p S h,
       generalPosition_removeKnot p V h⟩⟩
 obtain ⟨T, u, -, j⟩ := W
 unfold g; rw [←j]; exact u.curve _ (by simp[unitIntervalSet])

private def rotatePartition (c : PeriodicPartition n) (k : ℤ) : PeriodicPartition n where
 knots i := c.knots (k+i)
 strictMono i j p := c.strictMono (by omega)
 add_period i:=by rw [← add_assoc]; exact c.add_period _

private lemma isEar_rotate (_h : 3 ≤ n) (c : PeriodicPartition (n+1)) (f : PlaneCurve)
    (k : IsSimplePolygon c f)
   (j : ℤ)(w : IsEar c f j) : IsSimplePolygon (rotatePartition c j) f ∧
     IsEar (rotatePartition c j) f 0 := by
 refine ⟨⟨k.1, ⟨?zoom⟩, ?t⟩, ?ear⟩
 case zoom =>
   intro i v h; convert k.2.1.affine_on_interval (j+i) v h using 1 <;>
     simp only [rotatePartition, ←add_assoc]
 case t =>
   intro x y z P Q h
   apply k.2.2 (j+x) (j+y) (j+z) (by omega) (by omega) (by omega)
 intro s h
 have e := w s (show s ∈ Ioo (c.knots (j+1)) (c.knots (j-1+↑(n+1))) from ?_)
 · simpa only [earTriangle, rotatePartition, zero_sub, add_zero, zero_add, ←sub_eq_add_neg] using e
 · simpa only [rotatePartition, zero_add, zero_sub, ← add_assoc, ←sub_eq_add_neg] using h

theorem remove_ear : HasEarRemoval := by
 intro n c f p h k w
 obtain ⟨a, b⟩ := isEar_rotate h c f p k w
 exact remove_first_ear h _ _ a b

end

end OAI.Topology.Schoenflies
