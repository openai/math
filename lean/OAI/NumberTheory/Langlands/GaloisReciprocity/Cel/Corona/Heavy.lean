module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Budget
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Gem
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SkyBasic

/-!
# Atom masses and discreteness
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Corona

variable (s : Corona L) {F G : Score L}


lemma neg_measure (μ : Measure ℝ) (t : ℝ) : μ.map Neg.neg {t} = μ {-t} := by
  rw [Measure.map_apply measurable_neg (measurableSet_singleton _)]
  exact congrArg _ (Set.ext fun x => neg_eq_iff_eq_neg)

/-- As in P1 SkyBasic. -/
lemma twin_measure (i : Mode L) : (s.M i).map Neg.neg = s.M i.twin := by
  apply ((s.pure i).map measurable_neg).ext (s.pure _)
  intro t
  have : NullSingletonClass ((s.dark i).map Neg.neg) :=
    ⟨fun t => by rw [neg_measure]; simp⟩
  have k := s.signed i.twin
  simp only [Mode.twin_offset,Mode.twin_coeff] at k
  rw [neg_measure, M_singleton, M_singleton, ← neg_measure,(s.signed i).reflect.atom k]

lemma m_mate (p : Spot L) : s.m (mate p) = s.m p := by
  simp only [m,cmass,mate,measureReal_def,←s.twin_measure,neg_measure,neg_neg]

lemma idempotent_grid {Y} (h : RealGrid Y) (e : Y*Y=Y) (hp : 0 < s.ratio Y Y) :
    1 ≤ s.ratio Y Y := by
  have k := s.product_grid h h
  rw [e] at k
  nlinarith

variable {p : Spot L} {z : Frame L} {c : ℝ}

lemma ratio_pip : s.ratio (pip p z) (pip p z) = s.m p * ‖z‖^2 := by
  rw [ratio,tsum_eq_single p,atom_diag]; · simp [pip]
  intro q hq
  simp [atom_diag,pip,hq]

lemma single (hp : mate p = p) (hf : p.1.facet z = z) (hr : star z = z) :
    s.m p * ‖z*z‖^2 ≤ (s.m p * ‖z‖^2)^2 := by
  have hy : RealGrid (pip p z) := by
    refine ⟨(finite_singleton p).subset (fun q hq => ?_),pip_facet hf,fun q => ?_⟩
    · exact of_not_not fun e => hq (ite_eq_right e)
    · simp only [pip,mate_swap q p,hp,apply_ite star,hr,star_zero]
  have e : pip p z * pip p z = pip p (z*z) := by
    funext q; by_cases e : q=p <;> simp [pip,e]
  simpa only [e,ratio_pip, pow_two] using s.product_grid hy hy

lemma duo (hp : mate p ≠ p) (hf : p.1.facet z = z) (h : Stone z c) (hm : 0 < s.m p) :
    1 ≤ s.m p * (2*c) := by
  have atP : dab p z p = z := by simp [dab,pip,hp.symm]
  have atQ : dab p z (mate p) = star z := by simp [dab,pip,hp]
  have e : s.ratio (dab p z) (dab p z) = s.m p * (2*c) := by
    rw [ratio, tsum_eq_sum (s := {p,mate p}), Finset.sum_pair hp.symm,
      atom_diag,atom_diag,atP,atQ,h.mass,h.twin.mass,s.m_mate]
    · ring
    · intro q hq
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hq
      simp [atom_diag,dab_zero hq.1 hq.2]
  rw [←e]
  refine s.idempotent_grid (real_dab hf) ?_ (by rw [e]; exact mul_pos hm (mul_pos (by norm_num) h.pos))
  funext q
  rw [Pi.mul_apply]
  by_cases i : q=p
  · rw [i,atP,h.square]
  by_cases j : q=mate p
  · rw [j,atQ,h.twin.square]
  rw [dab_zero i j,zero_mul]

theorem at_stone (hf : p.1.facet z = z) (h : Stone z c) (hm : 0 < s.m p) :
    1 ≤ s.m p * (2*c) := by
  by_cases e : mate p = p
  · obtain ⟨hz,hk⟩ := h.fourth h.twin
    have hf' := mate_facet hf
    rw [e] at hf'
    have hl := s.single (z := z+star z) e (by rw [map_add,hf,hf'])
      (by rw [star_add,star_star,add_comm])
    apply le_of_mul_le_mul_left _ (mul_pos hm (pow_pos hz 2))
    calc
      _ ≤ s.m p * (2*c*‖(z+star z)*(z+star z)‖^2) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left hk hm.le
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*c by linarith [h.pos])]
  exact s.duo e hf h hm

lemma m_positive {i t} (h : t ∈ points (s.M i)) : 0 < s.m (i,t) :=
  div_pos (ENNReal.toReal_pos (ne_of_gt h) isCompact_singleton.measure_lt_top.ne) (by positivity)

lemma atom_lower {i : Mode L} (hf : i.facet z = z) (h : Stone z c)
    {t} (ht : t ∈ points (s.M i)) :
    2*π ≤ c * (s.M i).real {t} := by
  have hb := s.at_stone (p := (i,t)) hf h (s.m_positive ht)
  simp only [m,cmass,div_mul_eq_mul_div] at hb
  rw [le_div_iff₀ (by positivity)] at hb
  linarith

-- Local finiteness as in P1 SkyBasic.
lemma pts_finite (X : Mode L) (K) (hK : IsCompact K) :
    (K ∩ points (s.M X)).Finite := by
  by_contra hInf
  obtain ⟨n,hn⟩ := exists_nat_gt (X.peak * (s.M X).real K / (2 * π))
  obtain ⟨a,ha,rfl⟩ := Set.Infinite.exists_subset_card_eq hInf n
  apply (div_lt_iff₀ (by positivity)).mp hn |>.not_ge
  calc
    _ = ∑ _t ∈ a, 2 * π := by simp
    _ ≤ ∑ t ∈ a, X.peak * (s.M X).real {t} := Finset.sum_le_sum fun t ht =>
      s.atom_lower X.facet_e X.stone_unit (ha ht).2
    _ = X.peak * (s.M X).real (⋃ t ∈ a, ({t} : Set ℝ)) := by
      rw [measureReal_biUnion_finset _ (fun _ _ => measurableSet_singleton _)
        (fun _ _ => isCompact_singleton.measure_lt_top.ne), Finset.mul_sum]
      exact fun _ _ _ _ e => Set.disjoint_singleton.mpr e
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ X.peak_pos.le
      apply measureReal_mono _ hK.measure_lt_top.ne
      exact Set.iUnion₂_subset fun t ht => Set.singleton_subset_iff.mpr (ha ht).1

lemma ae_points (X : Mode L) : points (s.M X) ∈ ae (s.M X) := by
  have e : points (s.M X) = points (s.light X) := by simp [points, M_singleton]
  rw [e]
  exact ae_restrict_mem (countable_points _).measurableSet

lemma support_pts (X : Mode L) : (s.M X).support ⊆ points (s.M X) := by
  intro x hx
  by_contra he
  obtain ⟨K,hK,hm⟩ := exists_compact_mem_nhds x
  let P := K ∩ points (s.M X)
  have he' : x ∉ P := fun hp => he hp.2
  have : Pᶜ ∈ 𝓝 x := (s.pts_finite X K hK).isClosed.isOpen_compl.mem_nhds he'
  apply ((Measure.mem_support_iff_forall _).mp hx (K ∩ Pᶜ) (inter_mem hm this)).ne'
  exact measure_mono_null (show K ∩ Pᶜ ⊆ (points (s.M X))ᶜ from
    fun _ hx h => hx.2 ⟨hx.1,h⟩) (s.ae_points X)

lemma discrete (X : Mode L) (K) (hK : IsCompact K) :
    (K ∩ (s.M X).support).Finite :=
  (s.pts_finite X K hK).subset (Set.inter_subset_inter_right _ (s.support_pts X))

lemma real_stone {i : Mode L} (hf : i.facet z = z) (h : Stone z c)
    (hr : star z = z) (ht : 0 ∈ (s.M i).support) :
    4*π ≤ c * (s.M i).real {0} := by
  have e : i.twin = i := by
    by_contra he
    have h₂ : i.twin.facet z = z := by rw [←hr,i.twin_facet,hf]
    have hk := i.twin.facet_ne he z
    rw [hf,h₂] at hk
    have hz := h.mass
    rw [hk,norm_zero] at hz
    linarith [h.pos]
  have k := s.single (p := (i,0)) (by simp [mate,e]) hf hr
  rw [h.square,h.mass] at k
  have hp := mul_pos (s.m_positive (s.support_pts i ht)) h.pos
  have hb : 1 ≤ s.m (i,0) * c := by nlinarith
  simp only [m,cmass,div_mul_eq_mul_div] at hb
  rw [le_div_iff₀ (by positivity)] at hb
  linarith

theorem mass (X : UDual L.H) (h : X ≠ 1) (t)
    (ht : t ∈ (s.M (.wave X h)).support) :
    2 * π ≤ L.r * X.dim * (s.M (.wave X h)).real {t} := by
  obtain ⟨z,hz,f,-⟩ := Mode.gem X h
  exact s.atom_lower f hz (s.support_pts _ ht)

theorem center (X : UDual L.H) (h : X ≠ 1) (hx : HasRealType X)
    (ht : 0 ∈ (s.M (.wave X h)).support) :
    4*π ≤ L.r * X.dim * (s.M (.wave X h)).real {0} := by
  obtain ⟨z,hz,f,r⟩ := Mode.gem X h
  exact s.real_stone f hz (r hx) ht

theorem idem {Y : Tiles L} (hY : TileSet Y) (e : tileMul Y Y = Y)
    (h : ∃ i t, t ∈ (s.M i).support ∧ Y (i,t) ≠ 0) :
    1 ≤ charge s.m Y := by
  obtain ⟨Z,k,rfl⟩ := hY.real
  obtain ⟨i,t,ht,hz⟩ := h
  have hc : Continuous (Z (i,t)) := by
    rw [←k.facet (i,t)]
    exact Mode.continuous_facet ..
  have hpos := Frame.norm_pos_imp (Z (i,t)) hc (fun e =>
    hz (by rw [unroll,e]; rfl))
  have hr : 0 < s.ratio Z Z := by
    refine lt_of_lt_of_le ?_ ((s.atoms_grid k).le_tsum (i,t) (fun _ _ => s.atom_pos _ _))
    rw [atom_diag]
    exact mul_pos (s.m_positive (s.support_pts i ht)) (by positivity)
  rw [←scale_charge,s.scale_grid k,←ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (s.idempotent_grid k (unroll_injective e) hr)

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
