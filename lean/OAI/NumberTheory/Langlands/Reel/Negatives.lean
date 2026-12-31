module

public import OAI.NumberTheory.Langlands.Matched
public import OAI.NumberTheory.Langlands.Reel.Film
import OAI.NumberTheory.Langlands.UnitaryCore
import OAI.NumberTheory.Langlands.UDual.Schur
import OAI.NumberTheory.Langlands.LieInstance
import OAI.NumberTheory.Langlands.PeterWeyl
import OAI.NumberTheory.Langlands.SubMeasure

/-!
# Printing the complex negatives

Realizing compact mask parameters at sufficiently large fixed base quotient;
these give the archimedean part of tints.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

open MeasureTheory.Langlands Langlands
open _root_.MeasureTheory Set Topology
open scoped Matrix

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]


section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G]

private lemma quotient (X : URep G) : ∃ q : LieQuotient G, q.kernel = X.ρ.ker := by
  refine ⟨⟨X.ρ.ker, inferInstance, ?_⟩, rfl⟩
  let f := QuotientGroup.lift _ X.ρ le_rfl
  have c : Continuous f :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr X.continuous_ρ
  have i : Function.Injective f := (MonoidHom.ker_eq_bot_iff _).mp (by
    refine le_bot_iff.mp (fun x hx => ?_)
    induction x using QuotientGroup.induction_on
    exact (QuotientGroup.eq_one_iff _).mpr hx)
  have := IsMatrixLie.of_embedding f (c.isClosedEmbedding i).isEmbedding
  exact IsLie.isCompactLie _

private lemma small [T2Space G] {U : Set G} (hu : U ∈ 𝓝 1) :
    ∃ q : LieQuotient G, (q.kernel : Set G) ⊆ U := by
  obtain ⟨X,hX⟩ := urep_separate isOpen_interior.isClosed_compl
    (not_not.mpr (mem_interior_iff_mem_nhds.mpr hu))
  obtain ⟨q,r⟩ := quotient X
  refine ⟨q,?_⟩
  rw [r]
  intro x hx
  have e : X.ρ 1 = X.ρ x := by rw [map_one]; exact Eq.symm hx
  exact interior_subset (not_not.mp (fun h => hX x h e))


private lemma frame [T2Space G] {U : OpenSubgroup G} (X : URep U) :
    ∃ q : LieQuotient G, ∀ r ≥ q, ∀ a b : U, r.proj a = r.proj b → X.ρ a = X.ρ b := by
  obtain ⟨s,eq⟩ := quotient X
  obtain ⟨V,hV,H⟩ := IsLie.nss_zpow s.G
  have h : s.proj ⁻¹' V ∈ 𝓝 (1:U) :=
    (s.proj.continuous.tendsto 1) (by simpa using hV)
  rw [nhds_subtype_eq_comap] at h
  obtain ⟨W,w,hw⟩ := h
  obtain ⟨q,hq⟩ := small w
  refine ⟨q,fun r hr a b e => ?_⟩
  have one : X.ρ (b⁻¹ * a) = 1 := by
    change _ ∈ X.ρ.ker
    rw [← eq,← s.proj_eq_one]
    refine H _ (fun n => ?_)
    rw [← map_zpow]
    apply hw (a := _)
    apply hq
    apply LieQuotient.le_iff.mp hr
    rw [← r.proj_eq_one]
    simp [e]
  nth_rw 1 [← mul_inv_cancel_left b a, map_mul,one,mul_one]

end

variable {S : OpenSubgroup (AbsGal ℚ)} {C : Reel K}

def Reads (C : Reel K) (S : OpenSubgroup (AbsGal ℚ)) : Prop := C.mask.U = S

lemma Reads.paint (h : C.Reads S) (k) :
    C.paint (C.base.proj k) = 1 ↔ k ∈ galMask K S := by
  rw [paint_proj,GalCompact.artin_apply,GField.proj_eq_one,h]
  rfl


lemma Reads.paint_surj (h : C.Reads S) {a} (e : C.paint a = 1) :
    ∃ k : galMask K S, C.base.proj k = a := by
  obtain ⟨k,rfl⟩ := C.base.proj_surjective a
  exact ⟨⟨k,(h.paint _).mp e⟩,rfl⟩

lemma Reads.mask (h : C.Reads S) (g) : C.mask.proj g = 1 ↔ g ∈ S := by
  rw [GField.proj_eq_one,h]

lemma Reads.dye (h : C.Reads S) (k g) : C.dye k ((C.F k).proj g) = 1 ↔ g ∈ S := by
  simp [Reel.dye,h.mask]

lemma Reads.dye_surj (h : C.Reads S) (k) {a} (e : C.dye k a = 1) :
    ∃ g : S, (C.F k).proj g = a := by
  obtain ⟨g,rfl⟩ := (C.F k).surjective_proj a
  exact ⟨⟨g,(h.dye _ _).mp e⟩,rfl⟩

lemma Reads.index (h : C.Reads S) : C.mask.d = S.toSubgroup.index := by
  rw [← h,LField.index_U]

/-- Descend, extending by zero off the image. -/
lemma descend {A B E : Type} [Zero E] (p : A → B) (f : A → E)
    (e : ∀ a b, p a = p b → f a = f b) :
    ∃ g : B → E, (∀ a, g (p a) = f a) ∧ ∀ b, b ∉ range p → g b = 0 :=
  ⟨Function.extend p f 0, Function.FactorsThrough.extend_apply (fun _ _ => e _ _) _,
    fun _ n => Function.extend_apply' _ _ _ n⟩

section



open scoped Matrix.Norms.Elementwise

private lemma full_span {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (Y : UDual G) :
    Submodule.span ℂ (range Y.ρ) = ⊤ := by
  borelize G
  let M := Submodule.span ℂ (range Y.ρ)
  have p := Y.dim_pos
  have h (a b : Fin Y.dim) : Matrix.single a b (1:ℂ) ∈ M := by
    let f (g : G) : M :=
      ⟨(star (Y.ρ g a b)) • Y.ρ g, M.smul_mem _ (Submodule.subset_span (mem_range_self _))⟩
    have c := Y.urep.continuous_ρ
    have cf : Continuous f := ((c.matrix_elem a b).star.smul c).subtype_mk _
    suffices t : Matrix.single a b 1 =
        (Y.dim:ℂ) • (∫ g, f g ∂haarProb G).val by
      rw [t]
      exact M.smul_mem _ (Subtype.property _)
    ext i j
    let r := ((Matrix.entryLinearMap ℂ ℂ i j).comp M.subtype).toContinuousLinearMap
    change _ = (Y.dim:ℂ) * r _
    erw [← r.integral_comp_comm (cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    change _ = (Y.dim:ℂ) * ∫ g, star (Y.ρ g a b) * Y.ρ g i j ∂haarProb G
    simp_rw [mul_comm (star _)]
    erw [Y.schur]
    simp only [Matrix.single, eq_comm (a := a), eq_comm (a := b)]
    split <;> simp [p.ne']
    · assumption
    · rename_i hi; exact fun e f => hi ⟨e,f⟩
  refine top_unique (fun x _ => ?_)
  rw [Matrix.matrix_eq_sum_single x]
  refine M.sum_mem fun a _ => M.sum_mem fun b _ => ?_
  simpa [Matrix.smul_single] using M.smul_mem (x a b) (h a b)


end

lemma integral_read (h : C.Reads S) [MeasurableSpace K] [BorelSpace K]
    (f : C.base.G → ℂ) (cf : Continuous f) (z : ∀ a, C.paint a ≠ 1 → f a = 0) :
    (C.mask.d : ℂ) * (∫ a, f a ∂haarProb C.base.G) =
      ∫ k : galMask K S, f (C.base.proj k) ∂haarProb (galMask K S) := by
  let U := galMask K S
  have j : MeasurableEmbedding U.subtypeₜ :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have cz (k : K) (hk : k ∉ range U.subtypeₜ) : f (C.base.proj k) = 0 :=
    z _ (fun e => hk ⟨⟨k,(h.paint k).mp e⟩,rfl⟩)
  rw [← (haarProb_preserving C.base.proj C.base.proj_surjective).map_eq,
    integral_map (by fun_prop) cf.aestronglyMeasurable, ← index_smul_comap_haarProb U,
    ← Nat.cast_smul_eq_nsmul ENNReal, integral_smul_measure,galMask.index,← h.index]
  simp only [ENNReal.toReal_natCast, Complex.real_smul,Complex.ofReal_natCast]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero cz, ← j.map_comap,
    j.integral_map]; rfl


def Negative (C : Reel K) (P : Param (galMask K S)) {n}
    (T : C.base.G → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ k : galMask K S, (T (C.base.proj k)).trace = P.char k) ∧
    ∀ {D} (τ : C.Tint D n), τ.T = T → τ.Arch

/-- Realize compact negatives at any sufficiently fine base. -/
theorem exists_negative (P : Param (galMask K S)) {n} (d : P.dim = n) (s : P.Simple) :
    ∃ q, ∀ (C : Reel K), q ≤ C.base → C.Reads S →
      ∃ T : C.base.G → Matrix (Fin n) (Fin n) ℂ, C.Negative P T := by
  let U := galMask K S
  obtain ⟨X,rfl⟩ : ∃ X : UDual U, X.toParam = P := ⟨_, P.toParam_irrep P.unitary_of_compact s⟩
  rw [X.dim_toParam] at d
  subst n
  obtain ⟨q,g⟩ := frame X.urep
  refine ⟨q,fun C h r => ?_⟩
  obtain ⟨T,e,z⟩ := descend _ X.ρ (g C.base h)
  have zero (a) (n : C.paint a ≠ 1) : T a = 0 := by
    refine z a ?_
    rintro ⟨k,rfl⟩
    exact n ((r.paint k).mpr k.property)
  have c : Continuous T := by
    have onU : ContinuousOn (T ∘ C.base.proj) (U : Set K) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact X.urep.continuous_ρ.congr (fun k => (e k).symm)
    apply C.base.isQuotientMap_proj.continuous_iff.mpr

    rw [continuous_iff_continuousAt]
    intro k
    by_cases hk : k ∈ U
    · exact onU.continuousAt (U.isOpen.mem_nhds hk)
    · refine continuousAt_const (y := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [U.isClosed.isOpen_compl.mem_nhds hk]
      exact fun x hx => zero _ (mt (r.paint x).mp hx)
  refine ⟨T,fun k => by rw [e k,X.char_toParam]; rfl, fun {D} τ eq => ?_⟩
  subst T
  refine {
    pos := X.dim_pos
    continuous := c
    T_one := by simpa using e 1
    T_zero := fun {a} => zero a
    span := top_unique ((full_span X).ge.trans (Submodule.span_mono
      (range_subset_iff.mpr (fun k => ⟨_,e k⟩))))
    T_mul := ?_
    T_inv := ?_
    schur := ?_
  }
  · intro a ha b
    by_cases hb : C.paint b = 1
    · obtain ⟨k,rfl⟩ := r.paint_surj ha
      obtain ⟨l,rfl⟩ := r.paint_surj hb
      rw [e k,e l,← map_mul,← map_mul]
      exact e (k*l)
    · rw [zero b hb,mul_zero, zero _ (by simpa [ha] using hb)]
  · intro a
    by_cases ha : C.paint a = 1
    · obtain ⟨k,rfl⟩ := r.paint_surj ha
      rw [e k,← map_inv,← X.urep.ρ_inv]
      exact e k⁻¹
    · rw [zero a ha,zero _ (by simpa using ha),Matrix.conjTranspose_zero]

  · intro i j a b
    borelize K
    have n : (C.mask.d : ℂ) ≠ 0 := by exact_mod_cast C.mask.d_pos.ne'
    apply mul_left_cancel₀ n
    rw [integral_read r _ (by fun_prop) (fun x hx => by simp [zero x hx])]
    simp_rw [e]
    erw [X.schur]
    split_ifs <;> simp [n]

/-- Compact simple trace on a mask factors through a Lie level. -/
theorem trace_frame {P : Param (galMask K S)} (s : P.Simple) :
    ∃ q : LieQuotient K, ∀ a b : galMask K S, q.proj a = q.proj b → P.char a = P.char b := by
  obtain ⟨X,rfl⟩ : ∃ X : UDual (galMask K S), X.toParam = P :=
    ⟨_, P.toParam_irrep P.unitary_of_compact s⟩
  obtain ⟨q,g⟩ := frame X.urep
  refine ⟨q,fun a b e => ?_⟩
  simpa only [X.char_toParam] using! congrArg Matrix.trace (g q le_rfl a b e)

end OAI.NumberTheory.Langlands.Reel
