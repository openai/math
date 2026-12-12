module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSFlag

/-!
# Local coordinates for horizontal families

On horizontal families, the projections give real-analytic coordinates. We also need
the ordinary holomorphic coordinates (subspaces as graphs).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

open Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
variable {M : Model V}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace Model

def adjointFun (M : Model V) : Op V → V → V :=
  let b : M.h.SeparatingLeft := fun v h => M.nondeg v fun w => M.symm.eq_iff.mp (h w)
  fun T x => (sesq_bijective M.h b).surjective.hasRightInverse.choose ((M.h x).comp T.toLinearMap)

lemma adjointFun_h (M : Model V) (T : Op V) (x y : V) :
    M.h (M.adjointFun T x) y = M.h x (T y) :=
  let b : M.h.SeparatingLeft := fun v h => M.nondeg v fun w => M.symm.eq_iff.mp (h w)
  DFunLike.congr_fun ((sesq_bijective M.h b).surjective.hasRightInverse.choose_spec
    ((M.h x).comp T.toLinearMap)) y

def adjointOp (M : Model V) (T : Op V) : Op V :=
  LinearMap.toContinuousLinearMap {
    toFun := M.adjointFun T
    map_add' := fun x y => M.ext_left fun v => by simp [adjointFun_h]
    map_smul' := fun c x => M.ext_left fun v => by simp [adjointFun_h]
  }

/-- Adjoint, as a real continuous linear map for real-analyticity. -/
def adjoint (M : Model V) : Op V →L[ℝ] Op V :=
  have : FiniteDimensional ℝ (Op V) := FiniteDimensional.trans ℝ ℂ _
  have h (T : Op V) (x y : V) : M.form (M.adjointOp T x) y = M.form x (T y) :=
    M.adjointFun_h T x y
  LinearMap.toContinuousLinearMap {
    toFun := M.adjointOp
    map_add' := by
      intro T U
      ext x
      exact M.ext_left fun v => by simp [← M.form_apply, h]
    map_smul' := by
      intro t T
      ext x
      exact M.ext_left fun v => by simp [← M.form_apply, h]
  }

lemma adjoint_h (M : Model V) (T : Op V) (x y : V) :
    M.h (M.adjoint T x) y = M.h x (T y) := M.adjointFun_h T x y

end Model

namespace Flag

lemma adjoint_P (F : Flag M) (i : ℤ) : M.adjoint (F.P i) = F.P i := by
  ext x
  exact M.ext_left fun y => (M.adjoint_h _ _ _).trans (F.P_symm _ _ _).symm

end Flag

variable {x : E}

lemma Horizontal.lift_op {F : E → Fil V} (hf : Horizontal F x)
    {i : ℤ} (A : Op V) (hA : ∀ v, A v ∈ F x i) :
    ∃ T : E → Op V, T x = A ∧ AnalyticAt ℂ T x ∧ ∀ᶠ z in 𝓝 x, ∀ v, T z v ∈ F z i := by
  let b := Module.finBasis ℂ V
  choose s hs he _ using fun j => hf.lift i _ (hA (b j))
  let L j := ContinuousLinearMap.smulRightL ℂ V V (b.coord j).toContinuousLinearMap
  let T := ∑ j, fun z => L j (s j z)
  have Tapply z v : T z v = ∑ j, b.repr v j • s j z := by
    simp [T, L]
  refine ⟨T, ?_, Finset.analyticAt_sum _ (fun j _ => ((L j).analyticAt _).comp (hs j).hol), ?_⟩
  · ext v
    rw [Tapply]
    simp_rw [he, ← map_smul]
    rw [← map_sum, b.sum_repr]
  · filter_upwards [eventually_all.mpr (fun j => (hs j).mem)] with z hz v
    rw [Tapply]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hz j)

namespace Flag

variable {i : ℤ}

/-- To recover a given vector `v` in a subspace from its projection, using a generating
system `T`. Basic identity. -/
private lemma inverse_test (B : Flag M) {A : Op V}
    (h : IsUnit (1 - B.P i + A)) (v : V) :
    B.P i (A (Ring.inverse (1 - B.P i + A) v)) = B.P i v := by
  let x := Ring.inverse (1 - B.P i + A) v
  have h' : (1 - B.P i + A) x = v :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ h) v
  calc
    _ = B.P i (A x) := rfl
    _ = B.P i ((1 - B.P i + A) x) := by simp
    _ = _ := by rw [h']

private lemma gram_formula (B F : Flag M)
    (hr : Module.finrank ℂ (F.fil i) ≤ Module.finrank ℂ (B.fil i))
    (T : Op V) (hT : ∀ v, T v ∈ F.fil i)
    (h : IsUnit (1 - B.P i + M.adjoint T * T)) :
    T * Ring.inverse (1 - B.P i + M.adjoint T * T) * M.adjoint T = F.P i := by
  let L : F.fil i →ₗ[ℂ] B.fil i :=
    ((B.P i * M.adjoint T).toLinearMap.domRestrict _).codRestrict _ fun _ => B.P_mem _ _
  have hs : Function.Surjective L :=
    fun v => ⟨⟨_, hT _⟩, Subtype.ext ((B.inverse_test h v).trans (B.P_eq v.2))⟩
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm hr (L.finrank_le_finrank_of_surjective hs))).mpr hs
  ext v
  have he : M.adjoint T (F.P i v) = M.adjoint T v := by
    refine M.ext_left fun w => ?_
    rw [M.adjoint_h, M.adjoint_h]
    exact M.symm_iff.mp (F.h_P v (hT w))
  refine congrArg Subtype.val (hi (a₁ := ⟨_,hT _⟩) (a₂ := ⟨_,F.P_mem i v⟩) ?_)
  exact Subtype.ext ((B.inverse_test h (M.adjoint T v)).trans
    (congrArg (B.P i) he.symm))

end Flag

/-- Projection coordinates are real analytic by inverting a Gram matrix. -/
lemma Horizontal.analyticAt_P {F : E → Flag M}
    (hf : Horizontal (fun z => (F z).fil) x) (i : ℤ) :
    AnalyticAt ℝ (fun z => (F z).P i) x := by
  have : CompleteSpace V := FiniteDimensional.complete ℂ _
  let p := (F x).P i
  obtain ⟨T,hx,ha,hT⟩ := hf.lift_op p ((F x).P_mem i)
  have atT : AnalyticAt ℝ T x := ha.restrictScalars
  have atS : AnalyticAt ℝ (fun z => M.adjoint (T z)) x :=
    (M.adjoint.analyticAt _).comp atT
  let R := fun z => 1 - p + M.adjoint (T z) * T z
  have rx : R x = 1 := by
    dsimp [R]; rw [hx]
    ext; simp [p,Flag.adjoint_P]
  have ar : AnalyticAt ℝ R x := analyticAt_const.add (atS.mul atT)
  have ai : AnalyticAt ℝ (fun z => Ring.inverse (R z)) x :=
    (analyticAt_inverse 1).comp_of_eq ar rx
  apply ((atT.mul ai).mul atS).congr
  have eu : ∀ᶠ z in 𝓝 x, IsUnit (R z) :=
    ar.continuousAt (Units.isOpen.mem_nhds (by simp [rx]))
  filter_upwards [hT,hf.rank i,eu] with z hz hr hu
  exact Flag.gram_formula _ _ hr _ hz hu

lemma Horizontal.continuousAt {F : E → Flag M}
    (hf : Horizontal (fun z => (F z).fil) x) : ContinuousAt F x :=
  Flag.embedding_P.isEmbedding.continuousAt_iff.mpr (continuousAt_pi.mpr fun i =>
    (hf.analyticAt_P i).continuousAt)

namespace Flag

/-- Graph chart at B: parametrize each filtration step of F over the corresponding
step of B using the fixed projection attached to B. -/
def graph (B F : Flag M) (i : ℤ) : Op V :=
  F.P i * Ring.inverse (1 - B.P i + F.P i)

/-- Finite-dimensional graph coordinates. -/
def chart (B F : Flag M) (i : M.steps) : Op V := B.graph F i

/-- A neighborhood of B over which the chart works. -/
def hood (B : Flag M) : Set (Flag M) :=
  {F | ∀ i ∈ M.steps, dist (F.P i) (B.P i) < 1}

variable {B F : Flag M} {i : ℤ}

lemma hood_close (h : F ∈ B.hood) (i : ℤ) : dist (F.P i) (B.P i) < 1 := by
  by_cases hi : i ∈ M.steps
  · exact h i hi
  · simp [P_eq_P (outside F B hi)]

lemma open_hood (B : Flag M) : IsOpen B.hood := by
  rw [isOpen_iff_mem_nhds]
  intro F h
  apply (eventually_all_finite M.steps.finite_toSet).mpr
  intro i hi
  exact ((continuous_P i).dist continuous_const).continuousAt.eventually (gt_mem_nhds (h i hi))

lemma mem_hood (B : Flag M) : B ∈ B.hood := fun i _ => by simp

lemma hood_mem_nhds (B : Flag M) : B.hood ∈ 𝓝 B := B.open_hood.mem_nhds B.mem_hood

lemma hood_unit (h : F ∈ B.hood) (i : ℤ) : IsUnit (1 - B.P i + F.P i) := by
  have : CompleteSpace V := FiniteDimensional.complete ℂ _
  have he := hood_close h i
  rw [dist_comm, dist_eq_norm] at he
  rw [show 1 - B.P i + F.P i = 1 - (B.P i - F.P i) by abel]
  exact (Units.oneSub _ he).isUnit

lemma graph_mem (B F : Flag M) (i : ℤ) (v : V) : B.graph F i v ∈ F.fil i :=
  F.P_mem _ _

lemma P_graph (h : F ∈ B.hood) (i : ℤ) (v : V) :
    B.P i (B.graph F i v) = B.P i v := inverse_test _ (hood_unit h i) v

lemma graph_eq (h : F ∈ B.hood) {v : V} (hv : v ∈ F.fil i) : B.graph F i v = v :=
  injOn_P (hood_close h i) (graph_mem ..) hv (P_graph h i v)

@[simp] lemma graph_self (B : Flag M) (i : ℤ) : B.graph B i = B.P i := by
  simp [graph]

lemma chart_injOn (B : Flag M) : Set.InjOn (chart B) B.hood := by
  intro F h G k e
  refine ext_steps fun i hi => ?_
  have hg : B.graph F i = B.graph G i := congrFun e ⟨i,hi⟩
  apply le_antisymm
  · intro v hv
    rw [← graph_eq h hv, hg]; exact graph_mem ..
  · intro v hv
    rw [← graph_eq k hv, ← hg]; exact graph_mem ..

lemma continuousAt_graph (h : F ∈ B.hood) (i : ℤ) :
    ContinuousAt (fun G => B.graph G i) F := by
  have : CompleteSpace V := FiniteDimensional.complete ℂ _
  have hc : ContinuousAt Ring.inverse (1 - B.P i + F.P i) :=
    (analyticAt_inverse (𝕜 := ℂ) (hood_unit h i).unit).continuousAt
  exact (continuous_P i).continuousAt.mul
    (hc.comp (f := fun G : Flag M => 1 - B.P i + G.P i)
      (continuousAt_const.add (continuous_P i).continuousAt))

lemma continuousOn_chart (B : Flag M) : ContinuousOn (chart B) B.hood := fun _ h =>
  (continuousAt_pi.mpr fun i : M.steps => continuousAt_graph h i).continuousWithinAt

private lemma graph_formula (h : F ∈ B.hood) (T : Op V) (ht : ∀ v, T v ∈ F.fil i)
    (hu : IsUnit (1 - B.P i + B.P i * T)) :
    T * Ring.inverse (1 - B.P i + B.P i * T) = B.graph F i := by
  ext v
  refine injOn_P (hood_close h i) (ht _) (graph_mem ..) ?_
  rw [P_graph h]
  simpa using inverse_test _ hu v

end Flag

variable {B : Flag M} {F : E → Flag M}

lemma Horizontal.analyticAt_graph (hf : Horizontal (fun z => (F z).fil) x)
    (hx : F x ∈ B.hood) (i : ℤ) :
    AnalyticAt ℂ (fun z => B.graph (F z) i) x := by
  have : CompleteSpace V := FiniteDimensional.complete ℂ _
  obtain ⟨T,ht,ha,hT⟩ := hf.lift_op _ (B.graph_mem _ i)
  let R z := 1 - B.P i + B.P i * T z
  have rx : R x = 1 := by
    dsimp [R]; rw [ht]
    ext; simp [Flag.P_graph hx]
  have ar : AnalyticAt ℂ R x := analyticAt_const.add (analyticAt_const.mul ha)
  have ai : AnalyticAt ℂ (fun z => Ring.inverse (R z)) x :=
    (analyticAt_inverse 1).comp_of_eq ar rx
  apply (ha.mul ai).congr
  have eu : ∀ᶠ z in 𝓝 x, IsUnit (R z) :=
    ar.continuousAt (Units.isOpen.mem_nhds (by simp [rx]))
  filter_upwards [eu,hT,hf.continuousAt.eventually (B.open_hood.mem_nhds hx)] with z hu hz h
  exact Flag.graph_formula h _ hz hu

lemma Horizontal.analyticAt_chart (hf : Horizontal (fun z => (F z).fil) x)
    (hx : F x ∈ B.hood) : AnalyticAt ℂ (fun z => B.chart (F z)) x :=
  analyticAt_pi_iff.mpr fun i : M.steps => hf.analyticAt_graph hx i

namespace Horizontal

variable (hf : Horizontal (fun z => (F z).fil) x)
    (hx : F x ∈ B.hood) {i : ℤ}

include hf hx

lemma section_graph (i : ℤ) (v : V) :
    IsSection (fun z => (F z).fil) x i (fun z => B.graph (F z) i v) :=
  ⟨((ContinuousLinearMap.apply ℂ V v).analyticAt _).comp (hf.analyticAt_graph hx i),
    Eventually.of_forall fun _ => Flag.graph_mem ..⟩

lemma fderiv_graph_apply (a : E) (v : V) :
    (fderiv ℂ (fun z => B.graph (F z) i) x a) v =
      fderiv ℂ (fun z => B.graph (F z) i v) x a := by
  rw [fderiv_clm_apply (hf.analyticAt_graph hx i).differentiableAt (differentiableAt_const v)]
  simp

/-- Compute the derivative of the graph from any lift with same B-coordinate. -/
lemma fderiv_graph_of_section {s : E → V} (hs : IsSection (fun z => (F z).fil) x i s)
    (a : E) (v : V) (hv : B.P i v = B.P i (s x)) :
    (fderiv ℂ (fun z => B.graph (F z) i) x a) v =
    fderiv ℂ s x a - B.graph (F x) i (fderiv ℂ s x a) := by
  have eh : ∀ᶠ z in 𝓝 x, F z ∈ B.hood :=
    hf.continuousAt.eventually (B.open_hood.mem_nhds hx)
  have he : (fun z => B.graph (F z) i v) =ᶠ[𝓝 x] fun z => B.graph (F z) i (s x) := by
    filter_upwards [eh] with z hz
    exact Flag.injOn_P (Flag.hood_close hz i) (Flag.graph_mem ..) (Flag.graph_mem ..)
      (by rw [Flag.P_graph hz, Flag.P_graph hz, hv])
  rw [hf.fderiv_graph_apply hx, he.fderiv_eq, ← hf.fderiv_graph_apply hx]
  have ht : s =ᶠ[𝓝 x] fun z => B.graph (F z) i (s z) := by
    filter_upwards [eh, hs.mem] with z hz hm
    exact (Flag.graph_eq hz hm).symm
  have hd := ht.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_clm_apply (hf.analyticAt_graph hx i).differentiableAt hs.hol.differentiableAt] at hd
  rw [eq_sub_iff_add_eq, add_comm]
  exact DFunLike.congr_fun hd.symm a

lemma fderiv_graph_mem (i : ℤ) (v : V) (a : E) :
    fderiv ℂ (fun z => B.graph (F z) i v) x a ∈ (F x).fil (i - 1) := by
  obtain ⟨s,hs,hsx,hd⟩ := hf.lift i _ (B.graph_mem (F x) i v)
  rw [← hf.fderiv_graph_apply hx, hf.fderiv_graph_of_section hx hs a v
    (by rw [hsx,Flag.P_graph hx])]
  exact sub_mem (hd _) ((F x).pos.anti (show i-1 ≤ i by omega) (B.graph_mem ..))

lemma P_fderiv_graph (i : ℤ) (v : V) (a : E) :
    B.P i (fderiv ℂ (fun z => B.graph (F z) i v) x a) = 0 := by
  have he : (fun z => B.P i (B.graph (F z) i v)) =ᶠ[𝓝 x] fun _ => B.P i v :=
    (hf.continuousAt.eventually (B.open_hood.mem_nhds hx)).mono fun _ hz => Flag.P_graph hz _ _
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_fun_comp x (B.P i).differentiableAt (hf.section_graph hx i v).hol.differentiableAt,
    (B.P i).fderiv, fderiv_fun_const] at hd
  exact DFunLike.congr_fun hd a

lemma invisible_iff_graph (a : E) :
    a ∈ invisible (fun z => (F z).fil) x ↔
    ∀ i, fderiv ℂ (fun z => B.graph (F z) i) x a = 0 := by
  constructor
  · intro h i
    ext v
    rw [hf.fderiv_graph_apply hx]
    exact Flag.injOn_P (Flag.hood_close hx i) (h _ _ (hf.section_graph hx i v))
      (zero_mem ((F x).fil i)) (by rw [hf.P_fderiv_graph hx, zero_apply, map_zero])
  · intro h i s hs
    have he := hf.fderiv_graph_of_section hx hs a _ rfl
    rw [h i, zero_apply, eq_comm, sub_eq_zero] at he
    rw [he]
    exact B.graph_mem ..

lemma invisible_iff (a : E) :
    a ∈ invisible (fun z => (F z).fil) x ↔
      fderiv ℂ (fun z => B.chart (F z)) x a = 0 := by
  rw [hf.invisible_iff_graph hx]
  unfold Flag.chart
  rw [fderiv_pi (fun (i : M.steps) => (hf.analyticAt_graph hx i).differentiableAt)]
  constructor
  · intro h; ext1 i; exact h i
  · intro h i
    by_cases hi : i ∈ M.steps
    · exact congrFun h ⟨i,hi⟩
    have : (fun z => B.graph (F z) i) = fun _ => B.graph B i := by
      ext1 z
      simp [Flag.graph, Flag.P_eq_P (Flag.outside (F z) B hi)]
    simp [this]

end Horizontal

section transport

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]

section

omit [FiniteDimensional ℂ V]

variable {f g : E → Fil V}

lemma IsSection.congr {p : ℤ} {s : E → V}
    (h : IsSection f x p s) (he : f =ᶠ[𝓝 x] g) :
    IsSection g x p s where
  hol := h.hol
  mem := by
    filter_upwards [h.mem, he] with y hy e
    rwa [← e]

lemma Horizontal.congr (h : Horizontal f x) (he : f =ᶠ[𝓝 x] g) :
    Horizontal g x where
  rank p := by
    filter_upwards [h.rank p, he] with y hy e
    rwa [← e, ← he.eq_of_nhds]
  lift p v hv := by
    rw [← he.eq_of_nhds] at hv ⊢
    obtain ⟨s,hs,hv,hd⟩ := h.lift p v hv
    exact ⟨s,hs.congr he,hv,hd⟩

lemma invisible_congr (he : f =ᶠ[𝓝 x] g) : invisible f x = invisible g x := by
  ext v
  constructor
  · intro hv p s hs
    rw [← he.eq_of_nhds]
    exact hv p s (hs.congr he.symm)
  · intro hv p s hs
    rw [he.eq_of_nhds]
    exact hv p s (hs.congr he)

lemma IsSection.comp {z : D} {φ : D → E} {p : ℤ} {s : E → V}
    (h : IsSection f (φ z) p s) (ha : AnalyticAt ℂ φ z) :
    IsSection (fun y => f (φ y)) z p (s ∘ φ) where
  hol := h.hol.comp ha
  mem := ha.continuousAt.eventually h.mem

lemma Horizontal.comp {z : D} {φ : D → E} (h : Horizontal f (φ z))
    (ha : AnalyticAt ℂ φ z) : Horizontal (fun y => f (φ y)) z where
  rank p := ha.continuousAt.eventually (h.rank p)
  lift p v hv := by
    obtain ⟨s,hs,hv,hd⟩ := h.lift p v hv
    refine ⟨s ∘ φ,hs.comp ha,hv,fun d => ?_⟩
    rw [fderiv_comp z hs.hol.differentiableAt ha.differentiableAt]
    exact hd _

lemma maps_invisible {z : D} {φ : D → E} (ha : AnalyticAt ℂ φ z)
    {v : D} (hv : v ∈ invisible (fun y => f (φ y)) z) :
    fderiv ℂ φ z v ∈ invisible f (φ z) := by
  intro p s hs
  have h := hv _ _ (hs.comp ha)
  rw [fderiv_comp z hs.hol.differentiableAt ha.differentiableAt] at h
  exact h

end

lemma Horizontal.invisible_comp {z : D} {φ : D → E}
    (hf : Horizontal (fun y => (F y).fil) (φ z))
    (ha : AnalyticAt ℂ φ z) (v : D) :
    v ∈ invisible (fun y => (F (φ y)).fil) z ↔
      fderiv ℂ φ z v ∈ invisible (fun y => (F y).fil) (φ z) := by
  have he := (F (φ z)).mem_hood
  rw [(hf.comp ha).invisible_iff he, hf.invisible_iff he,
    fderiv_fun_comp z (hf.analyticAt_chart he).differentiableAt ha.differentiableAt]
  rfl

end transport

/-- Criterion using analytic graph coordinates. -/
lemma horizontal_of_graph (hc : ContinuousAt F x)
    (ha : ∀ i, AnalyticAt ℂ (fun z => (F x).graph (F z) i) x)
    (hd : ∀ i v a,
      fderiv ℂ (fun z => (F x).graph (F z) i v) x a ∈ (F x).fil (i-1)) :
    Horizontal (fun y => (F y).fil) x where
  rank i := by
    filter_upwards [hc.eventually (F x).hood_mem_nhds] with z hz
    let L : (F z).fil i →ₗ[ℂ] (F x).fil i :=
      (((F x).P i).toLinearMap.domRestrict _).codRestrict _ fun _ => (F x).P_mem _ _
    exact L.finrank_le_finrank_of_injective (fun u v e => Subtype.ext
      (Flag.injOn_P (Flag.hood_close hz i) u.2 v.2 (congrArg Subtype.val e)))
  lift i v hv :=
    ⟨fun z => (F x).graph (F z) i v,
      ⟨((ContinuousLinearMap.apply ℂ V v).analyticAt _).comp (ha i),
        Eventually.of_forall fun _ => Flag.graph_mem ..⟩,
      Flag.graph_eq (F x).mem_hood hv,
      hd i v⟩

end OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
