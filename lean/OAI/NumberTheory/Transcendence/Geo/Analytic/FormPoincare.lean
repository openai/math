module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormHomotopy
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormFun

/-! # The smooth Poincaré lemma

Both the local form and a version on smoothly contractible opens.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

variable {X : Type*} [TopologicalSpace X] [Plots X]
  {Y : Type*} [TopologicalSpace Y] [Plots Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Plots E] [IsSmoothModel E]
  {U : Opens X} {V : Opens Y} {x : X} {y : Y}

/-- The open is smoothly contractible to the point. -/
@[expose] def SmoothContractible (U : Opens X) (x : X) : Prop :=
  x ∈ U ∧ ∃ f, Cylinder U U 0 1 f ∧
    EqOn (fun z => f (0,z)) (fun _ => x) U ∧ EqOn (fun z => f (1,z)) id U

theorem SmoothContractible.retract (h : SmoothContractible V y)
    {g : X → Y} (hg : SmoothOn g U) (mg : MapsTo g U V)
    {r : Y → X} (hr : SmoothOn r V) (mr : MapsTo r V U)
    (he : LeftInvOn r g U) :
    SmoothContractible U (r y) := by
  obtain ⟨hy,f,hf,h0,h1⟩ := h
  exact ⟨mr hy, _, (hf.pre hg mg).post hr mr, fun _ hx => congrArg r (h0 (mg hx)),
    fun _ hx => (congrArg r (h1 (mg hx))).trans (he hx)⟩

theorem smoothContractible_convex {V : Opens E} (hc : Convex ℝ (V : Set E))
    {y : E} (hy : y ∈ V) : SmoothContractible V y := by
  refine ⟨hy, fun p => (1-p.1) • y + p.1 • p.2, ?_, fun _ _ => by simp, fun _ _ => by simp⟩
  intro t ht x hx
  rw [uIcc_of_le zero_le_one] at ht
  exact ⟨((regAt_const.sub regAt_fst).smul regAt_const).add (regAt_fst.smul regAt_snd),
    hc hy hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)⟩

theorem RegChart.exists_smoothContractible {k} (e : RegChart k X E)
    (he : x ∈ e.source) (hx : x ∈ U) :
    ∃ W ≤ U, SmoothContractible W x := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (show
      e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e x) from
    inter_mem (e.open_target.mem_nhds (e.map_source he))
      (e.symm.continuousAt (e.map_source he)
        (U.isOpen.mem_nhds (by rw [e.left_inv he]; exact hx))))
  let V : Opens E := ⟨_, Metric.isOpen_ball (x:=e x) (ε:=r)⟩
  let W : Opens X :=
    ⟨e.source ∩ e ⁻¹' V, e.continuousOn.isOpen_inter_preimage e.open_source V.isOpen⟩
  refine ⟨W, fun y hy => ?_, ?_⟩
  · rw [← e.left_inv hy.1]
    exact (h hy.2).2
  · have hv : SmoothContractible V (e x) :=
      smoothContractible_convex (convex_ball _ _) (Metric.mem_ball_self hr)
    rw [← e.left_inv he]
    refine hv.retract (g:=e) (r:=e.symm) (U:=W) (fun _ hy => e.smoothAt hy.1) (fun _ hy => hy.2)
      (fun _ hy => e.symm.smoothAt (h hy).1) ?_ (fun _ hy => e.left_inv hy.1)
    exact fun y hy => ⟨e.map_target (h hy).1, show e (e.symm y) ∈ V by
      rwa [e.right_inv (h hy).1]⟩

theorem exists_smoothContractible [CManifold X] (hx : x ∈ U) :
    ∃ W ≤ U, SmoothContractible W x := by
  obtain ⟨_,e,he⟩ := CManifold.exists_dim x
  exact e.exists_smoothContractible he hx

open Form

variable {α : Form X U} {i : ℤ}

theorem SmoothContractible.exists_primitive (h : SmoothContractible U x)
    (ha : α.HasDeg i) (hc : d α = 0) :
    ∃ β : Form X U, β.HasDeg (i-1) ∧ d β = α - algebraMap ℂ _ (α.value x) := by
  obtain ⟨hx,f,hf,h0,h1⟩ := h
  refine ⟨hf.K α, hf.hasDeg_K ha, ?_⟩
  have e := hf.K_d α
  rw [hc, map_zero, zero_add] at e
  rw [e, ← pull_const U α hx]
  unfold Cylinder.atTime
  exact congrArg₂ (· - ·) ((pull_congr h1 α).trans (pull_id α)) (pull_congr h0 α)

theorem SmoothContractible.poincare (h : SmoothContractible U x)
    (ha : α.HasDeg i) (hc : d α = 0) (hi : i ≠ 0) :
    ∃ β : Form X U, β.HasDeg (i-1) ∧ d β = α := by
  simpa only [ha.value_eq_zero hi, map_zero, sub_zero] using h.exists_primitive ha hc

theorem SmoothContractible.poincare_zero (h : SmoothContractible U x)
    (ha : α.HasDeg 0) (hc : d α = 0) :
    α = algebraMap ℂ _ (α.value x) := by
  obtain ⟨β,hβ,hd⟩ := h.exists_primitive ha hc
  rwa [hβ.eq_zero_of_neg (by decide), map_zero, eq_comm, sub_eq_zero] at hd

variable [CManifold X]

theorem Form.local_poincare
    (ha : α.HasDeg i) (hc : d α = 0) (hi : i ≠ 0) (hx : x ∈ U) :
    ∃ (W : Opens X) (_ : x ∈ W) (le : W ≤ U) (β : Form X W),
      β.HasDeg (i-1) ∧ d β = restr le α := by
  obtain ⟨W,le,h⟩ := exists_smoothContractible hx
  exact ⟨W,h.1,le,h.poincare (ha.restr le) (by rw [d_restr, hc, map_zero]) hi⟩

theorem Form.local_poincare_zero
    (ha : α.HasDeg 0) (hc : d α = 0) (hx : x ∈ U) :
    ∃ (W : Opens X) (_ : x ∈ W) (le : W ≤ U),
      restr le α = algebraMap ℂ _ (α.value x) := by
  obtain ⟨W,le,h⟩ := exists_smoothContractible hx
  refine ⟨W,h.1,le,?_⟩
  rw [← value_restr le α h.1]
  exact h.poincare_zero (ha.restr le) (by rw [d_restr, hc, map_zero])

end OAI.NumberTheory.Transcendence.Analytic
