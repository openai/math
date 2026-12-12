module

public import OAI.Analysis.AnalyticPlots
public import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Analytic continuation covers and monodromy

A covering of a complex parameter space carries the analytic continuation
of an invertible matrix germ. The matrix comparing the initial and final
values along a lifted loop is independent of the choice of covering.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Set Filter Matrix MatrixAnalytic OAI.Analysis
open scoped _root_.Topology Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X]
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {n : Type} [Fintype n] [DecidableEq n]
variable {U : Set (ι → ℂ)} {x : U} {c : (ι → ℂ) → Matrix n n ℂ}

/-- A covering space carrying analytic continuations of an invertible matrix germ. -/
structure AnalyticCover {U : Set (ι → ℂ)} (x : U) (c : (ι → ℂ) → Matrix n n ℂ) where
  Sheet : Type
  [topology : TopologicalSpace Sheet]
  projection : Sheet → U
  isCoveringMap : IsCoveringMap projection
  basepoint : Sheet
  projection_basepoint : projection basepoint = x
  matrix : Sheet → GL n ℂ
  analytic : AnalyticAlongPlots (fun t => (projection t).val) (fun t => (matrix t).val)
  eventually_matrix_eq : ∀ᶠ t in 𝓝 basepoint, (matrix t).val = c (projection t).val

attribute [instance] AnalyticCover.topology

namespace AnalyticCover

variable (M : AnalyticCover x c)

def coordinates (t : M.Sheet) : ι → ℂ := (M.projection t).val

theorem hasAnalyticParametrizations (hu : HasAnalyticParametrizations (Subtype.val (p := (· ∈ U)))) :
    HasAnalyticParametrizations M.coordinates :=
  hu.comp_isLocalHomeomorph M.isCoveringMap.isLocalHomeomorph

theorem matrix_basepoint : (M.matrix M.basepoint).val = c x.val := by
  rw [M.eventually_matrix_eq.self_of_nhds, M.projection_basepoint]

theorem analytic_inv : AnalyticAlongPlots M.coordinates (fun t => (M.matrix t)⁻¹.val) := by
  intro m _ v φ h
  have hm := (M.analytic h).matrix_inv (M.matrix _).isUnit
  exact hm.congr (Eventually.of_forall fun t =>
    Matrix.inv_eq_right_inv (M.matrix _).val_inv)

/-- Endpoint of the lifted loop. -/
def loopEndpoint (g : FundamentalGroup U x) : M.Sheet :=
  (M.isCoveringMap.monodromy g ⟨M.basepoint, M.projection_basepoint⟩).val

theorem projection_loopEndpoint (g : FundamentalGroup U x) : M.projection (M.loopEndpoint g) = x :=
  (M.isCoveringMap.monodromy g ⟨M.basepoint, M.projection_basepoint⟩).property

theorem exists_pathLift (γ : Path x x) (t : M.projection ⁻¹' {x}) :
    ∃ δ : Path t.val (M.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) t).val,
      ∀ s, M.projection (δ s) = γ s := by
  have h : γ 0 = M.projection t.val := γ.source.trans (Eq.symm t.property)
  exact ⟨⟨M.isCoveringMap.liftPath γ _ h, M.isCoveringMap.liftPath_zero .., rfl⟩,
    congr_fun (M.isCoveringMap.liftPath_lifts γ _ h)⟩

theorem exists_pathLift_basepoint (γ : Path x x) :
    ∃ δ : Path M.basepoint (M.loopEndpoint (Path.Homotopic.Quotient.mk γ)),
      ∀ s, M.projection (δ s) = γ s :=
  M.exists_pathLift γ ⟨M.basepoint, M.projection_basepoint⟩

theorem joined_loopEndpoint (g : FundamentalGroup U x) : Joined M.basepoint (M.loopEndpoint g) := by
  induction g using Path.Homotopic.Quotient.ind with
  | mk γ => exact ⟨(M.exists_pathLift_basepoint γ).choose⟩

theorem loopEndpoint_eq_of_pathLift (γ : Path x x) {t : M.Sheet} (δ : Path M.basepoint t)
    (h : ∀ s, M.projection (δ s) = γ s) :
    M.loopEndpoint (Path.Homotopic.Quotient.mk γ) = t := by
  obtain ⟨δ', h'⟩ := M.exists_pathLift_basepoint γ
  have e := M.isCoveringMap.eq_of_comp_eq δ'.continuous δ.continuous
    (funext fun s => (h' s).trans (h s).symm) 0 (δ'.source.trans δ.source.symm)
  exact δ'.target.symm.trans ((congr_fun e 1).trans δ.target)

/-- The monodromy matrix compares the initial and final matrices along a lifted loop. -/
def loopMatrix (g : FundamentalGroup U x) : GL n ℂ :=
  (M.matrix M.basepoint)⁻¹ * M.matrix (M.loopEndpoint g)

theorem matrix_basepoint_mul_loopMatrix (g : FundamentalGroup U x) :
    M.matrix M.basepoint * M.loopMatrix g = M.matrix (M.loopEndpoint g) :=
  mul_inv_cancel_left ..

theorem germ_mul_loopMatrix (g : FundamentalGroup U x) :
    c x.val * (M.loopMatrix g).val = (M.matrix (M.loopEndpoint g)).val := by
  rw [← M.matrix_basepoint]
  exact congrArg Units.val (M.matrix_basepoint_mul_loopMatrix g)

theorem range_loopMatrix :
    Set.range M.loopMatrix =
      {a | ∃ t : M.Sheet, M.projection t = x ∧ Joined M.basepoint t ∧
        a = (M.matrix M.basepoint)⁻¹ * M.matrix t} := by
  ext a
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, M.projection_loopEndpoint g, M.joined_loopEndpoint g, rfl⟩
  · rintro ⟨t, ht, ⟨δ⟩, rfl⟩
    let γ := (δ.map M.isCoveringMap.continuous).cast M.projection_basepoint.symm ht.symm
    exact ⟨Path.Homotopic.Quotient.mk γ, by rw [loopMatrix, M.loopEndpoint_eq_of_pathLift γ δ (fun _ => rfl)]⟩

/-- Transition matrices are constant along paths. -/
def HasConstantTransitions : Prop :=
  ∀ {s t s' t' : M.Sheet} (γ : Path s s') (δ : Path t t'),
    (∀ v, M.projection (γ v) = M.projection (δ v)) →
    (M.matrix s')⁻¹ * M.matrix t' = (M.matrix s)⁻¹ * M.matrix t

theorem loopMatrix_mul (h : M.HasConstantTransitions) (g k : FundamentalGroup U x) :
    M.loopMatrix (g * k) = M.loopMatrix g * M.loopMatrix k := by
  have t : M.loopEndpoint (g * k) =
      (M.isCoveringMap.monodromy g ⟨M.loopEndpoint k, M.projection_loopEndpoint k⟩).val :=
    congrArg Subtype.val (M.isCoveringMap.monodromy_trans_apply k g ⟨_, M.projection_basepoint⟩)
  rw [loopMatrix, loopMatrix, loopMatrix, t, mul_assoc]
  apply congrArg
  rw [← inv_mul_eq_iff_eq_mul]
  clear t
  induction g using Path.Homotopic.Quotient.ind with
  | mk γ =>
    obtain ⟨δ, hd⟩ := M.exists_pathLift_basepoint γ
    obtain ⟨δ', hd'⟩ := M.exists_pathLift γ ⟨_, M.projection_loopEndpoint k⟩
    exact h δ δ' (fun v => (hd v).trans (hd' v).symm)

theorem loopMatrix_eq (N : AnalyticCover x c) (hu : HasAnalyticParametrizations ((↑) : U → (ι → ℂ))) :
    M.loopMatrix = N.loopMatrix := by
  funext g
  rw [loopMatrix, loopMatrix, show M.matrix M.basepoint = N.matrix N.basepoint from
    Units.ext (M.matrix_basepoint.trans N.matrix_basepoint.symm)]
  apply congrArg
  apply Units.ext
  induction g using Path.Homotopic.Quotient.ind with
  | mk γ =>
    obtain ⟨δ, hd⟩ := M.exists_pathLift_basepoint γ
    obtain ⟨δ', hd'⟩ := N.exists_pathLift_basepoint γ
    exact AnalyticAlongPlots.eq_of_aligned_paths (f := fun t => (M.matrix t).val) (g := fun t => (N.matrix t).val)
      (a := M.projection) (M.hasAnalyticParametrizations hu) (fun h => h.analyticAt)
      N.isCoveringMap.isLocalHomeomorph M.analytic N.analytic δ δ'
      (fun v => (hd v).trans (hd' v).symm) (c ∘ Subtype.val) M.eventually_matrix_eq N.eventually_matrix_eq

/-- Analytic continuation along any pullback of a loop gives a monodromy matrix. -/
theorem exists_loopMatrix_eq_of_joined {q : X → (κ → ℂ)} (hp : HasAnalyticParametrizations q)
    (a : X → U) (ha : AnalyticAlongPlots q (fun t => (a t).val))
    {u v : X} (hu : a u = x) (hv : a v = x) (j : Joined u v)
    (d : X → Matrix n n ℂ) (hd : AnalyticAlongPlots q d)
    (e : ∀ᶠ t in 𝓝 u, d t = c (a t).val) :
    ∃ h ∈ Set.range M.loopMatrix, d v = c x.val * h.val := by
  have ca : Continuous a := continuous_induced_rng.mpr (hp.continuous ha)
  obtain ⟨δ⟩ := j
  let γ := (δ.map ca).cast hu.symm hv.symm
  let g : FundamentalGroup U x := Path.Homotopic.Quotient.mk γ
  refine ⟨M.loopMatrix g, mem_range_self _, ?_⟩
  rw [M.germ_mul_loopMatrix]
  obtain ⟨δ', h⟩ := M.exists_pathLift_basepoint γ
  exact AnalyticAlongPlots.eq_of_aligned_paths (f := d) (g := fun t => (M.matrix t).val)
    hp ha M.isCoveringMap.isLocalHomeomorph hd M.analytic δ δ'
    (fun t => (h t).symm) (c ∘ Subtype.val) e M.eventually_matrix_eq

theorem range_loopMatrix_subset_of_ne_zero {U' : Set (ι → ℂ)} {x' : U'} (N : AnalyticCover x' c)
    (h : HasAnalyticParametrizations ((↑) : U → (ι → ℂ))) (he : x.val = x'.val)
    {f : U → ℂ} (hf : AnalyticAlongPlots Subtype.val f) (hx : f x ≠ 0)
    (hs : ∀ z : U, f z ≠ 0 → z.val ∈ U') :
    Set.range M.loopMatrix ⊆ Set.range N.loopMatrix := by
  rintro _ ⟨g, rfl⟩
  have pM := M.hasAnalyticParametrizations h
  have hff : AnalyticAlongPlots M.coordinates (f ∘ M.projection) := by
    intro k _ v φ hφ
    exact hf (φ := M.projection ∘ φ) ⟨hφ.eventually_continuousAt.mono
      (fun _ hc => M.isCoveringMap.continuous.continuousAt.comp hc), hφ.analyticAt⟩
  let V := {t | f (M.projection t) ≠ 0}
  have ho : IsOpen V := isOpen_ne_fun (pM.continuous hff) continuous_const
  have pj : JoinedIn V M.basepoint (M.loopEndpoint g) :=
    pM.joinedIn_ne_zero (M.joined_loopEndpoint g) hff
      (by simpa [M.projection_basepoint]) (by simpa [M.projection_loopEndpoint])
  have pV := pM.comp_isLocalHomeomorph ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  let d (t : V) := (M.matrix t.val).val
  have hd : AnalyticAlongPlots (M.coordinates ∘ Subtype.val) d := by
    intro k _ v φ hφ
    exact M.analytic (φ := Subtype.val ∘ φ) ⟨hφ.eventually_continuousAt.mono
      (fun _ hc => continuous_subtype_val.continuousAt.comp hc), hφ.analyticAt⟩
  obtain ⟨a, ha, e⟩ := N.exists_loopMatrix_eq_of_joined pV
    (fun t => ⟨_, hs _ t.property⟩) (fun hφ => hφ.analyticAt)
    (Subtype.ext ((congrArg Subtype.val M.projection_basepoint).trans he))
    (Subtype.ext ((congrArg Subtype.val (M.projection_loopEndpoint g)).trans he))
    pj.joined_subtype d hd
    ((continuous_subtype_val.tendsto (⟨_, pj.source_mem⟩ : V)).eventually M.eventually_matrix_eq)
  change (M.matrix (M.loopEndpoint g)).val = _ at e
  rw [← he, ← M.matrix_basepoint] at e
  have eq : M.loopMatrix g = a :=
    mul_left_cancel ((M.matrix_basepoint_mul_loopMatrix g).trans (Units.ext e))
  rwa [eq]

end AnalyticCover

end OAI.NumberTheory.Transcendence.IteratedPeriods
