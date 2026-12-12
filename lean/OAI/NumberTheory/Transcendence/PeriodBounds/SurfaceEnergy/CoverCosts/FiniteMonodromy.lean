module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.CommonCover
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveTotals
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Inclusions
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MonodromyCost

/-!
# Field cost, finite monodromy

Vocab and infrastructure assembly nodes bridging:

* `Cargo` — convention defining cost of finite-monodromy fields,
* `Tablet` — primitive totals in mesh coordinates,
* `Tall` — passing to a common surface trivializing fields.

Here fields over a **connected closed** surface, and
lifted meshes over triangle surfaces, possibly with rim.
Besides smooth surface theory (SurfaceMetric), uses the regular-cover
lifting theory of MetricMesh.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

universe u

/-! ## Lifting along a trivializing cover -/

section
variable {S U ι : Type} [TopologicalSpace U] [TopologicalSpace S] {q : U → S}
  {T : Type} [TopologicalSpace T]

/-- Intermediate regular cover, with residual deck in N. -/
structure Yard (N : Subgroup (deck q)) (d : ℕ) (b : T → S) (r : U → T) : Prop where
  b_reg : Reg b
  r_reg : Reg r
  pos : 0 < d
  card : ∀ x, (b ⁻¹' {x}).ncard = d
  comm : ∀ x, b (r x) = q x
  fiber : ∀ x y, r x = r y → ∃ γ ∈ N, γ.val x = y

/-- Intermediate cover, with lifted mesh. -/
structure LocalCoverData (M : Mesh ι) (p : ι → ℂ → S) (ℓ : ι → ℂ → U) (N : Subgroup (deck q))
    (d : ℕ) (b : T → S) (r : U → T) (M' : Mesh (ι × Fin d)) (t : ι × Fin d → ℂ → T) : Prop
    extends Yard N d b r where
  sheets : Sheets p b t
  link : M'.Link M Prod.fst
  presents : M'.Presents t
  plot : ∀ a : ι × Fin d, ∃ γ : deck q, EqOn (r ∘ γ.val ∘ ℓ a.1) (t a) patch

end

/-- For meshes in general (trivializing just topologically). -/
class CoverSelection : Prop where
  choose
      {S : Type} [TopologicalSpace S] [T2Space S]
      {ι : Type} {M : Mesh ι} {p : ι → ℂ → S}
      {U : Type} [TopologicalSpace U] {q : U → S} {ℓ : ι → ℂ → U}
      (hp : M.Presents p) (hq : Reg q) (hl : Lifts p q ℓ)
      (N : Subgroup (deck q)) [N.FiniteIndex] :
    ∃ (d : ℕ) (T : Type) (_ : TopologicalSpace T) (_ : T2Space T)
      (b : T → S) (r : U → T) (M' : Mesh (ι × Fin d)) (t : ι × Fin d → ℂ → T),
        LocalCoverData M p ℓ N d b r M' t

/-- Lifting along actual finite Covers (`SurfaceMetric.Roof`); for closed mesh
surfaces (`Realizes`) the lift realizes the lifted mesh. -/
class LiftConstruction : Prop where
  compact
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {q : U → S} (r : Roof q) :
    CompactSpace r.T
  yard
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {q : U → S} (hq : Reg q)
      (r : Roof q) {N : Subgroup (deck q)} (hn : r.ψ.ker ≤ N) :
    Yard N (Nat.card (deck r.b)) r.b r.q
  piece
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {q : U → S}
      {ι : Type} [Finite ι] {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S} {ℓ : ι → ℂ → U}
      (hp : M.Realizes g p) (hq : Reg q) (hl : Lifts p q ℓ)
      (r : Roof q) {N : Subgroup (deck q)} (hn : r.ψ.ker ≤ N) :
    ∃ M' t,
      LocalCoverData M p ℓ N (Nat.card (deck r.b)) r.b r.q M' t ∧
      M'.Realizes (g ∘ Prod.fst) t

/-! The field utilities below generalize the short proofs in
`Turret` and `Crossing`, to pieces. -/

section
variable {S U : Type} [TopologicalSpace U] [TopologicalSpace S] {q : U → S}
  {N : Subgroup (deck q)} {T : Type} [TopologicalSpace T]
  {d : ℕ} {b : T → S} {r : U → T}
  {X : Type u} [MetricSpace X] {ρ : deck q →* (X ≃ᵢ X)} {f : U → X} {F : T → X}

theorem Yard.descend (h : Yard N d b r) (hn : N ≤ ρ.ker) (hf : Equivariant ρ f) :
    ∃ F : T → X, ∀ x, F (r x) = f x := by
  obtain ⟨s, hs⟩ := h.r_reg.surj.hasRightInverse
  refine ⟨f ∘ s, fun x => ?_⟩
  obtain ⟨γ, hγ, hy⟩ := h.fiber x (s (r x)) (hs _).symm
  rw [Function.comp_apply, ← hy, hf, show ρ γ = 1 from hn hγ]
  rfl

namespace LocalCoverData

variable {ι : Type} {M : Mesh ι} {p : ι → ℂ → S} {ℓ : ι → ℂ → U} {g : Cloth ι}
  {M' : Mesh (ι × Fin d)} {t : ι × Fin d → ℂ → T}
  (h : LocalCoverData M p ℓ N d b r M' t)
include h

theorem tall [ChartedSpace ℂ T] (ht : M'.Realizes (g ∘ Prod.fst) t) :
    Tall M g ℓ N d r M' t :=
  ⟨h.pos, h.r_reg.surj, h.fiber, funext fun a => (h.link.neg a).symm, ht, h.plot⟩

variable (hf : Equivariant ρ f) (hF : ∀ x, F (r x) = f x)
include hf hF

theorem branch (a : ι × Fin d) :
    ∃ γ : deck q, EqOn (F ∘ t a) (ρ γ ∘ (f ∘ ℓ a.1)) patch := by
  obtain ⟨γ, hγ⟩ := h.plot a
  exact ⟨γ, fun _ hz => (congrArg F (hγ hz)).symm.trans ((hF _).trans (hf γ _))⟩

theorem lip (L : ℝ≥0) :
    FaceLip L (fun a => F ∘ t a) ↔ FaceLip L (fun i => f ∘ ℓ i) := by
  have E (a) (z) (hz : z ∈ patch) (w) (hw : w ∈ patch) :
      edist ((F ∘ t a) z) ((F ∘ t a) w) = edist ((f ∘ ℓ a.1) z) ((f ∘ ℓ a.1) w) := by
    obtain ⟨γ, hγ⟩ := h.branch hf hF a
    rw [hγ hz, hγ hw]
    exact (ρ γ).isometry.edist_eq _ _
  exact ⟨fun k i _ hz _ hw => (E (i,⟨_, h.pos⟩) _ hz _ hw).symm.trans_le (k _ hz hw),
    fun k a _ hz _ hw => (E a _ hz _ hw).trans_le (k _ hz hw)⟩

theorem charge [Finite ι] [MeshCosts.Sealed.{u,u}]
    [Space X] [CompleteSpace X] [Nonempty X] (hg : Cloth.Smooth g)
    {L : ℝ≥0} (hl : FaceLip L (fun i => f ∘ ℓ i))
    {B : Form X} (hb : B.Local) (hi : ∀ γ, B.MapsTo B (ρ γ)) :
    B.meshJ M' (g ∘ Prod.fst) (fun a => F ∘ t a) =
      d * B.meshJ M g (fun i => f ∘ ℓ i) := by
  have hface (a) : B.faceJ (M'.neg a) ((g ∘ Prod.fst) a) (F ∘ t a) =
      B.faceJ (M.neg a.1) (g a.1) (f ∘ ℓ a.1) := by
    obtain ⟨γ, hγ⟩ := h.branch hf hF a
    rw [← h.link.neg a]
    exact (MeshCosts.Sealed.congr hb hb (ρ γ).isometry (hi γ) _
      ⟨hg.contDiff a.1, hg.pos a.1⟩ (hl a.1) hγ).2
  unfold Form.meshJ
  let := Fintype.ofFinite ι
  simp_rw [hface]
  simp [tsum_fintype, Fintype.sum_prod_type, Finset.mul_sum]

end LocalCoverData
end

/-! ## Closed fields -/

section
variable {S U : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace U] [ChartedSpace ℂ U] {q : U → S}
  {X : Type u} [MetricSpace X] [WSpace X]

/-- Wrap conditions on the monodromy representation on our regular cover. -/
structure RegularMonodromy (ρ : deck q →* (X ≃ᵢ X)) : Prop where
  reg : Reg q
  hol : Hol q
  w (γ) : WMap (ρ γ)
  fin : Finite ρ.range

theorem RegularMonodromy.index {ρ : deck q →* (X ≃ᵢ X)} (h : RegularMonodromy ρ) : ρ.ker.FiniteIndex := by
  let := h.fin
  infer_instance

variable [Space X]

/-- Cost on base via the covering convention (`SurfaceMetric.GeometricSystem`). -/
def bounty (ρ : deck q →* (X ≃ᵢ X)) (f : U → X) : ℝ≥0∞ :=
  ⨆ (v : GeometricSystem ρ) (F : v.cap.X → X) (_ : v.Carries f F), v.toll F

/-- Closing the gap between primitive and convention for `bounty`. -/
structure MonodromyEnergyLaw (ρ : deck q →* (X ≃ᵢ X)) : Prop where
  cargo : TrivializationCostLaw ρ
  small : ∃ r : Roof q, r.ψ.ker ≤ ρ.ker
  agrees {f : U → X} (hf : Equivariant ρ f)
      {v : GeometricSystem ρ} {F : v.cap.X → X} (hv : v.Carries f F) :
    bounty ρ f = v.toll F
  descend {f : U → X} (hf : Equivariant ρ f)
      (r : Roof q) (hr : r.ψ.ker ≤ ρ.ker) :
    ∃ F : r.T → X, ∀ x, F (r.q x) = f x
  roof {f : U → X} (hf : Equivariant ρ f) (hh : Hold f)
      (r : Roof q) (hr : r.ψ.ker ≤ ρ.ker)
      {F : r.T → X} (hF : ∀ x, F (r.q x) = f x) :
    Hold F ∧ bounty ρ f = cost F / Nat.card (deck r.b)
  mesh {f : U → X} (hf : Equivariant ρ f)
      {ι : Type} [Finite ι] {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S} {ℓ : ι → ℂ → U}
      (hp : M.Realizes g p) (hl : Lifts p q ℓ)
      {L : ℝ≥0} (hlip : FaceLip L (fun i => f ∘ ℓ i))
      {B : Form X} (hb : B.Valid) (hi : ∀ γ, B.MapsTo B (ρ γ)) :
    Hold f ∧ bounty ρ f ≠ ⊤ ∧ (bounty ρ f).toReal = B.meshJ M g (fun i => f ∘ ℓ i)
  smooth [MeasurableSpace S] [BorelSpace S] {f : U → X}
      (hf : Equivariant ρ f) (hl : Lip f)
      {B : Form X} (hb : B.Valid) (hi : ∀ γ, B.MapsTo B (ρ γ)) :
    bounty ρ f ≠ ⊤ ∧ bounty ρ f = B.bill q f univ

end

class Bounty : Prop where
  law
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {q : U → S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
      {ρ : deck q →* (X ≃ᵢ X)} (h : RegularMonodromy ρ) :
    MonodromyEnergyLaw ρ

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
