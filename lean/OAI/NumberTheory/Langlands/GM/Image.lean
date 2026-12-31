module

public import OAI.NumberTheory.Langlands.Generated
public import OAI.NumberTheory.Langlands.GM.SpecialTuple
public import OAI.NumberTheory.Langlands.FRep.Continuous
public import OAI.NumberTheory.Langlands.LAG.Topology

/-!
# Algebraic monodromy of a representation
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM


open Module LAG

variable {n k Γ Δ : Type} [Field k] [Group Γ] [Group Δ]
  [Fintype n] [DecidableEq n]
  (U : FRep k Γ) (b : Basis n k U)

/-- Matrix-action in GL. -/
def action : Γ →* Gl n k := (U.toMatrix b).toHomUnits

/-- Algebraic monodromy. -/
def image : Subgroup (Gl n k) := zClosureGroup k (action U b).range

theorem closed_image : ZClosed k (image U b : Set (Gl n k)) :=
  zClosed_zClosureGroup

theorem mem_image (g : Γ) : action U b g ∈ image U b :=
  le_zClosureGroup ⟨g,rfl⟩

def gal : Γ →* image U b := zClosureRestrict k (action U b)

theorem dense_gal : ZDense k (Set.range (gal U b)) :=
  zDense_range_zClosureRestrict _

theorem iso_action {G : Subgroup (Gl n k)} {p : Γ →* G}
    (hp : ∀ g, (p g).val = action U b g) :
    U.Iso ((taut G).comp p) :=
  FRep.iso_of_toMatrix_eq b (Pi.basisFun ..) (fun g =>
    (congrArg Units.val (hp g).symm).trans (taut_toMatrix (p g)).symm)

theorem iso_gal : U.Iso ((taut (image U b)).comp (gal U b)) :=
  iso_action U b (fun _ => rfl)

theorem label_iff {Y : FRep k Γ} :
    U.TensorGenerated Y ↔
      ∃ X : FRep k (image U b), X.Algebraic ∧ Y.Iso (X.comp (gal U b)) := by
  rw [← tensorGenerated_comp_iff (dense_gal U b)]
  exact ⟨fun h => (iso_gal U b).symm.tensorGenerated.trans h,
    fun h => (iso_gal U b).tensorGenerated.trans h⟩

theorem semisimple_taut (h : U.Semisimple) :
    (taut (image U b)).Semisimple :=
  ((taut_algebraic _).semisimple_comp_iff (dense_gal U b)).mp ((iso_gal U b).semisimple.mp h)

theorem action_comp (f : Δ →* Γ) (g : Δ) :
    action (U.comp f) b g = action U b (f g) := Units.ext rfl

theorem image_comp (f : Δ →* Γ) (hi : f.range.FiniteIndex) :
    image (U.comp f) b ∈ Set.Icc (idComp k (image U b)) (image U b) := by
  have e : (action (U.comp f) b).range = f.range.map (action U b) := by
    rw [show action (U.comp f) b = _ from
      (MonoidHom.ext (g := (action U b).comp f) (action_comp U b f))]
    exact (MonoidHom.map_range (action U b) f).symm
  unfold image
  rw [e]
  exact closure_range_finiteIndex _ _ hi

section

variable [TopologicalSpace k] [IsTopologicalRing k]
    [TopologicalSpace Γ] [IsTopologicalGroup Γ]

theorem continuous_action (h : U.IsContinuous) : Continuous (action U b) := by
  refine Units.continuous_iff.mpr ⟨h.matrix b,?_⟩
  simp only [← map_inv]
  exact (h.matrix b).comp continuous_inv

variable [T1Space k]

omit [IsTopologicalGroup Γ] in
theorem open_preimage {G J : Subgroup (Gl n k)}
    (hc : ZClosed k (G : Set (Gl n k)))
    (hle : idComp k G ≤ J)
    (p : Γ →* Gl n k) (hp : Continuous p) (h : ∀ x, p x ∈ G) :
    IsOpen ((J.comap p : Subgroup Γ) : Set Γ) := by
  rw [← isClosed_compl_iff]
  have e : (J.comap p : Set Γ)ᶜ = p ⁻¹' ((G : Set (Gl n k)) \ J) :=
    Set.ext fun x => (and_iff_right (h x)).symm
  rw [e]
  exact (zClosed_sdiff hc hle).isClosed.preimage hp

end

theorem image_conj (z : Gl n k) : ∃ c, image U c = changeGrp (image U b) z := by
  let m := LinearMap.toMatrixAlgEquiv b
  let f := LinearEquiv.ofBijective (m.symm z.val)
    ((End.isUnit_iff _).mp (z.isUnit.map m.symm))
  let c := b.map f.symm
  have t : LinearMap.toMatrix b c LinearMap.id = z.val := by
    have et : LinearMap.toMatrix b b f.toLinearMap = z.val := m.apply_symm_apply _
    rw [← et]
    ext i j
    simp [LinearMap.toMatrix_apply,c]
  have eq (g : Γ) : action U c g = z * action U b g * z⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply Units.ext
    change LinearMap.toMatrix c c (U.ρ g) * z.val =
      z.val * LinearMap.toMatrix b b (U.ρ g)
    rw [← t,← LinearMap.toMatrix_comp,← LinearMap.toMatrix_comp]
    rfl
  have le (c b : Basis n k U) (z : Gl n k)
      (he : ∀ g, action U c g = z * action U b g * z⁻¹) :
      image U c ≤ changeGrp (image U b) z := by
    refine zClosure_minimal ?_ ((closed_image U b).changeGrp z)
    rintro _ ⟨g,rfl⟩
    rw [he]
    exact ⟨_,mem_image U b g,rfl⟩
  refine ⟨c,le_antisymm (le c b z eq) ?_⟩
  have inv := le b c z⁻¹ (fun g => by simp [eq,mul_assoc])
  rintro _ ⟨x,hx,rfl⟩
  exact (by simpa using mem_changeGrp.mp (inv hx) : z * x * z⁻¹ ∈ image U c)

include b in
theorem rational_basis [CharZero k] (api : RationalAPI k) (h : U.Semisimple) :
    ∃ (c : Basis n k U), ∃ B, NF B ∧ Rational B (image U c) := by
  obtain ⟨z,B,hb,r⟩ := api (closed_image U b) (semisimple_taut U b h)
  obtain ⟨c,e⟩ := image_conj U b z
  exact ⟨c,B,hb,e.symm ▸ r⟩

end OAI.NumberTheory.Langlands.GM
