module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Component
public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Model
import OAI.NumberTheory.Langlands.ClosureHom.OpenEmbedding
import OAI.NumberTheory.Langlands.OpenNumberField

/-!
# Fibers for components of matrix monodromy
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open Module LAG GM

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ (AlgClosure ℚ)}
  {X V W : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {σ τ : Gal(AlgClosure ℚ/E)}
variable {n : Type} [Fintype n] [DecidableEq n]

section

variable (X) (b : Basis n (QpBar p) X)

def mat : AbsGal F →* Gl n (QpBar p) := (X.toMatrix b).toHomUnits

abbrev hull := envelope (QpBar p) (mat X b)
abbrev comps := components (QpBar p) (hull X b)
abbrev connected := idComp (QpBar p) (hull X b)
abbrev quotient : AbsGal F →* comps X b := pi (QpBar p) (mat X b)

omit [NumberField F] in
theorem continuous_mat (h : X.IsContinuous) : Continuous (mat X b) := by
  have c : Continuous (X.toMatrix b) := by
    apply continuous_matrix
    intro i j
    simp only [FRep.toMatrix_apply, LinearMap.toMatrix_apply]
    exact h (b j) (b.coord i)
  exact Units.continuous_iff.mpr ⟨c,c.comp continuous_inv⟩

end

variable {b : Basis n (QpBar p) X} {δ : comps X b}

def map (y : Fiber (quotient X b) δ) : AbsGal y.K →* cut δ :=
  ((mat X b).comp y.f.galMap.toMonoidHom).codRestrict _ fun g =>
    ⟨lift _ (mat X b) (y.f.galMap g), y.mem g,rfl⟩

omit [NumberField F] in
theorem continuous_map (y : Fiber (quotient X b) δ) (h : X.IsContinuous) :
    Continuous (map y) :=
  ((continuous_mat X b h).comp y.f.galMap.continuous).subtype_mk _

omit [NumberField F] in
theorem iso_map (y : Fiber (quotient X b) δ) :
    (X.galRes y.f).Iso ((taut (cut δ)).comp (map y)) :=
  (X.iso_ofMatrix b).comp y.f.galMap.toMonoidHom

private theorem openMap {K : Type} [Field K] [NumberField K] (f : ClosureHom F K) :
    IsOpenMap f.galMap.toMonoidHom := (f.isOpenEmbedding_galMap f.finite).isOpenMap

theorem quotient_ok (b : Basis n (QpBar p) X) (h : X.IsContinuous) :
    QuotOK X (quotient X b) where
  surj := pi_surj _
  fibers := fibers_open _ (continuous_mat X b h)
  desc := by
    intro δ y K _ _ f g hg
    apply model_descend (iso_map y) f
    apply cut_dense (openMap (f.comp y.f)) _ hg
    intro a
    change _ = mat X b ((f.comp y.f).galMap a)
    rw [ClosureHom.comp_galMap_apply]
    rfl

theorem model (y : Fiber (quotient X b) δ) (h : X.IsContinuous) :
    Model (X.galRes y.f) (map y) := by
  obtain ⟨g,hg⟩ := (quotient_ok b h).slice_nonempty y
  exact ⟨iso_map y, cut_dense (openMap y.f) (fun _ => rfl)
    (g := g) (congrArg Subgroup.zpowers hg)⟩

theorem rigid (y : Fiber (quotient X b) δ) (h : X.IsContinuous) :
    Rigid (X.galRes y.f) (slice y) := by
  apply (model y h).rigid
  rintro U sub o ⟨a,ha⟩ g hg
  exact cut_cover (openMap y.f) (fun _ => rfl) o ha (map y g)
    (Eq.trans hg (Eq.symm (sub ha)))

omit [NumberField F] in
theorem slice_one (y : Fiber (quotient X b) 1) : slice y = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun g =>
    show quotient X b (y.f.galMap g) = 1 by simpa using y.mem g

theorem dense_one (y : Fiber (quotient X b) 1) {U} (o : IsOpen U) (one : 1 ∈ U) :
    ZDense (QpBar p) (map y '' U) := by
  rw [ZDense, Set.eq_univ_iff_forall]
  intro x
  apply cut_cover (openMap y.f) (fun _ => rfl) o one x
  rw [map_one, map_one, proj_one]
  exact le_of_eq cut_one x.property
