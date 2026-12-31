module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Components
public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Sample
import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Regular
import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.WholeVivid

/-!
# Applying the translation criterion on a monodromy component
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open Langlands

open Langlands.LAG
open _root_.Filter

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {p : ℕ} [Fact p.Prime]
variable {σ : E →+* QpBar p} {t : FinPlace F → E}

/-- For a dense homomorphism to an algebraic group. -/
theorem depth_regular [Inputs] {G : Type} [Group G] [Coord (QpBar p) G]
    [RegularGroup (QpBar p) G] [Affine (QpBar p) G]
    [TopologicalSpace G] [CompatibleTopology (QpBar p) G]
    {S : Set G} {c : G → Cp p} {f : AbsGal F →* G}
    (cont : Continuous f)
    (fin : ∀ᶠ v : FinPlace F in cofinite, ∀ z ∈ AbsGal.inertia v.Comp,
      f (v.loc.galMap z) = 1)
    (dense : ZDense (QpBar p) (Set.range f))
    (reg : c ∈ regularSpace (QpBar p) (Cp p) G)
    (central : ∀ x g, c (x*g*x⁻¹) = c g)
    (comp : Component (QpBar p) S)
    (seen : Seen σ (c ∘ f) {v | ∃ g, Lift v g ∧ f g ∈ S} t) :
    DepthResult {v | ∃ g, Lift v g ∧ f g ∈ S} t (∀ g ∈ S, c g = 0) := by
  let H : OpenSubgroup (AbsGal F) :=
    ⟨(body (QpBar p) G).comap f,
      (isClosed_compl_iff.mp part_compl_closed.isClosed).preimage cont⟩
  have hn : H.toSubgroup.Normal :=
    Subgroup.Normal.comap (by infer_instance) _
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := comp.hit dense
  have link (g) : f g ∈ S ↔ g*a⁻¹ ∈ H := by
    change _ ↔ f _ ∈ part (QpBar p) 1
    rw [comp.eq_part ha,mem_part_iff,map_mul,map_inv]
  have eq : (∀ g ∈ S, c g = 0) ↔ ∀ g, g*a⁻¹ ∈ H → (c ∘ f) g = 0 := by
    refine ⟨fun e g hg => e _ ((link g).mpr hg),fun e g hg =>
      regular_zClosure reg ?_ (comp.dense dense hg)⟩
    rintro _ ⟨⟨g,rfl⟩,h⟩
    exact e _ ((link _).mp h)
  rw [eq]
  refine depth_auto hn a ?_ ?_ (fun _ => by simp only [Set.mem_ofPred,link]) seen
  · filter_upwards [fin] with v hv z hz
    change f _ ∈ body (QpBar p) G
    rw [hv z hz]
    exact one_mem _
  refine ⟨(continuous_regular reg (isometry_algebraMap _ _).continuous).comp cont,
    finite_regular reg _, ?_, ?_, ?_⟩
  · simp [central]
  · filter_upwards [fin] with v hv z hz
    simp [hv z hz]
  · intro J _ r hr
    obtain ⟨d,hd,rfl⟩ := span_regular reg hr
    intro e g hg
    refine regular_zClosure hd ?_ (body_dense J.toSubgroup dense hg)
    rintro _ ⟨x,hx,rfl⟩
    exact e _ hx

theorem depth_component [Inputs] {X : FRep (QpBar p) (AbsGal F)}
    {S : Set (monodromy X)} {c : monodromy X → Cp p}
    (cont : X.IsContinuous) (fin : X.FinitelyRamified)
    (reg : c ∈ regularSpace (QpBar p) (Cp p) (monodromy X))
    (central : ∀ x g, c (x*g*x⁻¹) = c g)
    (comp : Component (QpBar p) S)
    (seen : Seen σ (c ∘ mon X) (visits X S) t) :
    DepthResult (visits X S) t (∀ g ∈ S, c g = 0) := by
  let : TopologicalSpace (Module.End (QpBar p) X) := coordTopology (QpBar p) _
  have hc : Continuous X.ρ := continuous_linearMap cont
  refine depth_regular (f:=mon X) ?_ ?_ (zDense_range_zClosureRestrict _) reg central comp seen
  · refine continuous_induced_rng.mpr (Units.continuous_iff.mpr ⟨hc,?_⟩)
    exact hc.comp continuous_inv
  · filter_upwards [fin] with v hv z hz
    exact Subtype.ext (Units.ext (hv z hz))

/-! ### Independence of lift choices -/

/-- Sample values t seen from every lift (with finitely many omissions). -/
def Agrees (σ : E →+* QpBar p) (f : AbsGal F → Cp p)
    (S : Set (FinPlace F)) (t : FinPlace F → E) : Prop :=
  ∀ᶠ v in degreeOne F, v ∈ S →
    ∀ g, Lift v g → algebraMap (QpBar p) (Cp p) (σ (t v)) = f g

variable {f : AbsGal F → Cp p} {U : Set (FinPlace F)}

theorem Seen.agrees (h : Seen σ f U t)
    (central : ∀ x g, f (x*g*x⁻¹) = f g)
    (unram : ∀ᶠ v : FinPlace F in cofinite, ∀ g ∈ AbsGal.inertia v.Comp,
      ∀ y, f (v.loc.galMap g * y) = f y) :
    Agrees σ f U t := by
  obtain ⟨_,hs⟩ := h
  filter_upwards [hs,unram.degreeOne] with v hv hu mem g hg
  obtain ⟨a,ha,w⟩ := (hv mem).1
  rw [w]
  obtain ⟨z,hz,x,rfl⟩ := ha.form
  obtain ⟨z',hz',x',rfl⟩ := hg.form
  rw [central,central,hu z hz,hu z' hz']

theorem Whole.agrees {ι : Type} [Fintype ι]
    {X : ι → FRep (QpBar p) (AbsGal F)} {w : ι → Cp p}
    (h : Whole X w) (seen : Seen σ (mix X w) U t) :
    Agrees σ (mix X w) U t :=
  seen.agrees h.vivid.central h.vivid.unram

theorem Seen.component_agrees {X : FRep (QpBar p) (AbsGal F)}
    {c : monodromy X → Cp p}
    (h : Seen σ (c ∘ mon X) U t) (fin : X.FinitelyRamified)
    (central : ∀ x g, c (x*g*x⁻¹) = c g) :
    Agrees σ (c ∘ mon X) U t := by
  refine h.agrees (by simp [central]) ?_
  filter_upwards [fin] with v hv z hz
  have e : mon X (v.loc.galMap z) = 1 := Subtype.ext (Units.ext (hv z hz))
  simp [e]

theorem Agrees.depth_congr (h : Agrees σ f U t) {u} (s : Seen σ f U u)
    (j : WithTop ℤ) : CommonDepth U t j ↔ CommonDepth U u j := by
  obtain ⟨_,hs⟩ := s
  refine eventually_congr (powerSavingPlaces_le_degreeOne ?_)
  filter_upwards [hs,h] with v hv hu
  by_cases m : v ∈ U
  · obtain ⟨a,ha,w⟩ := (hv m).1
    have e := σ.injective ((algebraMap _ _).injective ((hu m a ha).trans w.symm))
    rw [e]
  · simp [m]

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
