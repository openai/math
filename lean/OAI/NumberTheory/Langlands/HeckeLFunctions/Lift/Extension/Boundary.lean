module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.HOne
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Loc
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Global
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension.Maps
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.HOneExact

/-!
# Connecting homomorphism of a lift extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension

open CategoryTheory FundamentalCurve.Sites

variable {k : Type} [CommRing k] {X X' : Display k} {F : DisplayMap X' X}
  {P P' : Type} [AddCommGroup P] [Module ℝ P] [AddCommGroup P'] [Module ℝ P']
  (E : Extension X P) {E' : Extension X' P'}

def seq : SES X.J E.A E.C E.B where
  i := E.i
  p := E.π
  inj := E.i_injective
  exact _ x := E.i_π_exact x
  surj x := locally_iff_loc.mp (E.π_surjective x)

def validSections : E.valid →ₗ[ℝ] Γₘ E.B where
  toFun x := .mk (fun Y => ⟨(x.val.1.app Y, x.val.2), E.mem_bsub.mpr (x.property Y)⟩)
    fun u => Subtype.ext (Prod.ext (x.val.1.natural u) rfl)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Connecting homomorphism on labels locally admitting lifts (constant profile). -/
def boundary : E.valid →ₗ[ℝ] H1 X.J E.A :=
  E.seq.boundary ∘ₗ E.validSections

lemma boundary_def (x) : E.boundary x = E.seq.boundary (E.validSections x) := rfl


/-- Coordinate morphism on lifts. -/
def liftCoord : E.C ⟶ E.D :=
  mkAppm (fun Y => LinearMap.snd .. ∘ₗ (E.csub.on Y).subtype) (fun _ _ _ _ => rfl)

/-- The exact lifting criterion. -/
lemma seq_boundary_zero_iff (hD : Presheaf.IsSheaf X.J E.D) (b : Γₘ E.B) :
    E.seq.boundary b = 0 ↔ ∃ c, Γₘ.map E.π c = b := by
  constructor
  · intro h
    obtain ⟨d,hd⟩ := E.seq.lift_coordinate hD E.liftCoord b h
    have hmem Y : ((b.app Y).val, d.app Y) ∈ E.csub.on Y := by
      apply E.mem_csub.mpr
      refine Lifted.locality ((locally_iff_loc.mpr (hd Y)).mono ?_)
      rintro Z u ⟨c, hc, e⟩
      have hv : (resm E.T u (b.app Y).val.1, (b.app Y).val.2) = (b.app Z).val :=
        congrArg Subtype.val (b.natural u)
      have hb : c.val.1 = (b.app Z).val := congrArg Subtype.val hc
      have he : c.val.2 = d.app Z := e
      have ht := E.mem_csub.mp c.property
      rw [hb, ← hv, he, ← d.natural u] at ht
      exact ht
    refine ⟨Γₘ.mk (fun Y => ⟨_, hmem Y⟩) (fun u => ?_), rfl⟩
    exact Subtype.ext (Prod.ext (congrArg Subtype.val (b.natural u)) (d.natural u))
  · rintro ⟨c,rfl⟩; exact E.seq.boundary_zero c

def Global.liftSection {E : Extension X P} {x d} (h : E.Global x d) : Γₘ E.C :=
  Γₘ.mk (fun Y => ⟨((x.1.app Y,x.2),d.app Y), E.mem_csub.mpr (h Y)⟩)
    (fun u => Subtype.ext (Prod.ext (Prod.ext (x.1.natural u) rfl) (d.natural u)))

lemma boundary_zero {x : E.valid} {d} (h : E.Global x.val d) : E.boundary x = 0 :=
  E.seq.boundary_zero h.liftSection

lemma boundary_zero_iff (hD : Presheaf.IsSheaf X.J E.D) (x : E.valid) :
    E.boundary x = 0 ↔ ∃ d, E.Global x.val d := by
  refine ⟨fun h => ?_, fun ⟨_,h⟩ => E.boundary_zero h⟩
  obtain ⟨c,hc⟩ := (E.seq_boundary_zero_iff hD (E.validSections x)).mp h
  refine ⟨Γₘ.map E.liftCoord c, fun Y => ?_⟩
  have hv : (c.app Y).val.1 = (x.val.1.app Y,x.val.2) :=
    congrArg (fun c => (c.app Y).val) hc
  have ht := E.mem_csub.mp (c.app Y).property
  rw [hv] at ht
  exact ht

namespace Comparison

variable {E} (m : Comparison E E' F)

def validMap : E.valid →ₗ[ℝ] E'.valid := m.gl.restrict fun _ => m.has

lemma validSections (x : E.valid) :
    E'.validSections (m.validMap x) = m.onB.sections (E.validSections x) := rfl

lemma onC_i (Y) (x) :
    m.onC.app Y (appm E.i _ x) = appm E'.i Y (m.onA.app Y x) :=
  Subtype.ext (Prod.ext (map_zero (m.label.app Y)) rfl)

lemma π_onC (Y) (x) :
    appm E'.π Y (m.onC.app Y x) = m.onB.app Y (appm E.π _ x) := rfl

lemma seq_boundary (h : Hyper.Lifts F.functor X'.J X.J) (x) :
    H1.map h m.onA.hom (E.seq.boundary x) = E'.seq.boundary (m.onB.sections x) :=
  E.seq.natural E'.seq h m.onA.hom m.onC.hom m.onB.hom m.onC_i m.π_onC x

lemma boundary (h : Hyper.Lifts F.functor X'.J X.J) (x) :
    H1.map h m.onA.hom (E.boundary x) = E'.boundary (m.validMap x) :=
  m.seq_boundary h (E.validSections x)

end Comparison

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension
