module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Frame
public import OAI.NumberTheory.Transcendence.Arc.RouteAvailable
public import OAI.NumberTheory.Transcendence.Drive.Primitive
public import OAI.NumberTheory.Transcendence.Arc.Cyclic

/-!
# The drive on path frames

We show that on covers, the concrete path vertices are ready. The
weak approximation needed to plan the chains uses only one place here,
so density of the number field suffices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Drive.Path

open Curves Arc Matrix

variable {K : IntermediateField ℚ ℂ} {L : Line K} {A : Cover L}
variable {α : Type} (F : PathFrame K A α)
variable (h : Dense (K : Set ℂ))

def family (h : Dense (K : Set ℂ)) : Family A α Unit where
  H := K
  f := RingHom.id _
  σ _ := algebraMap K ℂ
  ι _ := algebraMap K ℂ
  restrict _ _ := rfl
  dense :=
    (Homeomorph.funUnique Unit ℂ).symm.surjective.denseRange.comp
      h.denseRange_val (Homeomorph.funUnique Unit ℂ).symm.continuous
  ω := F.ω
  basis := F.basis
  b _ := F.b
  a := F.x

variable [Finite α] [DecidableEq α] (n : ℕ)

def vertex (z : Sol (RingHom.id K) A) := ({ F with y := z }).vertex n

def endpoint (z : Sol (RingHom.id K) A) : Endpoint (Word α n) where
  period _ := (family F h).p n () z
  orient τ := (family F h).o n () () τ z

variable [NumberField K]

lemma endpointMatch [ProGalois] (z) :
    Affine.EndpointMatch (vertex F n z) (endpoint F h n z) where
  period := rfl
  orient τ m _ :=
    congrArg (GeneralLinearGroup.map (ZHat.mod m)) (F.b.gal_apply n F.x z τ (galRes_liftGQ _)).symm

variable (x y : Sol (RingHom.id K) A)
variable (p : πpath (x.extend (algebraMap K ℂ)) (y.extend _))

def transition : Transition (Word α n) where
  K := K
  valid τ := τ ∈ GK K
  grade := revLen
  src := endpoint F h n x
  dst := endpoint F h n y
  delta := inclQbar K (A.z x) - inclQbar K (A.z y)
  target := (family F h).transport n () p
  moves _ := {g | g.val.BlockUnitriangular revLen}

lemma fits [ProGalois] :
    Affine.Fits revLen (vertex F n y) (vertex F n x) (transition F h n x y p) where
  field := le_rfl
  valid := (GK K).one_mem
  src := endpointMatch F h n x
  dst := endpointMatch F h n y
  delta := K.sub_mem (A.z x).property (A.z y).property
  upper _ := id

def route : (family F h).Route (transition F h n x y p) where
  x := x
  y := y
  γ _ := p
  r := (inclQbar K).toRingHom
  mem e := (e : K).property
  delta := rfl
  grade := rfl
  low _ := ()
  commute hv e := congrArg Subtype.val ((mem_GK_iff_incl K).mp hv e)
  high := ()
  valid g := g.property
  low_gk _ := rfl
  src _ := ⟨rfl, fun _ _ => rfl⟩
  dst _ := ⟨rfl, fun _ _ => rfl⟩
  target := rfl
  moves _ q := (family F h).transport_tri q n

open Cover Continuation

variable [ProGalois] [Curves.Perfect] [CurveTopo]
include h

lemma fixed : Affine.Fixed (vertex F n F.x) (nilVec α n) where
  dR := (family F h).p_fixed n ()
  gal m _ τ := by
    rw [← (endpointMatch F h n F.x).orient τ m]
    have hg : galRes (liftGQ τ) ∈ GK K := by rw [galRes_liftGQ]; exact τ.property
    exact (family F h).o_fixed n () () τ
      (fun e => (galRes_mem_GK K).mp hg _ e.property) m

variable [FrameSheets] [WindowKit]

theorem ready {Q : Prop} (hT : HasTransfer Q) (hc : ContinuationClaim) :
    (F.vertex n).Ready Q :=
  Affine.ready_of_arcs (b := revLen)
    (transition F h n F.x F.y)
    (fun q => transition F h n F.y F.x q.symm)
    (fun q => ⟨fits .., (route F h n F.x F.y q).available hT hc⟩)
    (fun q => ⟨fits .., (route F h n F.y F.x q.symm).available hT hc⟩)
    (fun q => (family F h).transport_symm q n)
    (fixed F h n)
    ((family F h).span n () F.xc F.yc)

omit h

theorem assemblyStepReadyQual (hT : HasTransferQual) (hc : ContinuationClaim) :
    CoverReadyQual where
  ready := by intro _ _ hK _ _ _ _ _ F n; exact ready F hK n hT hc

theorem assemblyStepReadyQuant (hT : HasTransferQuant) (hc : ContinuationClaim) :
    CoverReadyQuant where
  ready := by intro _ _ hK _ _ _ _ _ F n; exact ready F hK n hT hc

end OAI.NumberTheory.Transcendence.Drive.Path
