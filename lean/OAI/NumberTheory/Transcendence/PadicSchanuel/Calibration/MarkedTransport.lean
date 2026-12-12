module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Encoding.PolylogShape
public import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.RadicalBranches
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TorusMarking

/-!
# Transport at a marked torus point

These operators specialize the finite Fourier representation along a marked
torus leg. The admissibility condition bounds each exponent and requires the
distinguished scale coordinate at both endpoints.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open TorusPaths FourierFrames Matrix

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}
variable {A : Preset B} {i : I} {N h : ℕ} {sel : Fin h → Fin n}

def Fueled (r : PolylogEncodingShape h sel) (c : r.shape.Code) (e : PathStep (ThetaLimit n))
    (arc : Bool) (k a : ℝ) : Prop :=
  ∀ m ∈ r.shape.active c (e.dir .v .w),
    Fits arc k a m ∧ 0 < m ThetaLimit.u ∧ ThetaLimit.u ∈ e.src .v ∧ ThetaLimit.u ∈ e.dst .v .w

namespace Marks

variable (M : Marks A i N) (arc : Bool) (S : Shot)
variable (r : PolylogEncodingShape h sel) (c : r.shape.Code) (e : PathStep (ThetaLimit n))

lemma prim : IsPrimitiveRoot (S.σ M.ζ) N := M.ζ_prim.map_of_injective S.σ.injective

def stay (U : Finset (ThetaLimit n)) : EndpointRoots r.shape c (e.dir .v .w) N :=
  endpointFamily c _ N S.v.abv (S.σ M.ζ) (maskOne U (M.root arc S))

variable [NeZero N]
variable {m : Type} [Fintype m] [DecidableEq m]

def port (D : ℕ) (play : GL r.shape.Wire (ZMod N) →* Equiv.Perm m) :
    GL (Fin D × m) ℂ :=
  FourierFrames.rootTransport D play (S.σ M.ζ)
    (M.stay arc S r c e (e.src .v)) (M.stay arc S r c e (e.dst .v .w))

variable {M arc S r c e} {s : ℝ}

lemma Good.settled (h : M.Good arc S s)
    (fuel : Fueled r c e arc (C.k i) C.a)
    {U} (hU : U = e.src .v ∨ U = e.dst .v .w) :
    (M.stay arc S r c e U).Settled S.v.abv (S.σ M.ζ) := by
  refine endpointRoots_compatible (M.prim S) h.tame ?_ (fun a ha => ?_)
  · intro q
    unfold maskOne
    split
    · exact h.ne q
    · exact one_ne_zero
  obtain ⟨fits,pos,src,dst⟩ := fuel a ha
  exact h.small _ (hU.elim (· ▸ src) (· ▸ dst)) a fits pos

end Marks

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
