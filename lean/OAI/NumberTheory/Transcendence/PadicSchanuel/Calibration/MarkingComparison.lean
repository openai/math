module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.MarkedTransport
public import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.TorusFrames
import OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.BranchCovariance

/-!
# Change of marking for transport operators

At an archimedean specialization the transport operator has an exact
description by the marked roots. At a finite place the local description is
compatible with the packet marking difference.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.Marks.Good

open OAI.LinearAlgebra.Matrix (permuteJets)
open TorusPaths FourierFrames Matrix Polylogarithm

variable {I : Type} {p n L : ℕ} [Fact p.Prime]
variable {C : GrowthScale I} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet C z t tc L} {B : Base P}
variable {A : Preset B} {i : I} {N h : ℕ} {sel : Fin h → Fin n}

variable [NeZero N] {m : Type} [Fintype m] [DecidableEq m]
variable {M : Marks A i N} {arc : Bool} {S : Shot}
variable {r : PolylogEncodingShape h sel} {c : r.shape.Code} {e : PathStep (ThetaLimit n)} {s : ℝ}
variable (D : ℕ) (pact : GL r.shape.Wire (ZMod N) →* Equiv.Perm m)

lemma arch (h : M.Good arc S s)
    (fuel : Fueled r c e arc (C.k i) C.a)
    (hv : ∀ x, S.v.abv x = ‖x‖)
    (ℓ : ThetaLimit n → ℂ) (χ : (ZMod N)ˣ) (d : ThetaLimit n → ZMod N)
    (hζ : S.σ M.ζ = spin (1 / N) ^ (χ : ZMod N).val)
    (hr : ∀ q, M.root arc S q = spin (1 / N) ^ (d q).val * spin (ℓ q / N)) :
    M.port arc S r c e D pact =
      permuteJets D (pact (r.shape.twist χ (mask (e.dst .v .w) d))) *
      torusTransport c (e.dir .v .w) D pact (mask (e.src .v) ℓ) (mask (e.dst .v .w) ℓ) *
      (permuteJets D (pact (r.shape.twist χ (mask (e.src .v) d))))⁻¹ := by
  have marked (U) (q) :
      (M.stay arc S r c e U).r q =
        spin (1 / N) ^ (mask U d q).val * (analyticRoots c (e.dir .v .w) N (mask U ℓ)).r q := by
    by_cases mem : q ∈ U <;> simp [stay, endpointFamily, maskOne, mem, hr, mask, analyticRoots]
  exact transition_relabel D pact _ (spin_primitive N) _ _ _ hζ
    (fun q => e.mask_eq .v .w d)
    (analyticRoots_ready _ _ _ hv) (analyticRoots_ready _ _ _ hv)
    (h.settled fuel (.inl rfl)) (h.settled fuel (.inr rfl))
    (marked _) (marked _)

lemma loc (h : ∀ arc, M.Good arc S s)
    (fuel : ∀ arc, Fueled r c e arc (C.k i) C.a)
    (d : ThetaLimit n → ZMod N)
    (hr : ∀ q, M.root true S q = (S.σ M.ζ) ^ (d q).val * M.root false S q) :
    M.port true S r c e D pact * permuteJets D (pact (r.shape.trans (mask (e.src .v) d))) =
      permuteJets D (pact (r.shape.trans (mask (e.dst .v .w) d))) * M.port false S r c e D pact := by
  have marked (U) (q) :
      (M.stay true S r c e U).r q =
        (S.σ M.ζ) ^ (mask U d q).val * (M.stay false S r c e U).r q := by
    by_cases mem : q ∈ U <;> simp [stay, endpointFamily, maskOne, mem, hr, mask]
  rewrite [← eq_mul_inv_iff_mul_eq]
  have tr (x : ThetaLimit n → ZMod N) : r.shape.trans x = r.shape.twist 1 x := by simp [Polylogarithm.Shape.twist]
  rewrite [tr, tr]
  exact transition_relabel D pact _ (M.prim S) 1 _ _ (one_mark (M.prim S))
    (fun q => e.mask_eq .v .w d)
    ((h false).settled (fuel false) (.inl rfl)).ready
    ((h false).settled (fuel false) (.inr rfl)).ready
    ((h true).settled (fuel true) (.inl rfl)) ((h true).settled (fuel true) (.inr rfl))
    (marked _) (marked _)

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.Marks.Good
