module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Purity
public import OAI.NumberTheory.Transcendence.Deep.Weil.CurveTrace
import Mathlib.LinearAlgebra.Trace

/-!
# Trace of rational crystalline Frobenius for curves

Specialize the complex-fiber trace to crystalline operations. The
base-change intertwining argument is the same as for purity in Frob.Purity,
retaining the description of the special-fiber endomorphism.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence

lemma IsBC.endo_trace {R S X Y : Type*} [CommRing R] [CommRing S]
    [AddCommGroup X] [Module R X] [Module.Free R X] [Module.Finite R X]
    [AddCommGroup Y] [Module S Y]
    {σ : R →+* S} {f : X → Y} (h : IsBC σ f)
    (x : Module.End R X) (y : Module.End S Y) (hy : ∀ a, y (f a) = f (x a)) :
    LinearMap.trace S Y y = σ (LinearMap.trace R X x) := by
  let := σ.toAlgebra
  change IsBC (algebraMap R S) f at h
  have m : y = h.equiv.conj (x.baseChange S) := h.ext (by simp [hy, equiv_symm_apply])
  rw [m, LinearMap.trace_conj', LinearMap.trace_baseChange]
  rfl

namespace Deep

open Weil Crys Cell LogFam Geo PP IsLocalRing

variable [AdicSpec] [EvalFacts] [DRComparison] [CTraceCurve] {pp : PP} {o : Op}

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg Cx.H Cx.Pairing.H

namespace Weil.Setup

variable {S : Setting} (s : Setup S) {X : SchFT ℤ_[S.p]}
  {Z : Cell (SchFT ℚ_[S.p])}
  {a : Along Z (starMap X) (Sp.map (algebraMap ℤ_[S.p] ℚ_[S.p]))}

include s in
lemma curve
    [Smooth X.π] [IsProjective X.π] [GeometricallyConnected X.π]
    (m : o.Multiplicative) (hd : Dim X 1) (ha : a.IsCart) (r : pp.RationalPhi o a 1) :
    LinearMap.trace ℚ_[S.p] _ r.φ = S.p + 1 - Nat.card (X.pt (Sp.pt (residue ℤ_[S.p]))) := by
  let Y := X.baseChange (Sp.map s.ι)
  let c : SFT.Cart (Sp.map s.ι) Y X := X.cart _
  have : Smooth Y.π := MorphismProperty.of_isPullback c.pb inferInstance
  have : IsProjective Y.π := MorphismProperty.of_isPullback c.pb inferInstance
  have : GeometricallyConnected Y.π := MorphismProperty.of_isPullback c.pb inferInstance
  obtain ⟨f, _, he⟩ := s.prime c
  have hf : OverFrob c 1 f := he

  have hc : count f = Nat.card (X.pt (Sp.pt (residue ℤ_[S.p]))) := by
    let e : ResidueField ℤ_[S.p] ≃+* ZMod S.p := PadicInt.residueField
    have := Finite.of_equiv _ e.symm.toEquiv
    refine hf.count_eq one_pos ?_ ((algebraMap _ _).comp e.toRingHom) _
      (PadicInt.ext_recNil (by rw [s.reduction.zero]; exact IsNilpotent.zero) ..)
    rw [Nat.card_congr e.toEquiv, Nat.card_zmod, pow_one]

  let E := (s.oExtension m).extend s.τ_flat
  have h (x) : E.sp f 1 (s.image c x) = s.image c (r.absPhi.φN x) := by
    have := s.domain
    have := s.charZero
    have := s.complete
    dsimp only [E]
    rw [image, image, OExtension.extend_baseO, AbsPhi.mapN_φN]
    exact congrArg (baseO s.τ Y 1)
      (Vertex.pull_prime s.reduction o s.r c f he r.absPhi _)
  obtain ⟨l, bc, hl⟩ := (generic_isBC (Vertex.good X) ha 1).endo_factor
    (s.image_bc c 1) r.absPhi.φN r.φ (E.sp f 1) r.compat h

  have := generic_finite (Vertex.good X) ha 1
  apply s.ν.injective
  rw [← bc.endo_trace r.φ (E.sp f 1) hl, CTraceCurve.trace_one E (hd.cart c) one_pos hf.framed,
    pow_one, hc, map_sub, map_add, map_natCast, map_one, map_natCast]

end Weil.Setup

lemma PP.RationalPhi.curve {p : ℕ} [Fact p.Prime] {X : SchFT ℤ_[p]}
    [Smooth X.π] [IsProjective X.π] [GeometricallyConnected X.π]
    {Z : Cell (SchFT ℚ_[p])}
    {a : Along Z ((single Vertex.point).map (Vertex.diag X))
      (Sp.map (algebraMap ℤ_[p] ℚ_[p]))}
    (r : pp.RationalPhi o a 1) (m : o.Multiplicative) (hp : 2 < p)
    (hd : Dim X 1) (ha : a.IsCart) :
    LinearMap.trace ℚ_[p] _ r.φ = p + 1 - Nat.card (X.pt (Sp.pt (residue ℤ_[p]))) := by
  obtain ⟨s⟩ := stdSetup hp
  exact s.curve m hd ha r

end Deep
end OAI.NumberTheory.Transcendence
