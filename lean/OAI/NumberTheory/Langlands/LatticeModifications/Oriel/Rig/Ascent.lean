module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Rig.Ride
public import OAI.NumberTheory.Langlands.LatticeModifications.Sale
public import OAI.NumberTheory.Langlands.Price.IsIntegral.IntegralHeart

/-! # Rig makes rides -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP Flight
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}
  {b : x.Buttons} {s : ℕ → ℕ}
  {c z : Seal.Mode}
  {σ : Type} [Fintype σ] {d : σ → ℕ}

-- DG-deferred lights.
set_option backward.isDefEq.lazyProjDelta false


namespace Rig

variable (r : Rig t U F a m b s c z d)


lemma solid [PackLaw] : r.metal.Good := Metal.pack_good (fun _ => r.good.metal)

open Pair

variable [PackLaw] [Service] [PricingAPI] [ComparisonAPI] [SkyAPI] [SealLaw]

lemma ride (q : σ → ℚ) :
    ∃ (E : Ac.{0}) (_ : Abel E) (_ : Measured E) (o : r.Ride E), o.q = q := by
  let := r.solid.integral.iMeasured
  have h := r.solid.integral.iMeasured_zeroth
  refine ⟨_,_,_,⟨_,h,q,corner_path _ r.solid h _ ?_ q⟩,rfl⟩
  intro u hu
  have hz := r.k.enters.maps hu
  have va := r.backed.valid c z
  exact ⟨_,_,_,_,(va.ready.complete c hz).direct r.up,
    (va.license.seats c hz).direct r.up,r.billed.shows hz,r.shines hu hz⟩

end Rig
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
