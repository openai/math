module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.PointSys
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PPeriodFormula
import Mathlib.Algebra.Algebra.Hom.Rat

/-!
# Spot checks

We transfer the pointwise calculation along the inclusion from algebraic
numbers to the algebraic p-adic field. This uses the étale paths whose
action can be computed by complex continuation.
-/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Deck

open Matrix Groups Deep Arith.Local Betti Curves

local notation "s₀" => algebraMap ℚ ℂ
local notation "s'" => algebraMap qbar ℂ

variable [StiffGeometry]
variable {pp : PP} {geo : GeoPred} {t : Sys ⊥ Unit} (D : Deck pp geo t)
  {S : Setup} (r : S.Capsule (gl1 t.P).val) {p : Nat.Primes}

variable [ArtinKit] [Geo.Comparison] [pp.Basic]
variable (q : Nat.Primes) (ι : qbar →+* Qpbar q)
  {x : Qpbar q} {y : qbar} {z : S.base.plane}
  (hy : s' y = (z : ℂ)) (hx : pEmbedAlg q ι x = (z : ℂ))
  (γ : πpath S.base.anchor z)

open AlgebraicGeometry

lemma point_matrix
    (b : Module.Basis S.indices ℚ_[q] ((S.atPt x).ET q S.r))
    (hb : ∀ i, b i = (S.atPt x).BET (Sp.pt (pEmbedAlg q ι)) q S.r
      (S.atBasis _ x hx γ i)) :
    ((D.point r hy γ).pp q ι)⁻¹.val =
      (pp.matrix (p := q) (X := S.atPt x) (i := S.r)
        (fun i => S.specialize x (S.on_point hx) (r.e i)) b).map
        ((pEmbed q ι).comp (BD.inc q).toRingHom) := by
  have hxy : ι y = x := (pEmbedAlg q ι).injective ((pEmbedAlg_ι q ι y).trans (hy.trans hx.symm))
  have h : (pEmbedAlg q ι).comp ι = s' := RingHom.ext (pEmbedAlg_ι q ι)
  have cart := S.isCart_change ι hxy
  let u := (@r.d).frames hy γ
  have he : (fun i => (S.change ι hxy).etLift q S.r (Geo.hol_pt_comp h) (u.b i)) = b := by
    funext i
    rw [hb, Cell.Along.etLift_apply, show u.b = _ from (@r.d).frames_b hy γ,
      S.change_atBasis hy hx]
  have hd : (fun i => S.specialize x (S.on_point hx) (r.e i)) =
      fun i => (S.change ι hxy).pullD S.r (u.d i) := by
    funext i
    rw [show u.d i = _ from (@r.d).frames_d hy γ i, S.change_specialize]
  rw [point, D.pad, Cell.Frames.pPeriodC, ← map_inv, u.pPeriod_along pp cart h, he, hd]
  change Matrix.map _ (pEmbed q ι) = _
  rw [pp.period_inv_val (u.d.formsBasis.map_bc (cart.isBC_pullD (pEmbedAlg q ι) S.r))]
  rfl

lemma spots (f : S.Full p) (g : Setup.RoutePack r p) :
    g.Spots pp t (D.sys r) := by
  intro q ι x alg hx
  let z := S.complexPt (pEmbedAlg q ι) x hx
  have hz : pEmbedAlg q ι x = (z : ℂ) := rfl
  let y : qbar := ⟨z, mem_algebraicClosure_iff.mpr (alg.algHom (pEmbedAlg q ι).toRatAlgHom)⟩
  have hy : s' y = (z : ℂ) := rfl
  let γ : πpath S.base.anchor z := direct S.base.anchor z
  obtain ⟨a,ha,hb⟩ := g.arch.basis_walk (S.tracePt x hx) (pEmbedAlg q ι) hz γ
  refine ⟨a, RingHom.ext fun u => (pEmbedAlg q ι).injective
    ((ha u).trans (pEmbedAlg_ι q ι u).symm), ?_⟩
  dsimp only
  rw [Setup.RoutePack.pathMatrix, ← D.point_matrix r q ι hy hz γ _ (hb q)]
  exact ⟨Units.isUnit _, D.point_pad_inv r hy γ f q ι⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.Deck
