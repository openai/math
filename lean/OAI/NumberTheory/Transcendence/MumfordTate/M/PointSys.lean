module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.AnchorSys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameBase

/-!
# Realizations at algebraic fibers

Compute at any algebraic point in the affine line away from the boundary,
in frames transported along a chosen complex path. Algebraic gauges give
uniformity of the slot actions on the T-block, complementing the uniformity
of periods given by the adapted frame.

In particular we deduce flag compatibility (and uniformity) of the
absolute comparisons read from realization slots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Deck

open Matrix Groups Deep Arith.Local Betti Curves

local notation "s₀" => algebraMap ℚ ℂ
local notation "s'" => algebraMap qbar ℂ

variable [StiffGeometry]
variable {pp : PP} {geo : GeoPred} {t : Sys ⊥ Unit} (D : Deck pp geo t)
  {S : Setup} (r : S.Capsule (gl1 t.P).val) {p : Nat.Primes}
variable {x : qbar} {z : S.base.plane}
  (hx : s' x = (z : ℂ)) (γ : πpath S.base.anchor z)

abbrev point : Sys qbar S.indices := D.alg.obj ((@r.d).frames hx γ)

lemma point_P : (D.point r hx γ).P = r.A γ := (@r.d).frames_period hx γ

variable [Geo.Comparison]

lemma point_reads : RSys.Reads (D.alg.reader s')
    (S.there s' x hx γ) (D.point r hx γ) := by
  rw [Setup.there, ← (@r.d).frames_b]
  exact D.natural'.reads .val _

lemma point_based :
    D.point r S.basedQbar (.refl _) = (D.anchor r).base bot_le := by
  rw [anchor, ← D.base]
  have cart := S.isCart_change (x := S.a) (algebraMap ℚ qbar) rfl
  have comp : (s').comp (algebraMap ℚ qbar) = s₀ := Subsingleton.elim ..
  rw [← D.natural'.obj_along cart comp .val]
  apply congrArg D.alg.obj
  rw [Setup.Describes.here]
  apply Cell.Frames.ext
  · refine DFunLike.ext _ _ fun i => ?_
    rw [Cell.Frames.along_b, (@r.d).frames_b, (@r.d).frames_b, S.change_atBasis _ S.basedQbar]
  · refine DFunLike.ext _ _ fun i => ?_
    rw [Cell.Frames.along_d, (@r.d).frames_d, (@r.d).frames_d, S.change_specialize]

lemma point_slot (f : S.Full p) (i : RI qbar) :
    IsGood ((D.point r hx γ).T i).val S.P.bC.val S.P.bC.val
      ((gl1 ((t.base bot_le).T i)).val⁻¹ ^ S.r)
      (glDual (((D.sys r).base bot_le).T i)).val := by
  have g := f.uniform x hx γ (D.alg.reader s' (.inl i))
  rw [(D.point_reads r hx γ).inl, Setup.again, (D.point_reads r _ _).inl,
    D.point_based, RSys.base_T] at g
  rw [← D.tate'.inl, GSys.tate_gl1, inv_inv, RSys.base_T, sys, shadowSys_T,
    ((D.casts r f.stable).T _).dual_shadow]
  exact g

lemma point_pad (f : S.Full p) (q : Nat.Primes) (ι) :
    IsGood ((D.point r hx γ).pp q ι).val S.P.bC.val
      (r.H.pairPoly.map (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) (z : ℂ)))
      ((gl1 (t.pp q ι)).val⁻¹ ^ S.r)
      (glDual ((D.sys r).pp q ι)).val := by
  rw [RSys.pp, RSys.pp, RSys.pp, D.point_P, Units.val_mul, map_mul, map_mul, Units.val_mul,
    Units.val_mul, mul_inv, mul_pow, D.tblock_P]
  exact (r.H.good γ).mul (D.point_slot r hx γ f (.pad q ι))

lemma point_pad_inv (f : S.Full p) (q : Nat.Primes) (ι) :
    IsGood ((D.point r hx γ).pp q ι)⁻¹.val
      (r.H.pairPoly.map (Polynomial.eval₂RingHom (algebraMap ℚ ℂ) (z : ℂ)))
      S.P.bC.val ((gl1 (t.pp q ι)).val ^ S.r)
      ((D.sys r).pp q ι).valᵀ :=
  (D.point_pad r hx γ f q ι).gl_inv (by
    rw [← mul_pow, mul_inv_cancel₀ (Units.ne_zero _), one_pow])

end OAI.NumberTheory.Transcendence.MumfordTate.M.Deck
