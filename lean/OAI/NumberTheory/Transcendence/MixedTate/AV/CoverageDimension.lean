module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Cart
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lie
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-!
# Lie dimension is dimension; good descends
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {k k' : Type} [Field k] [Field k'] {G : AGp (Sp k)}

lemma Good.topologicalKrullDim (h : G.Good) :
    topologicalKrullDim G.alg.X = G.dim := by
  have := h.smooth
  have := h.geo
  have := GeometricallyConnected.connectedSpace_of_subsingleton G.alg.π
  let z := (0 : G.ratPt).val
  unfold dim
  rw [(Lie.tanEquiv ..).finrank_eq, (G.alg.π.smoothAt z.support).finrank_tangent,
    G.alg.π.rdim_eq_dim]

lemma Good.geomIntegral (h : G.Good) : GeometricallyIntegral G.alg.π := by
  constructor
  intro K _ s Z i p hp
  have : Smooth p := MorphismProperty.of_isPullback (P := @Smooth) hp h.smooth
  have : ConnectedSpace Z := h.geo.1 _ _ _ hp
  exact p.isIntegral_of_smooth

universe v in
lemma descent_geomConnected {X X' S S' : Scheme.{v}} {u : S' ⟶ S} [Surjective u]
    {a : X' ⟶ X} {f : X ⟶ S} {f' : X' ⟶ S'} (sq : IsPullback a f' f u)
    (h : GeometricallyConnected f') :
    GeometricallyConnected f := by
  constructor
  intro K _ y Z i p pb
  obtain ⟨q, _⟩ := (pullback.fst y u).surjective (IsLocalRing.closedPoint K)
  let t := (pullback y u).fromSpecResidueField q
  let v := t ≫ pullback.fst y u
  let y' := t ≫ pullback.snd y u
  have hv : v ≫ y = y' ≫ u := by simp [v, y', pullback.condition]
  have pc := IsPullback.of_hasPullback f' y'
  have hpb := pc.paste_horiz sq
  rw [← hv] at hpb
  let j := pb.lift (pullback.fst f' y' ≫ a) (pullback.snd f' y' ≫ v) (by
    rw [Category.assoc (pullback.snd ..), hpb.w])
  have hj : IsPullback j (pullback.snd f' y') p v :=
    IsPullback.of_right (by simpa [j] using hpb) (by simp [j]) pb
  have : Surjective v := ⟨Function.surjective_to_subsingleton _⟩
  have : Surjective j := MorphismProperty.of_isPullback hj.flip this
  have : ConnectedSpace (pullback f' y' : Scheme) := h.1 y' _ _ pc
  exact j.surjective.connectedSpace j.continuous

lemma Cart.desc_good {u : Sp k' ⟶ Sp k} {G' : AGp (Sp k')}
    (a : Cart u G' G) (h : G'.Good) : G.Good := by
  have : Surjective u := ⟨Function.surjective_to_subsingleton _⟩
  refine ⟨?_, descent_geomConnected a.alg.pb h.geo⟩
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) a.alg.pb.flip
    ⟨⟨this, inferInstance⟩, inferInstance⟩ h.smooth

end OAI.NumberTheory.Transcendence.AGp
