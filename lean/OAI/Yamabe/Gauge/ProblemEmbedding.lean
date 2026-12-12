module

public import OAI.Yamabe.Degree.EquationEmbedding
import Mathlib.Analysis.Normed.Operator.Banach
public import OAI.Yamabe.Gauge.EmbeddingOrientation
public import OAI.Yamabe.Degree.Transfer
import OAI.Yamabe.Degree.Naturality
import OAI.Yamabe.Degree.Linearization
import OAI.Yamabe.Gauge.ActionDifferential
import OAI.Yamabe.Manifolds.Lie.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap

/-!
A gauge-compatible embedding with an acyclic linearized quotient transports absolute degree
between corresponding solution regions.
-/

namespace OAI

noncomputable section

open Function Filter
open scoped Topology ContDiff
open Yamabe.Manifolds Yamabe.Gauge Analysis.Hilbert

open Yamabe.Fredholm

namespace Yamabe.Gauge.OperatorPair.Embedding

/-! ## Free pairs

Our transport agrees with quasi-isomorphism transport at free pairs: use
compatible augmentations which are also genuine left inverses.
-/
variable {G X Y G' X' Y' W : Type}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

variable (P : OperatorPair G X Y) (Q : OperatorPair G' X' Y')
    (h : G →L[ℝ] G') (i : X →L[ℝ] X') (j : Y →L[ℝ] Y') (r : X' →L[ℝ] W)
    (p : G' →L[ℝ] G)

variable {P Q h i j r p}

lemma at_free (e : P.Embedding Q h i j r p) (hp : P.Free) (hq : Q.Free) :
    P.QuasiIso Q i j ∧ ∀ o, P.quasiTransport Q i j o = e.transport o := by
  let B := pullbackRow i p Q.leftInverse
  let C := adjustedRow Q r p Q.leftInverse
  have bc : e.CompatibleRows B C := e.rows hq.lift.adm
  have hu : P.Augments Q i j B C i (j.prodMap h) :=
    { src := hp
      tgt := hq
      square := e.eqn
      gauge := fun g => ⟨_, e.gauge g⟩
      left := e.pre_left hq.lift
      right := e.post_left hq.lift
      square_augment := bc.square
      ker := fun x _ => ⟨0, by rw [map_zero, sub_self]⟩
      cok := fun y => ⟨0, by change _ = j y - j y; rw [map_zero, sub_self]⟩ }
  have quasi := hu.quasi_iff.mp bc.quasi
  exact ⟨quasi, fun o =>
    (Q.viaRow C).injective ((hu.quasiTransport_viaRow quasi o).symm.trans (bc.transport_eq o))⟩

end Yamabe.Gauge.OperatorPair.Embedding

namespace Yamabe.Degree.EquationEmbedding

variable {G H X Y X' Y' W : Type}
    [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
    [Group H] [TopologicalSpace H] [Space H] [LieGroup H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [CompleteSpace Y']
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

variable (a : AffineAction G X) (b : SmoothRepresentation G Y) (f : X → Y)
    (a' : AffineAction H X') (b' : SmoothRepresentation H Y') (f' : X' → Y')
    (ρ : G →G H) (i : X →ᴬ[ℝ] X') (j : Y →L[ℝ] Y') (r : X' →L[ℝ] W)

variable {a b f a' b' f' ρ i j r}

/-! ## Differentiating embeddings -/

omit [CompleteSpace X] [CompleteSpace X'] in
/-- Orbit derivative commutes with equivariant affine inclusion. -/
public lemma vel
    (cfg : ∀ g x, i (a.act g x) = a'.act (ρ g) (i x))
    (x : X) (ξ : Lie G) :
    a'.velocity (i x) (ρ.dLie ξ) = i.contLinear (a.velocity x ξ) := by
  have hs : i ∘ (fun η => a.act (Lie.exp G η) x) =
      (fun η => a'.act (Lie.exp H η) (i x)) ∘ ρ.dLie := by
    funext η
    simp only [comp_apply, cfg, ρ.map_exp]
  have hl := i.hasFDerivAt.comp 0 (a.hasFDerivAt_velocity x)
  have hd : HasFDerivAt (fun η => a'.act (Lie.exp H η) (i x)) (a'.velocity (i x)) (ρ.dLie 0) := by
    rw [map_zero]
    exact a'.hasFDerivAt_velocity _
  rw [hs] at hl
  have he := (hd.comp 0 ρ.dLie.hasFDerivAt).unique hl
  exact DFunLike.congr_fun he ξ

variable {n m : ℤ} (e : EquationEmbedding a b f a' b' f' ρ i j r)
    (hf : FredholmEquation a b f n) (hf' : FredholmEquation a' b' f' m)

include e

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] [CompleteSpace W] in
lemma linearization_comm (g : G) (v : X) :
    i.contLinear (a.lin g v) = a'.lin (ρ g) (i.contLinear v) := by
  have hs : i ∘ a.act g = a'.act (ρ g) ∘ i :=
    funext (e.map_config g)
  have hl := i.hasFDerivAt.comp 0 (a.hasFDerivAt_act g 0)
  rw [hs] at hl
  have he := hl.unique ((a'.hasFDerivAt_act (ρ g) (i 0)).comp 0 i.hasFDerivAt)
  exact DFunLike.congr_fun he v

omit [CompleteSpace Y] [CompleteSpace Y'] [CompleteSpace W] in
omit [CompleteSpace X] [CompleteSpace X'] in
public lemma retraction [Hilbertizable (Lie H)] :
    ∃ p : Lie H →L[ℝ] Lie G, LeftInverse p ρ.dLie := by
  -- ρ.dLie injective, range = ker(r vel)
  have he : ρ.dLie.range = (r ∘L a'.velocity (i 0)).ker := by
    ext ξ
    constructor
    · rintro ⟨ξ, rfl⟩
      change r (a'.velocity (i 0) (ρ.dLie ξ)) = 0
      rw [vel e.map_config, e.annihilates_image]
    · exact e.gauge_injective 0 ξ
  have hc : IsClosed (ρ.dLie.range : Set (Lie H)) := by
    rw [he]
    exact ContinuousLinearMap.isClosed_ker _
  obtain ⟨proj, hproj⟩ := Hilbertizable.closedComplemented ρ.dLie.range hc
  -- Invert onto range
  let d := ρ.dLie.equivRange e.injective_h hc
  refine ⟨d.symm.toContinuousLinearMap ∘L proj, fun ξ => ?_⟩
  change d.symm (proj (d ξ)) = ξ
  rw [hproj, d.symm_apply_apply]

include hf hf'

variable {p : Lie H →L[ℝ] Lie G}

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] [CompleteSpace W] in
public lemma eqn_lin (x v) :
    fderiv ℝ f' (i x) (i.contLinear v) = j (fderiv ℝ f x v) := by
  have hs : f' ∘ i = j ∘ f := funext e.map_equation
  have hl := ((hf'.sm.differentiable (by simp) (i x)).hasFDerivAt).comp x i.hasFDerivAt
  rw [hs] at hl
  have he := hl.unique (j.hasFDerivAt.comp x ((hf.sm.differentiable (by simp) x).hasFDerivAt))
  exact DFunLike.congr_fun he v

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] [CompleteSpace W] in
public lemma linear (hp : LeftInverse p ρ.dLie) (x) :
    (linearization a f x).Embedding (linearization a' f' (i x)) ρ.dLie i.contLinear j r p where
  source := hf.fredholm x
  target := hf'.fredholm (i x)
  gauge := vel e.map_config x
  eqn := e.eqn_lin hf hf' x
  left := hp
  injective_i := e.injective_i
  injective_j := e.injective_j
  annihilates_image := e.annihilates_image
  gauge_injective := e.gauge_injective x
  gauge_surjective := e.gauge_surjective x
  augmented_injective := e.augmented_injective x
  augmented_surjective := e.augmented_surjective x

/-! ## Matching orientations -/

variable (hp : LeftInverse p ρ.dLie)

/-- It suffices to compare orientations at one point. -/
public lemma propagate {o o'}
    (ho : ContinuousOrientation a f o) (ho' : ContinuousOrientation a' f' o') (x : X)
    (h : (e.linear hf hf' hp x).transport (o x) = o' (i x)) :
    ∀ y, (e.linear hf hf' hp y).transport (o y) = o' (i y) := by
  have h' : OperatorPair.orientationBundle.ContinuousSection (linearization a' f') o' := ho'
  have h₂ := h'.comp i.continuous
  have h₁ := OperatorPair.Embedding.cont_transport (e.linear hf hf' hp) ho h₂.continuous
  exact congrFun (h₁.eq h₂ (i := x) h)

lemma match_orient :
    ∃ o o', ContinuousOrientation a f o ∧ ContinuousOrientation a' f' o' ∧
      ∀ x, (e.linear hf hf' hp x).transport (o x) = o' (i x) := by
  -- Choose global continuous orientations, matched at zero
  let emb := e.linear hf hf' hp
  obtain ⟨o, ho⟩ := hf.exists_orient
  obtain ⟨o', ho', he⟩ := hf'.exists_orient_eq (i 0) ((emb 0).transport (o 0))
  exact ⟨o, o', ho, ho', e.propagate hf hf' hp ho ho' 0 he.symm⟩

omit [CompleteSpace X] [CompleteSpace Y] [CompleteSpace X'] [CompleteSpace Y'] [CompleteSpace W] in
lemma step (g : G) (x) :
    (e.linear hf hf' hp x).Step (e.linear hf hf' hp (a.act g x))
      (a.lin g) (b.lin g) (Lie.Ad G g) (a'.lin (ρ g)) (b'.lin (ρ g)) (Lie.Ad H (ρ g)) where
  left := hf.equiv.iso _ _
  right := by rw [e.map_config]; exact hf'.equiv.iso _ _
  vertX := e.linearization_comm g
  vertY := e.map_representation g
  vertG := ρ.dLie_Ad g
  shield := e.shield.imp (· g) (· x)

include hp

-- Test the sign at any point with matching orientations on both sides,
-- using naturality along g.
lemma positive_iff (g : G) : PreservesOrientation a b f g ↔ PreservesOrientation a' b' f' (ρ g) := by
  obtain ⟨o, o', ho, ho', match_eq⟩ := e.match_orient hf hf' hp
  rw [hf.positive_iff ho 0, hf'.positive_iff ho' (i 0)]
  unfold InvariantOrientation
  rw [← e.map_config, ← match_eq, ← match_eq,
    ← (e.step hf hf' hp g 0).transport_comm]
  exact ((e.linear hf hf' hp _).transport.apply_injective).symm

lemma index_eq : n = m :=
  (hf.index 0).symm.trans (((e.linear hf hf' hp 0).index_eq).trans (hf'.index _))

/-! ## Application of naturality -/

variable {K : Set X} {K' : Set X'}
    (hk : IsolatedLocus a f K) (hk' : IsolatedLocus a' f' K')
    (into : ∀ x ∈ K, i x ∈ K')
    (inj : ∀ x ∈ K, ∀ y ∈ K, ∀ h, a'.act h (i x) = i y → ∃ g, a.act g x = y)
    (onto : ∀ x' ∈ K', ∃ x ∈ K, ∃ h, a'.act h (i x) = x')

include hk hk' into

lemma match_free (x) (hx : x ∈ K) :
    (linearization a f x).QuasiIso (linearization a' f' (i x)) i.contLinear j ∧
    ∀ o, (linearization a f x).quasiTransport (linearization a' f' (i x)) i.contLinear j o =
      (e.linear hf hf' hp x).transport o :=
  (e.linear hf hf' hp x).at_free
    (hf.equiv.free hf.aGood (hf.fredholm _) (hk.zero x hx) (hk.free x hx))
    (hf'.equiv.free hf'.aGood (hf'.fredholm _) (hk'.zero _ (into _ hx)) (hk'.free _ (into _ hx)))

public lemma matches_of_transport {o : OrientationField a f} {o' : OrientationField a' f'}
    (he : ∀ x, (e.linear hf hf' hp x).transport (o x) = o' (i x)) :
    Matches a f K a' f' i (fun _ => j) o o' := by
  intro x hx
  rw [i.fderiv]
  exact ((e.match_free hf hf' hp hk hk' into x hx).2 _).trans (he _)

include inj onto

-- `Transfer` with one sheet thanks to orbit bijection.
public lemma transfer :
    Transfer a b f K a' b' f' K' ρ i (fun _ => j) 1 where
  equiv := e.map_config
  equiv_op := fun g _ => e.map_representation g
  smooth := fun _ _ => Eventually.of_forall fun _ => i.contDiff.contDiffAt
  smooth_op := fun _ _ => Eventually.of_forall fun _ => contDiffAt_const
  comm := fun _ _ => Eventually.of_forall e.map_equation
  quasi := by
    intro x hx
    rw [i.fderiv]
    exact (e.match_free hf hf' hp hk hk' into x hx).1
  maps := fun {x} => into x
  covers := by
    apply covers_one
    · intro x hx y hy he
      obtain ⟨g, hg⟩ := a'.q_eq_q.mp he
      exact a.q_eq_q.mpr (inj x hx y hy g hg)
    · intro x' hx'
      obtain ⟨x, hx, h, hh⟩ := onto x' hx'
      exact ⟨x, hx, a'.q_eq_q.mpr ⟨h, hh⟩⟩

lemma degree_eq (hor : Orientable a b f ↔ Orientable a' b' f') :
    absDegree? a b f K = absDegree? a' b' f' K' := by
  obtain rfl := e.index_eq hf hf' hp
  have hi : FredholmEquation a b f 0 ↔ FredholmEquation a' b' f' 0 := by
    constructor
    · intro h
      rw [← h.index 0, hf.index]
      exact hf'
    · intro h
      rw [← h.index 0, hf'.index]
      exact hf
  unfold absDegree?
  by_cases h : FredholmEquation a' b' f' 0 ∧ Orientable a' b' f'
  · -- Both in the index zero orientable case; `Transfer` and matching
    -- orientations allow naturality of degree.
    rw [ite_eq_left (And.imp hi.mpr hor.mpr h), ite_eq_left h]
    apply congrArg some
    have ht := e.transfer hf hf' hp hk hk' into inj onto
    obtain ⟨o, o', ho, ho', he⟩ := e.match_orient hf hf' hp
    have hm := e.matches_of_transport hf hf' hp hk hk' into he
    simpa only [one_mul] using ht.absoluteDegree_eq (hi.mpr h.1) h.1 (hor.mpr h.2) h.2 hk hk'
      ⟨_, _, ho, ho', hm⟩
  · rw [ite_eq_right (mt (And.imp hi.mp hor.mp) h), ite_eq_right h]

omit hp hk hk' into inj onto in
public theorem embedding_invariance [Hilbertizable (Lie H)] :
    Result a b f a' b' f' ρ i n m := by
  obtain ⟨p, hp⟩ := e.retraction
  exact ⟨e.index_eq hf hf' hp, e.positive_iff hf hf' hp,
    fun hor hk hk' into inj onto => e.degree_eq hf hf' hp hk hk' into inj onto hor⟩

end Yamabe.Degree.EquationEmbedding

end

end OAI
