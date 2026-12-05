module
public import OAI.Yamabe.Fredholm.ClosedEquations
public import OAI.Yamabe.Index.SquareCriterion
import OAI.Yamabe.Degree.Linearization
import OAI.Yamabe.Gauge.PairSegments
import OAI.Yamabe.Index.EllipticSymbol
import OAI.Yamabe.Elliptic.AdjointDef
import OAI.Yamabe.Elliptic.SmoothKernel
import OAI.Yamabe.Sobolev.Domain
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.Yamabe.Index.SymbolInvariance
import OAI.Yamabe.Index.ModuloCompact
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
import OAI.Yamabe.Gauge.FredholmAugmentation
import OAI.Yamabe.Gauge.SmoothAugmentation
import OAI.Yamabe.Fredholm.MonopoleCount
import OAI.Yamabe.Gauge.GaugeEvaluation
import OAI.Yamabe.Index.SymmetryOperators
import OAI.Yamabe.Manifolds.Bundle.ConnectionExistence
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.Projections

namespace OAI

/-!
# Orientation characters of the gauge group

Symbol symmetries act on gauge generators, variations and equation values. The
three actions intertwine the gauge equations modulo compact operators. This
identifies the orientation sign of a gauge with a character of the group of
invertible symbol symmetries.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8
open scoped Yamabe.NormedInstances

namespace Yamabe.Index

/-!
## Character on symbol automorphisms

Consider a Fredholm gauge pair `P` and an action on the underlying spaces by
automorphisms commuting with the arrows **modulo compact operators**.

Each automorphism induces an exact isomorphism on the pair, if we allow the
destination arrows to be changed by compact operators. Meanwhile, orientation
is canonically transported by such changes. Thus we obtain a sign character
of the group.

The lemma `exists_character` identifies the character's value via any forward
isomorphism between pairs in the compact-perturbation class.
-/

section
open Gauge Fredholm

variable {G X Y : Type}
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {P Q R S : OperatorPair G X Y}

/-- The maps form an automorphism of `P` modulo compact operators. -/
private structure Preserves (P : OperatorPair G X Y)
    (x : X ≃L[ℝ] X) (y : Y ≃L[ℝ] Y) (g : G ≃L[ℝ] G) : Prop where
  gauge : P.L ∘L g.toContinuousLinearMap ≈ₖ x.toContinuousLinearMap ∘L P.L
  eqn : P.D ∘L x.toContinuousLinearMap ≈ₖ y.toContinuousLinearMap ∘L P.D

variable {x : X ≃L[ℝ] X} {y : Y ≃L[ℝ] Y} {g : G ≃L[ℝ] G}

private theorem exists_iso_base (h : Preserves P x y g) :
    ∃ Q, P.AgreeModuloCompact Q ∧ P.Iso Q x y g := by
  let Q := P.conj x y g
  have hi : P.Iso Q x y g := P.iso_conj _ _ _
  refine ⟨Q, ⟨?_, ?_⟩, hi⟩
  · change P.L ≈ₖ Q.L
    apply CompactDifference.pre_cancel g
    refine h.gauge.trans <| CompactDifference.of_eq ?_
    exact ContinuousLinearMap.ext fun u => (hi.gauge u).symm
  · change P.D ≈ₖ Q.D
    apply CompactDifference.pre_cancel x
    refine h.eqn.trans <| CompactDifference.of_eq ?_
    exact ContinuousLinearMap.ext fun u => (hi.eqn u).symm

private theorem exists_iso (h : Preserves P x y g) (n : P.AgreeModuloCompact Q) :
    ∃ R, P.AgreeModuloCompact R ∧ Q.Iso R x y g := by
  obtain ⟨R, nr, i⟩ := exists_iso_base h
  have j := Q.iso_conj x y g
  exact ⟨_, nr.trans (i.near j n), j⟩

variable [CompleteSpace G] [CompleteSpace X] [CompleteSpace Y]

/-- All isomorphisms near `P` with the same coordinate maps have the same sign. -/
private theorem same_sign (good : P.IsFredholm) (o : P.Orientation)
    (nQ : P.AgreeModuloCompact Q) (nR : P.AgreeModuloCompact R) (nS : P.AgreeModuloCompact S)
    (i : P.Iso S x y g) (j : Q.Iso R x y g) :
    Q.isoTransport R x y g (P.segmentTransport Q o) /ₛ P.segmentTransport R o =
      P.isoTransport S x y g o /ₛ P.segmentTransport S o := by
  have e₁ : S.segmentTransport R (P.segmentTransport S o) = P.segmentTransport R o :=
    nS.segmentTransport_trans (nS.symm.trans nR) good o
  have e₂ : S.segmentTransport R (P.isoTransport S x y g o) = Q.isoTransport R x y g (P.segmentTransport Q o) :=
    (i.isoTransport_segmentTransport j (fun t => nQ.isFredholm_segment good t) o).symm
  rw [← e₁, ← e₂, SignEquiv.sdiv_apply]

/-- The sign character of symbol automorphisms. -/
private theorem exists_character
    {H : Type} [Group H]
    (good : P.IsFredholm) (o : P.Orientation)
    (x : H →* (X ≃L[ℝ] X)) (y : H →* (Y ≃L[ℝ] Y)) (g : H →* (G ≃L[ℝ] G))
    (pres : ∀ h, Preserves P (x h) (y h) (g h)) :
    ∃ χ : H →* ℤˣ, ∀ (h : H) {Q R : OperatorPair G X Y}, P.AgreeModuloCompact Q → P.AgreeModuloCompact R →
      Q.Iso R (x h) (y h) (g h) →
        Q.isoTransport R (x h) (y h) (g h) (P.segmentTransport Q o) = (χ h) • P.segmentTransport R o := by
  choose S nS iso using fun h => exists_iso_base (pres h)
  let σ (h : H) : ℤˣ := P.isoTransport (S h) (x h) (y h) (g h) o /ₛ P.segmentTransport (S h) o
  have spec (h : H) {Q R : OperatorPair G X Y} (nQ : P.AgreeModuloCompact Q) (nR : P.AgreeModuloCompact R)
      (i : Q.Iso R (x h) (y h) (g h)) :
      Q.isoTransport R (x h) (y h) (g h) (P.segmentTransport Q o) = σ h • P.segmentTransport R o :=
    (eq_smul_iff_sdiv_eq ..).mpr (same_sign good o nQ nR (nS h) (iso h) i)
  refine ⟨MonoidHom.mk' σ ?_, ?_⟩
  · intro h k
    -- Lift `k` to an isomorphism and follow by a lift of `h`.
    obtain ⟨R, nR, j⟩ := exists_iso (pres h) (nS k)
    have ij : P.Iso R (x (h * k)) (y (h * k)) (g (h * k)) := by
      rw [map_mul, map_mul, map_mul]
      exact (iso k).trans j
    -- Compute the sign of `h * k` using this composite lift.
    apply smul_right_cancel (P.segmentTransport R o)
    rw [← spec (h * k) (.refl _) nR ij]
    calc
      _ = (S k).isoTransport R (x h) (y h) (g h)
            (P.isoTransport (S k) (x k) (y k) (g k) (P.segmentTransport P o)) := by
          rw [map_mul, map_mul, map_mul]
          exact (iso k).isoTransport_trans j good _
      _ = _ := by
          rw [spec k (.refl _) (nS k) (iso k), SignEquiv.map_smul, spec h (nS k) nR j,
              ← mul_smul, mul_comm]
  · intro h Q R
    exact spec h

end

/-!
## Gauge orientation via a larger sign character

Map a gauge transformation into an abstract group of symbol automorphisms.
If all sign characters of this group are trivial on the gauge transformation,
then it acts positively on orientations in the sense of `Degree.PreservesOrientation`.
-/

section
open Manifolds Gauge Degree

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]
  {a : AffineAction G X} {b : SmoothRepresentation G Y} {f : X → Y} {i : ℤ}

/-- Gauge positivity by symbol character. -/
private theorem positive_of_symbol
    (hf : FredholmEquation a b f i)
    (P : OperatorPair (Lie G) X Y) (near : ∀ z, P.AgreeModuloCompact (linearization a f z))
    {H : Type} [Group H]
    (x : H →* (X ≃L[ℝ] X)) (y : H →* (Y ≃L[ℝ] Y)) (g : H →* (Lie G ≃L[ℝ] Lie G))
    (pres : ∀ h, Preserves P (x h) (y h) (g h))
    {u : G}
    (h : H) (hx : x h = a.lin u) (hy : y h = b.lin u) (hg : g h = Lie.Ad G u)
    (trivial_char : ∀ χ : H →* ℤˣ, χ h = 1) :
    PreservesOrientation a b f u := by
  have good := (near 0).isFredholm_iff.mpr (hf.fredholm 0)
  obtain ⟨o⟩ : Nonempty P.Orientation := inferInstance
  -- Orient all linearizations coherently by linking to `P`.
  let orient : OrientationField a f := fun z => P.segmentTransport (linearization a f z) o
  have cont : ContinuousOrientation a f orient := by
    intro z
    exact (pairOrientationLimit_const good _ o).segmentTransport_near (continuousAt_linearization a hf.sm.contDiffAt)
      (near z) (.of_forall near)
  apply (hf.positive_iff cont 0).mpr
  obtain ⟨χ, spec⟩ := exists_character good o x y g pres
  -- Use the character's defining property on the isomorphism given by `u`.
  have action := spec h (near 0) (near (a.act u 0))
  rw [hx, hy, hg, trivial_char χ, one_smul] at action
  exact action (hf.equiv.iso u 0)

end

/-!
## Sobolev action by symbol automorphisms

A group acting on a bundle by smooth automorphisms has a representation
by equivalences of Sobolev spaces. For a pair of bundles with a first-order
operator between them, if these actions respect the symbol, we get
commuting squares modulo compact operators.
-/

section
open Manifolds Sobolev Elliptic

section
variable {X : Type} [TopologicalSpace X] [Space X]

variable {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Relation between pointwise and Sobolev automorphisms. -/
private structure Realizes (P : VectorBundle X V) (m : ℕ) (f : X → V →L[ℝ] V)
    (a : P.SobolevSections m ≃L[ℝ] P.SobolevSections m) : Prop where
  regular_bundle : P.Regular ⊤
  sm : (P.hom P).SmoothSection ⊤ f
  eq_map : a.toContinuousLinearMap = P.mapSobolev P m f
  eval : ∀ u x, a u x = f x (u x)

/-- Uniqueness from pointwise action. -/
private theorem Realizes.eq_cle {P : VectorBundle X V} {m : ℕ}
    {f : X → V →L[ℝ] V} {a b : P.SobolevSections m ≃L[ℝ] P.SobolevSections m}
    (ha : Realizes P m f a)
    (hb : ∀ u x, b u x = f x (u x)) :
    a = b :=
  ContinuousLinearEquiv.ext <| funext fun u => HilbertSections.ext fun x =>
    (ha.eval u x).trans (hb u x).symm

end

variable {V W : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

section
sobDomain X
variable [CompactSpace X]

/-- A representation in smooth bundle automorphisms induces one on any of our
Sobolev spaces of sections of that bundle. -/
private theorem exists_rep {H : Type} [Group H]
    {P : VectorBundle X V} (hp : P.Regular ⊤)
    (F : H → X → V →L[ℝ] V)
    (one : F 1 = 1)
    (mul : ∀ h k, F (h * k) = F h * F k)
    (sm : ∀ h, (P.hom P).SmoothSection ⊤ (F h))
    (m : ℕ) [HighOrder m] :
    ∃ A : H →* (P.SobolevSections m ≃L[ℝ] P.SobolevSections m), ∀ h, Realizes P m (F h) (A h) := by
  let lift (h : H) := P.mapSobolev P m (F h)
  have eval (h : H) (u : P.SobolevSections m) (x : X) : lift h u x = F h x (u x) :=
    Bundle.mapSobolev_apply hp hp ((sm h).sob (hp.hom hp)) _ _
  let L : H →* (P.SobolevSections m →L[ℝ] P.SobolevSections m) := {
    toFun := lift
    map_one' := ContinuousLinearMap.ext fun u => HilbertSections.ext fun x => by
      rw [eval, one]
      rfl
    map_mul' := fun h k => ContinuousLinearMap.ext fun u => HilbertSections.ext fun x => by
      change lift _ u x = lift h (lift k u) x
      rw [eval, eval, eval, mul]
      rfl
  }
  let units := (ContinuousLinearEquiv.unitsEquiv ℝ (P.SobolevSections m)).toMonoidHom
  exact ⟨units.comp L.toHomUnits, fun h => ⟨hp, sm h, rfl, eval h⟩⟩

end

sobModels X E
variable [CompactSpace X]

/-- Commutation modulo compacts. -/
private theorem Realizes.modK {P : VectorBundle X V} {Q : VectorBundle X W} {m : ℕ} [HighOrder m]
    {f : X → V →L[ℝ] V} {g : X → W →L[ℝ] W}
    {a : P.SobolevSections (m+1) ≃L[ℝ] P.SobolevSections (m+1)} {b : Q.SobolevSections m ≃L[ℝ] Q.SobolevSections m}
    (ha : Realizes P (m+1) f a)
    (hb : Realizes Q m g b)
    {D : (X → V) → X → W} {σ : X → (E →L[ℝ] ℝ) → V → W}
    (hd : FirstOrder P Q D σ)
    (comm : ∀ x ξ v, σ x ξ (f x v) = g x (σ x ξ v)) :
    sobolevOperator m P Q D ∘L a.toContinuousLinearMap ≈ₖ
      b.toContinuousLinearMap ∘L sobolevOperator m P Q D := by
  rw [ha.eq_map, hb.eq_map]
  exact compact_comm ha.regular_bundle hb.regular_bundle ha.regular_bundle hb.regular_bundle hd hd ha.sm hb.sm comm m

end

/-! ## Application to the symbol automorphisms -/

open Manifolds Monopole GaugeSign Gauge Sobolev

venue X E4
variable [Boundaryless X] [CompactSpace X]
    {q : Equation X} {B : Bundle X SpinGaugeGroup}

/-! ### Symbol commutation -/

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] in
private theorem principal_shape (θ : Solder X E4) (x : X) (ξ : E4 →L[ℝ] ℝ) :
    ∃ (e : Fin 3 → E4), ∃ q,
      (∀ u i, (principalSymbol θ x ξ u).1 i = u.1 (e i)) ∧
      (∀ u, (principalSymbol θ x ξ u).2 = Spinor.scalar q u.2) := by
  let z := (Gram.std E4).inverse (ξ ∘L (θ x).inverse)
  refine ⟨fun i => (θ x).inverse (AntiSelfDual.complexStructure i z), E4.quat z, ?_, ?_⟩
  · intro u i
    exact AntiSelfDual.symbol_fst z (domainIdentification θ x u).1 i
  · intro u
    exact Spinor.cliff_apply z u.2

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] in
private theorem principal_comm (θ : Solder X E4)
    {p : X → SymbolAction} (hp : IsSymbolSymmetry B p) (x : X) (ξ : E4 →L[ℝ] ℝ) (u : ConfigurationFiber X) :
    principalSymbol θ x ξ (configurationAction p x u) =
      outputAction p x (principalSymbol θ x ξ u) := by
  obtain ⟨e, q, h₁, h₂⟩ := principal_shape θ x ξ
  apply Prod.ext
  · apply DualityComponents.ext
    intro i
    change _ = (p x).1 ((principalSymbol θ x ξ u).1 i)
    rw [h₁, h₁]
    rfl
  · change _ = (p x).2 (principalSymbol θ x ξ u).2
    rw [h₂, h₂]
    exact congrArg (fun c : Spinor →L[ℝ] Spinor => c u.2) (hp.comm x q).symm.eq

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] in
private theorem orb_comm (p : X → SymbolAction) (x : X) (ξ : E4 →L[ℝ] ℝ) (v : GaugeAlgebra) :
    orbitSymbol x ξ ((p x).1 v) = configurationAction p x (orbitSymbol x ξ v) := by
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro w
    change - (ξ w • (p x).1 v) = (p x).1 (- (ξ w • v))
    rw [map_neg, map_smul]
  · exact (map_zero (p x).2).symm

/-! ### Preservation modulo compact operators -/

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
private theorem preserves_principalPair (hB : B.Regular ⊤)
    {θ : Solder X E4} (hθ : B.rotationBundle.SmoothSolder ⊤ θ)
    {A : Connection X AdjointGaugeGroup} (hA : B.adjointGaugeBundle.SmoothConnection ⊤ A)
    {m : ℕ} [HighOrder m] {p : X → SymbolAction} (hp : IsSymbolSymmetry B p)
    {x y g}
    (hx : Realizes B.configDifferences (m+1) (configurationAction p) x)
    (hy : Realizes B.equationTarget m (outputAction p) y)
    (hg : Realizes B.gaugeAlgebraBundle (m+2) (fun z => (p z).1) g) :
    Preserves (principalPair B θ A m) x y g :=
  ⟨hg.modK hx (isOp_orbitDerivative hB hA) (orb_comm p),
   hx.modK hy (isOp_principal hB hθ hA) (principal_comm θ hp)⟩

/-! ### For a gauge transformation, we recover the action -/

omit [MeasurableSpace X] [BorelSpace X] [Boundaryless X] in
private theorem realizes_action [Fact (B.Regular ⊤)] {m : ℕ} [HighOrder m]
    (g : SobolevGaugeGroup B (m+2)) (hg : B.Gauge B ⊤ g.val)
    {x y z}
    (hx : Realizes B.configDifferences (m+1) (configurationAction (sectionAction g.val)) x)
    (hy : Realizes B.equationTarget m (outputAction (sectionAction g.val)) y)
    (hz : Realizes B.gaugeAlgebraBundle (m+2) (fun t => (sectionAction g.val t).1) z) :
    x = (configurationAction B (m+1)).lin g ∧ y = (outputRepresentation B m).lin g ∧
      z = Lie.Ad (SobolevGaugeGroup B (m+2)) g := by
  refine ⟨hx.eq_cle ?_, hy.eq_cle ?_, hz.eq_cle ?_⟩
  · intro u t
    exact congrFun (configurationAction_lin g u) t
  · intro u t
    rw [outputAction_sectionAction (hg.rotationBundle t)]
    exact congrFun (outputRepresentation_lin g u) t
  · intro u t
    exact SobolevGaugeGroup.Ad_apply g u t

omit [Model X E4] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace
    X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [Boundaryless X] [CompactSpace X] in
private theorem symbolAutomorphism_ok (p : SymbolAutomorphisms B) :
    IsSymbolSymmetry B p.val.val := p.val.property

omit [MeasurableSpace X] [BorelSpace X] in
/-- Gauge sign via characters. -/
public theorem preservesOrientation_of_sectionAction_char (hB : B.Regular ⊤)
    (hq : q.RegularBackground B.rotationBundle)
    {g : X → SpinGaugeGroup} (hg : B.Gauge B ⊤ g)
    (h : ∀ χ : SymbolAutomorphisms B →* ℤˣ, χ (gaugeAutomorphism hg) = 1) :
    Fredholm.PreservesOrientation q B g := by
  have hb : Fact (B.Regular ⊤) := ⟨hB⟩
  rw [Fredholm.PreservesOrientation, dite_eq_left hb]
  intro u hu
  subst g

  -- Represent the symbol automorphisms on the three spaces in the gauge pair.
  have hc : B.configDifferences.Regular ⊤ := ((regular_tangentBundle X).hom hB.gaugeAlgebraBundle).sum hB.positiveSpinors
  obtain ⟨x, hx⟩ := exists_rep hc (fun p : SymbolAutomorphisms B => configurationAction p.val.val)
    rfl (fun _ _ => rfl) (fun p => (symbolAutomorphism_ok p).config_smooth) (gaugeOrder+1)
  obtain ⟨y, hy⟩ := exists_rep hB.equationTarget (fun p : SymbolAutomorphisms B => outputAction p.val.val)
    rfl (fun _ _ => rfl) (fun p => (symbolAutomorphism_ok p).out_smooth) gaugeOrder
  obtain ⟨z, hz⟩ := exists_rep hB.gaugeAlgebraBundle (fun (p : SymbolAutomorphisms B) t => (p.val.val t).1)
    rfl (fun _ _ => rfl) (fun p => (symbolAutomorphism_ok p).ga) (gaugeOrder+2)

  -- Apply the abstract criterion, taking the principal pair as base.
  obtain ⟨A, hA⟩ := hB.adjointGaugeBundle.exists_conn
  have hθ : B.rotationBundle.SmoothSolder ⊤ q.solderForm := fun t => hq.solder t (Set.mem_univ _)
  obtain ⟨ex, ey, ez⟩ := realizes_action u hg (hx (gaugeAutomorphism hg)) (hy (gaugeAutomorphism hg)) (hz (gaugeAutomorphism hg))
  exact positive_of_symbol (Fredholm.monopoleMap_index hq)
    (principalPair B q.solderForm A gaugeOrder) (fun v => (near_principalPair hA hq v).symm)
    x y z (fun p => preserves_principalPair hB hθ hA (symbolAutomorphism_ok p) (hx p) (hy p) (hz p))
    (gaugeAutomorphism hg) ex ey ez h

end Yamabe.Index

end OAI
