module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.Recovers
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery.Restriction
public import OAI.NumberTheory.Langlands.GField.Qi

/-! Tests for reading the rational identifications, and their use up to arbitrary
finite extension. Given a marking in the absolute stabilizer, choose `f`
fitting the test; `Read` gives the local parameter map over any field
by restricting `f`, up to inner automorphism.

These tests do not mention the local maps. Use after recovering prolongations,
cusp labels and Frobenius sets intrinsically (`Labels`, `abv_unique`). The
detector test is designed so it doesn't require knowing the time-section. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery

open Langlands

open _root_.NumberField

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

open _root_.Filter Langlands.LocalWeil

variable {K}

def deligneSet (S : Set (RZ K)) : Set (RZ K) :=
  {z | z ∈ S ∧ z.1 = 1 ∧ ZF.gal K (.id ℚ) z = 1}

structure Detector (v : FinPlace ℚ) (S : Set (RZ K)) (X : URep.Class (RZ K)) : Prop where
  simple : X.Simple
  dim : X.dim = 2
  sees : ∃ z ∈ deligneSet S, X.ρ z ≠ 1
  trace : ∃ D : TraceData, D.Good X.dim ∧
    (∀ᶠ w : FinPlace ℚ in cofinite, ∀ f ∈ frobs K (.id ℚ) w, D.b (w.p, 1) = X.char f) ∧
    D.b (v.p, 1) = (v.q : ℂ) ^ (-(1:ℂ)/2)

structure FiniteGuess (v : FinPlace ℚ) (S : Set (RZ K)) (l : ClosureHom ℚ v.Comp)
    (f : LocalWeil v.Comp × SU2 →ₜ* RZ K) : Prop where
  injective : Function.Injective f
  range : ∀ x, f x ∈ S
  galois : ∀ x, ZF.gal K (.id ℚ) (f x) = l.galMap (toGalois _ x.1)
  kernel : ∀ X, Detector v S X → ∀ w, X.ρ (f (w,1)) = 1
  deligne : Set.range (fun u => f (1,u)) = deligneSet S

def qi : ClosureHom ℚ GField.qi := .of (algebraMap ℚ _)

variable [HasCoeff K]

structure ArchGuess (v : InfinitePlace ℚ) (S : Set (RZ K)) (l : ClosureHom ℚ v.Comp)
    (f : LocalWeil v.Comp →ₜ* RZ K) : Prop where
  range : ∀ x, f x ∈ S
  galois : ∀ x, ZF.gal K (.id ℚ) (f x) = l.galMap (toGalois _ x)
  eval (w : InfinitePlace GField.qi) (e : w.Comp →+* ℂ)
    (he : Orients qi ((archAlgEquiv v.Comp).toRingHom.comp l.bar) w e)
    (z : ℂˣ) :
    ∃ (y : ZF K qi) (a : w.Compˣ),
      ZF.subtype K qi y = ZF.subtype K (.id ℚ) (f (ofComplex _ z)) ∧
      e a = z ∧ ∀ (η : HeckeChar GField.qi) (h : η.IsUnitary),
        (xRep K qi (UCusp.ofChar η h)).char y = (η.localComponent w a)⁻¹

variable [FullLocal K] [FullLocalBasic K] [GenuineWeil K] (K)

structure Guesses : Prop where
  detector {v : FinPlace ℚ} (P : Prolong K (.id ℚ) v) (X : URep.Class (RZ K)) :
    Detector v P.D X ↔ Marks P X
  finite {v : FinPlace ℚ} (P : Prolong K (.id ℚ) v) :
    FiniteGuess v P.D P.loc P.genuineLocFin
  infinite {v : InfinitePlace ℚ} (P : Prolong K (.id ℚ) v) :
    ArchGuess v P.D P.loc P.locInf

structure Read : Prop extends Restriction K ι where
  read_finite (v : FinPlace ℚ) (P : Prolong K (.id ℚ) v) (w : FinPlace F) (Q : Prolong K ι w)
    (he : P.pt = Q.pt) (g : ClosureHom v.Comp w.Comp) (hc : Continuous g.base)
    (hs : g.comp P.loc = Q.loc.comp ι) (f) (hf : FiniteGuess v P.D P.loc f) :
    ∃ c, ∀ x u,
      ZF.subtype K ι (Q.genuineLocFin (x, u)) =
      ZF.subtype K (.id ℚ) (f (LocalWeil.map g hc x, c * u * c⁻¹))
  read_infinite (v : InfinitePlace ℚ) (P : Prolong K (.id ℚ) v)
    (w : InfinitePlace F) (Q : Prolong K ι w)
    (he : P.pt = Q.pt) (g : ClosureHom v.Comp w.Comp) (hc : Continuous g.base)
    (hs : g.comp P.loc = Q.loc.comp ι) (f) (hf : ArchGuess v P.D P.loc f) :
    ∃ c, ∀ x, ZF.subtype K ι (Q.locInf x) =
      ZF.subtype K (.id ℚ) (f (LocalWeil.map g hc (c * x * c⁻¹)))

structure Recovered [HasPicard K] : Prop where
  abv (x : PlacePt K) (a : AbsoluteValue (AlgClosure ℚ) ℝ) :
    x.abv = a ↔
      (∃ v : Place ℚ, ∀ r, a (algebraMap ℚ _ r) = v.abv r) ∧
      ∀ z ∈ x.D, ∀ r, a (TimeGroup.gal K z r) = a r
  labels {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) : Labels K ι
  traces (X : URep.Class (RZ K)) : X.Simple → Moving X → ∃ D, Recovers X D
  finite {v : FinPlace ℚ} (P : Prolong K (.id ℚ) v) : FiniteRecovery P
  arch (v : InfinitePlace ℚ) : ArchRecovery K qi v
  transports {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)
      {E : Type} [Field E] [NumberField E] (ι' : ClosureHom ℚ E)
      (a : MotionArc K ι ι') : Transports K ι ι' a
  guesses : Guesses K
  read {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) : Read K ι

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery
