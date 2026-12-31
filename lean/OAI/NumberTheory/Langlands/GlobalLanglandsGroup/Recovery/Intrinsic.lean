module

public import OAI.NumberTheory.Langlands.Genuine
public import OAI.NumberTheory.Langlands.MotionArc.Arc
public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardDefs
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.X
public import OAI.NumberTheory.Langlands.RankOne
public import OAI.NumberTheory.Langlands.UCusp.Satake
public import OAI.NumberTheory.Langlands.LocalWeil.LocalMap
public import OAI.NumberTheory.Langlands.ArchClosure

/-! Recovery of labels, Picard map, complex orientation and transport.

Labels intrinsically characterized by cofinite Frobenius sets. Then restrictions of
labels over ℚ(i) characterize even the *individual elements* of the complex Weil subgroup.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery

open Langlands

open _root_.NumberField

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

section Labels

variable [HasCoeff K] [HasPicard K]

open _root_.Filter

structure Labels : Prop where
  labels {n : ℕ} [NeZero n] (π : UCusp F n) (X : URep.Class (ZF K ι)) :
    xRep K ι π = X ↔ ∀ᶠ v in cofinite, ∀ f ∈ frobs K ι v, X.roots f = π.satake v
  picard_iff (z : ZF K ι) (a : IdeleClass F) :
    picard K ι z = a ↔
      ∀ (η : HeckeChar F) (h : η.IsUnitary),
        (xRep K ι (UCusp.ofChar η h)).char z = η a

end Labels

open Langlands.LocalWeil

variable (v : InfinitePlace ℚ)

variable {K v} in
def embedding (P : Prolong K (.id ℚ) v) : AlgClosure ℚ →+* ℂ :=
  (archAlgEquiv v.Comp).toRingHom.comp P.loc.bar

/-- Coordinate for the infinite place given by β. -/
def Orients (β : AlgClosure ℚ →+* ℂ)
    (w : InfinitePlace F) (e : w.Comp →+* ℂ) : Prop :=
  Isometry e ∧ ∀ x : F, e (algebraMap F _ x) = β (ι.emb ι.finite x)

/-- K° ambiguity (literally identity component; no implicit time). -/
def IsNeutral (z : ZF K ι) : Prop :=
  z.1 = 1 ∧ (z.2 : K) ∈ Subgroup.connectedComponentOfOne K

/-- Recovery at infinity using F (take ℚ(i)). -/
structure ArchRecovery [HasCoeff K] [FullLocal K] : Prop where
  markings (β : AlgClosure ℚ →+* ℂ) :
    ∃ P : Prolong K (.id ℚ) v, embedding P = β
  orients (β : AlgClosure ℚ →+* ℂ) :
    ∃ w e, Orients ι β w e
  complex
    (P : Prolong K (.id ℚ) v) (w : InfinitePlace F) (e : w.Comp →+* ℂ)
    (he : Orients ι (embedding P) w e) (z : ℂˣ) (x : ZF K (.id ℚ)) :
    P.locInf (ofComplex _ z) = x ↔
      x ∈ P.D ∧ ZF.gal K (.id ℚ) x = 1 ∧
      ∃ (y : ZF K ι) (a : w.Compˣ),
        ZF.subtype K ι y = ZF.subtype K (.id ℚ) x ∧
        e a = z ∧
        ∀ (η : HeckeChar F) (h : η.IsUnitary),
          (xRep K ι (UCusp.ofChar η h)).char y = (η.localComponent w a)⁻¹
  inner
    (P : Prolong K (.id ℚ) v) (f : LocalWeil v.Comp →* ZF K (.id ℚ))
    (hD : ∀ x, f x ∈ P.D)
    (hg : ∀ x, ZF.gal K (.id ℚ) (f x) = P.loc.galMap (toGalois _ x))
    (hz : ∀ z, f (ofComplex _ z) = P.locInf (ofComplex _ z)) :
    ∃ c, IsNeutral K (.id ℚ) (P.locInf c) ∧ ∀ x, f x = P.locInf (c * x * c⁻¹)

variable {E : Type} [Field E] [NumberField E] (ι' : ClosureHom ℚ E)

variable {K ι ι'} in
/-- Up to K° conjugacy `target` restricts to the map `source` along `a`. Moreover,
this restriction is the full pullback. -/
def Restricts (a : MotionArc K ι ι') {S T : Type}
    (target : T → ZF K ι) (source : S → ZF K ι') (f : S → T) : Prop :=
  (∃ z, IsNeutral K ι z ∧ ∀ s, target (f s) = z * a.map (source s) * z⁻¹) ∧
  (∀ t, t ∈ Set.range f ↔ target t ∈ Set.range a.map)

variable [FullLocal K] [FullLocalBasic K] [GenuineWeil K]

/-- Change of field and of marking, for the motion arc `a`.
All closure squares, up to K° exactly as in pres:main. -/
structure Transports (a : MotionArc K ι ι') : Prop where
  square (v : Place F) (w : Place E) (P : Prolong K ι v) (Q : Prolong K ι' w) :
    (∃ g : ClosureHom v.Comp w.Comp, Continuous g.base ∧
      g.comp P.loc = Q.loc.comp a.f) ↔
    ∀ x, P.pt.abv (GalCompact.gal K a.k x) = Q.pt.abv x
  finite (v : FinPlace F) (w : FinPlace E) (P : Prolong K ι v) (Q : Prolong K ι' w)
    (g : ClosureHom v.Comp w.Comp) (hc : Continuous g.base)
    (hs : g.comp P.loc = Q.loc.comp a.f) :
    Restricts a P.genuineLocFin Q.genuineLocFin
      ((LocalWeil.map g hc).prodMap (.id SU2))
  infinite (v : InfinitePlace F) (w : InfinitePlace E) (P : Prolong K ι v) (Q : Prolong K ι' w)
    (g : ClosureHom v.Comp w.Comp) (hc : Continuous g.base)
    (hs : g.comp P.loc = Q.loc.comp a.f) :
    Restricts a P.locInf Q.locInf
      (LocalWeil.map g hc)
  range_infinite (v : InfinitePlace F) (w : InfinitePlace E)
    (g : ClosureHom v.Comp w.Comp) (hc : Continuous g.base) (x : LocalWeil v.Comp) :
    x ∈ Set.range (LocalWeil.map g hc) ↔ absDegree w.Comp = 1 ∨ toGalois _ x = 1

variable {K ι}

theorem same_mark_finite
    (h : Transports K ι ι (.id K ι))
    (v : FinPlace F) (P Q : Prolong K ι v) (hPQ : P.loc = Q.loc) :
    ∃ z, IsNeutral K ι z ∧ ∀ s, P.genuineLocFin s = z * Q.genuineLocFin s * z⁻¹ := by
  obtain ⟨z,hz,he⟩ := (h.finite v v P Q (.id _) continuous_id hPQ).1
  refine ⟨z,hz,fun s => ?_⟩
  simpa using he s

theorem same_mark_infinite
    (h : Transports K ι ι (.id K ι))
    (v : InfinitePlace F) (P Q : Prolong K ι v) (hPQ : P.loc = Q.loc) :
    ∃ z, IsNeutral K ι z ∧ ∀ s, P.locInf s = z * Q.locInf s * z⁻¹ := by
  obtain ⟨z,hz,he⟩ := (h.infinite v v P Q (.id _) continuous_id hPQ).1
  refine ⟨z,hz,fun s => ?_⟩
  simpa using he s

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Recovery
