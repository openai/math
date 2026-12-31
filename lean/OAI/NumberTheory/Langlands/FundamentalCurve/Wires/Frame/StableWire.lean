module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Stable
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wire

/-!
# Stable vectors on wires

In a good frame on wires with a meter stable under all motions,
stable vectors are realized on any individual wire and satisfy
an independent inner product rule directly at wire level.
This file gives the definitions and the relevant API as a proposition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame

open Shadow Forms CategoryTheory
open scoped Ac InnerProductSpace

variable {k : Type} [Field k] {G : Ground} {A : Arena G}
  {W : Wires A k} {P : Pool W.Live} {d : Model k P}
  [KAction W.scalar]
  (F : W.Frame d)

variable {F} in
/-- Placement of endomorphisms. -/
def Sound.place (h : F.Sound) (w : P.Word) : W.End w.obj →ₐ[k] d.R where
  __ := (h.putHom w).comp KEnd.hom.toRingHom
  commutes' a := h.scalar w a

variable {F} in
lemma Sound.place_apply (h : F.Sound) (w : P.Word) (x : W.End w.obj) :
    h.place w x = F.put w (KEnd.hom x) := rfl

variable [Points k] (m : Meter k d.R)

open Classical in
/-- Stable vector on one positive-size wire. -/
def vWire (X : W.C) {R : CommAlgCat.{0} k} (ρ : R →ₐ[k] W.End X) :
    Phi R →+ m.St d :=
  if h : F.Sound then
    if hX : 0 < W.size X then
      if hi : ∃ i, P.wire i = ⟨X, hX⟩ then
        m.v d ((h.place (P.single _ _ hi.choose_spec)).comp ρ)
      else 0
    else 0
  else 0

variable [KTensor W.scalar]

/-- API for stable wire vectors. -/
structure WireStable : Prop where
  dense : Dense {v : m.St d | ∃ (X : W.C) (_ : 0 < W.size X)
    (R : CommAlgCat.{0} k) (ρ : R →ₐ[k] W.End X),
    (W.meter X).Rational ρ ∧ v ∈ Set.range (F.vWire m X ρ)}
  place (h : F.Sound) (w : P.Word) {R : CommAlgCat.{0} k}
      {ρ : R →ₐ[k] W.End w.obj} (hr : (W.meter w.obj).Rational ρ) (p : Phi R) :
    m.v d ((h.place w).comp ρ) p = F.vWire m w.obj ρ p
  comp {X} (hX : 0 < W.size X)
      {R S : CommAlgCat.{0} k} {ρ : R →ₐ[k] W.End X} (hr : (W.meter X).Rational ρ)
      (f : S ⟶ R) (p : Phi S) :
    F.vWire m X (ρ.comp f.hom) p = F.vWire m X ρ (Phi.map f p)
  turn {X} (hX : 0 < W.size X)
      {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] W.End X} (hr : (W.meter X).Rational ρ)
      (p : Phi R) :
    F.vWire m X ρ (Phi.i p) = Complex.I • F.vWire m X ρ p
  bound {X} (hX : 0 < W.size X)
      {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] W.End X} (hr : (W.meter X).Rational ρ)
      (p : Phi R) :
    ‖F.vWire m X ρ p‖ ^ 2 ≤ (W.meter X).q ρ p
  left {X Y} (hX : 0 < W.size X) (hY : 0 < W.size Y)
      {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] W.End X} (hr : (W.meter X).Rational ρ)
      (p : Phi R) :
    F.vWire m _ ((KEnd.left _ X Y).comp ρ) p = F.vWire m X ρ p
  right {X Y} (hX : 0 < W.size X) (hY : 0 < W.size Y)
      {S : CommAlgCat.{0} k} {σ : S →ₐ[k] W.End Y} (hs : (W.meter Y).Rational σ)
      (p : Phi S) :
    F.vWire m _ ((KEnd.right _ X Y).comp σ) p = F.vWire m Y σ p
  conj {X Y} (hX : 0 < W.size X) (e : IsoA X Y) (he : W.rat e.hom)
      {R : CommAlgCat.{0} k} {ρ : R →ₐ[k] W.End X} (hr : (W.meter X).Rational ρ)
      (p : Phi R) :
    F.vWire m Y ((KEnd.conj _ e).toAlgHom.comp ρ) p = F.vWire m X ρ p
  inner {X Y} (hX : 0 < W.size X) (hY : 0 < W.size Y)
      {R S T : CommAlgCat.{0} k}
      {ρ : R →ₐ[k] W.End X} {σ : S →ₐ[k] W.End Y}
      {τ : T →ₐ[k] W.End (X ⊗ₒ Y)}
      (hr : (W.meter X).Rational ρ) (hs : (W.meter Y).Rational σ)
      (ht : (W.meter (X ⊗ₒ Y)).Rational τ)
      (f : R ⟶ T) (g : S ⟶ T)
      (hf : ∀ x, τ (f x) = KEnd.left _ X Y (ρ x))
      (hg : ∀ y, τ (g y) = KEnd.right _ X Y (σ y))
      (p : Phi R) (p' : Phi S) :
    (⟪F.vWire m X ρ p, F.vWire m Y σ p'⟫_ℂ).re =
      ((W.meter _).q τ).bil (Phi.map f p) (Phi.map g p')
