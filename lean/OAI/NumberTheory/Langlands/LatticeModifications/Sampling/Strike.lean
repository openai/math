module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Quill
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Foot
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ShortMist

/-! # The chord goals of the projection -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

open UFrame Filter
open scoped Ultra
open MulOpposite _root_.Topology

variable {i : Fin d}
open Shape Scene

variable {c : Alto B i} {δ} {x : Touch ct c δ}
    {V : Finset c.K.Places} {J : Fount F}
    {Γ : CFF.Frame F.K V J.A} {e : ℝ}

open Touch Nozzle

structure Strike (x : Touch ct c δ) (J : Fount F) (Γ : CFF.Frame F.K V J.A) : Prop where
  sub : c.L ⊆ V
  ctr : c.color sub J Γ ≫ (F.eval J.z).bar = x.loc ≫ F.osc.intoPool
  head : x.Head

namespace Strike
variable (s : Strike x J Γ)
include s

abbrev hue := F.evalReg c.K Γ s.sub

lemma eval (a) : J.ev (s.hue a) = x.locval a := ConcreteCategory.congr_hom s.ctr a

lemma tame (a) : Tame F (s.hue a) := Tame.reg _ _ _

def chordAim : Aim c.a.coords J where
  point := (x.lift ≫ F.osc.intoPool).hom
  goal
    | none => algebraMap F.K _ (x.val c.a.clock)
    | some (.inl j) => algebraMap F.K _ (x.chord ⟨j,by omega⟩) * s.hue c.foot
    | some (.inr j) =>
      let a := c.a.extra j
      algebraMap F.K _ (x.val a - x.locval (c.g a)) + s.hue (c.g a)
  center := by
    rintro (_|(j|j))
    · exact (J.ev.commutes _).symm
    · rw [map_mul,AlgHom.commutes,s.eval,chord]
      exact (div_mul_cancel₀ _ s.head.1).symm
    dsimp only
    rw [map_add,AlgHom.commutes,s.eval]
    exact (sub_add_cancel _ _).symm
  tame := by
    rintro (_|(j|j))
    · exact .const _
    · exact (Tame.const _).mul (s.tame _)
    · exact (Tame.const _).add (s.tame _)


variable {J' : Fount F}

lemma pull (f : J.Cover J') : Strike x J' (Γ.pull f.map) := by
  refine ⟨s.sub,?_,s.head⟩
  ext a
  change J'.ev (F.evalReg _ _ _ a) = _
  rw [F.evalReg_pull]
  exact (f.center _).trans (s.eval _)

end Strike

/-- Chord timing. -/
structure Chiming (x : Touch ct c δ) (s : Strike x J Γ)
    (y : c.a.A ⟶ J.Q.pool) (r : ℝ) : Prop where
  lift : y ≫ (F.eval J.z).bar = x.lift ≫ F.osc.intoPool
  time : y c.a.clock = algebraMap F.K J.B ct.t
  front (j) : j < i →
    y (c.a.wire.val j) = algebraMap F.K J.B (x.chord j) * s.hue c.foot
  close (a) : a ∈ c.ink →
    J.Q.pn (y a - s.hue (c.g a)) ≤ Real.exp (-r)

def Strike.Chimes (s : Strike x J Γ) (r : ℝ) : Prop :=
  ∃ (J' : Fount F) (f : J.Cover J') (y : _), Chiming x (s.pull f) y r

lemma Strike.chimes (s : Strike x J Γ) {r : ℝ} {J' : Fount F} (f : J.Cover J')
    {y} (hit : s.chordAim.Hit f y)
    (close : ∀ a ∈ c.ink, ‖y a - f.move (s.hue (c.g a))‖ ≤ Real.exp (-r)) :
    s.Chimes r := by
  refine ⟨_,f,CommAlgCat.ofHom y,?_,?_,?_,?_⟩
  · ext; exact hit.1 _
  · refine (hit.2 none).trans ?_
    change f.move (algebraMap _ _ (x.val _)) = _
    rw [Touch.val,x.time,AlgHom.commutes]
  · intro j l
    refine (hit.2 (some (.inl ⟨j,l⟩))).trans ?_
    change f.move (algebraMap _ _ (x.chord j) * s.hue c.foot) = _
    rw [map_mul,AlgHom.commutes,hue,hue,F.evalReg_pull]
  intro a ha
  rw [hue,F.evalReg_pull]
  exact close _ ha

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
