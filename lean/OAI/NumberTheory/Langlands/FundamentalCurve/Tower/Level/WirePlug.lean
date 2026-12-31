module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelSt
public import OAI.NumberTheory.Langlands.LScalar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Echo
import OAI.NumberTheory.Langlands.BaseBasic
import OAI.NumberTheory.Langlands.LWireBasic
import OAI.NumberTheory.Langlands.ArrowBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Horizontal signal on a wire

The evaluation goes to wire endomorphisms, preserving rationality and height.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Forms _root_.CategoryTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
  (L : T.Level) {X Y : B.R.NG} {A : CommAlgCat.{0} B.k}

abbrev plugAlg (X : B.R.NG) := (L.wire X).End L.scalarHom

lemma wire_rank_size (X : B.R.NG) : (L.wire X).rank = L.wires.size X := by
  rw [L.wire_rank]
  exact (B.R.rkNG_aid X).symm

variable [L.CoreScores]

/-- The arrow lift, as algebra homomorphism. -/
def plug (X : B.R.NG) : L.plugAlg X →ₐ[B.k] L.wires.End X where
  toFun x := KEnd.hom.symm (L.liftArrow (KEnd.hom x))
  map_add' x y := by rw [map_add, liftArrow_add, map_add]
  map_zero' := by rw [map_zero, liftArrow_zero, map_zero]
  map_one' := by
    apply KEnd.ext
    rw [RingEquiv.apply_symm_apply, map_one]
    exact L.liftArrow_aid X
  map_mul' x y := by
    apply KEnd.ext
    simp only [RingEquiv.apply_symm_apply, KEnd.hom_mul]
    exact L.liftArrow_seq _ _
  commutes' a := by
    apply KEnd.ext
    rw [RingEquiv.apply_symm_apply]
    change L.liftArrow (L.H.genericScalar L.scalarHom a (L.wire X).gen) = _
    rw [← Bundle.map_genericScalar]
    exact L.liftArrow_scalar X a

lemma plug_hom (a : L.plugAlg X) :
    KEnd.hom (L.plug X a) = L.liftArrow (KEnd.hom a) := rfl

lemma plug_injective (X : B.R.NG) : Function.Injective (L.plug X) := by
  intro x y e
  exact KEnd.ext (L.liftArrow_injective e)

lemma plug_rat (a : L.plugAlg X) :
    (L.wires.meter X).rat (L.plug X a) ↔ ((L.wire X).meter L.scalarHom).rat a :=
  (L.wireRat_liftArrow _).trans (Bundle.meter_rat a).symm

lemma plug_range {a : L.wires.End X} (ha : (L.wires.meter X).rat a) :
    ∃ y, L.plug X y = a := by
  obtain ⟨y, -, hy⟩ := ha
  exact ⟨KEnd.hom.symm y, KEnd.ext hy⟩

lemma plug_height {a : L.plugAlg X} (ha : ((L.wire X).meter L.scalarHom).rat a) :
    (L.wires.meter X).height (L.plug X a) = ((L.wire X).meter L.scalarHom).height a := by
  let f := KEnd.hom a
  have h := (Bundle.meter_rat a).mp ha
  let G := B.R.nIncl
  let m := (L.horiz false).realize
  let Z := (L.wire X).domain (L.wire X) f
  rw [Bundle.meter_height, Wires.meter_height, h.form_pole_eq, wire_rank_size]
  congr 1
  change -B.R.deg ((G.bundle X).domain (G.bundle X) (m.arrow f)).obj = _
  erw [m.domain_arrow f h, (L.wire_neutral X).deg, zero_sub, neg_inj]
  change B.R.deg ((m.ciso X).hom.push (m.c.sub Z)).obj = _
  erw [B.R.deg_push_of_monic (m.ciso X).hom_monic,
    ← B.R.deg_iso (m.exactC.leftExact.objComp_isIso Z).iso, m.deg_eq]

lemma through_plug (X : B.R.NG) :
    ((L.wire X).meter L.scalarHom).Through (L.wires.meter X) 1 (L.plug X) where
  nonneg := zero_le_one
  one := map_one _
  mul _ _ := map_mul _ _ _
  rat ha := (L.plug_rat _).mpr ha
  bound := ⟨0, fun a ha => by rw [L.plug_height ha, one_mul, sub_self, abs_zero]⟩

lemma plug_lift (ρ : A →ₐ[B.k] L.wires.End X) (hr : (L.wires.meter X).Rational ρ) :
    ∃ σ : A →ₐ[B.k] L.plugAlg X, (L.plug X).comp σ = ρ := by
  choose g hg using (fun x => L.plug_range (hr x))
  let σ : A →ₐ[B.k] L.plugAlg X := {
    toFun := g
    map_one' := L.plug_injective X (by simp [hg])
    map_zero' := L.plug_injective X (by simp [hg])
    map_add' := fun _ _ => L.plug_injective X (by simp [hg])
    map_mul' := fun _ _ => L.plug_injective X (by simp [hg])
    commutes' := fun _ => L.plug_injective X (by simp [hg]) }
  exact ⟨σ, AlgHom.ext hg⟩

/-- A signal on a wire. -/
structure Port (A : CommAlgCat.{0} B.k) where
  wire : B.R.NG
  input : A →ₐ[B.k] L.plugAlg wire

namespace Port

variable {L} (p : L.Port A)

@[implicit_reducible] def signal : Signal L.scalarHom A where
  carrier := L.wire p.wire
  act := p.input

def out : A →ₐ[B.k] L.wires.End p.wire := (L.plug _).comp p.input

lemma out_hom (a : A) : KEnd.hom (p.out a) = L.liftArrow (p.signal.hom a) := rfl

lemma out_rat (hp : p.signal.Good) : (L.wires.meter p.wire).Rational p.out :=
  fun a => (L.plug_rat _).mpr (hp.rat a)

omit [L.CoreScores] in
lemma out_pos (hp : p.signal.Good) : 0 < L.wires.size p.wire :=
  hp.pos.trans_eq (L.wire_rank_size _)

lemma good_of_out (hp : 0 < L.wires.size p.wire)
    (hr : (L.wires.meter p.wire).Rational p.out) : p.signal.Good where
  pos := hp.trans_eq (L.wire_rank_size _).symm
  rat a := (L.plug_rat _).mp (hr a)

def vector [Points B.k] : Phi A →+ L.St := L.frame.vWire L.opMeter p.wire p.out

lemma vectors [Points B.k] {ρ : A →ₐ[B.k] L.wires.End X}
    (hX : 0 < L.wires.size X) (hr : (L.wires.meter X).Rational ρ) :
    ∃ p : L.Port A, p.signal.Good ∧
      p.vector = L.frame.vWire L.opMeter X ρ ∧
      (L.wires.meter p.wire).q p.out = (L.wires.meter X).q ρ := by
  obtain ⟨σ,rfl⟩ := L.plug_lift ρ hr
  exact ⟨⟨X, σ⟩, good_of_out _ hX hr, rfl, rfl⟩

variable {C : CommAlgCat.{0} B.k} (q : L.Port C)

private abbrev joinWire := p.wire ⊗ₒ q.wire

private abbrev jointCarrier := (p.signal.tensor q.signal).carrier

private def jointIso :
    IsoA (jointCarrier p q).gen (L.wire (joinWire p q)).gen :=
  L.H.gen.iso (L.wireMul _ _)

/-- Joint signal on a tensor wire, given up to an exact match. -/
lemma joint :
    ∃ σ : Meter.pairRing A C →ₐ[B.k] L.plugAlg (p.wire ⊗ₒ q.wire),
      let t : L.Port _ := ⟨_, σ⟩
      ((p.signal.tensor q.signal).Good → t.signal.Good) ∧
      (p.signal.tensor q.signal).Matches t.signal (𝟙 _) ∧
      (∀ a, t.out (Meter.left A C a) = KEnd.left _ _ _ (p.out a)) ∧
      (∀ c, t.out (Meter.right A C c) = KEnd.right _ _ _ (q.out c)) := by
  let Y := L.wire (joinWire p q)
  let e := jointIso p q
  let x := p.signal.tensor q.signal
  let y := x.replace Y e
  have he : x.carrier.Rat Y e.hom := Bundle.rat_map _ _
    (L.H.obj.map (L.wireMul _ _).hom)
  refine ⟨y.act, (fun h => h.replace Y e he), x.replace_matches Y e he, ?_, ?_⟩
  · intro a
    apply KEnd.ext
    change L.liftArrow (e.inv ≫ₐ x.hom (Meter.left A C a) ≫ₐ e.hom) = _
    rw [Signal.hom_tensor_left]
    have h := L.liftArrow_tensor (p.signal.hom a) (aid (L.wire q.wire).gen)
    rw [liftArrow_aid] at h
    exact h
  · intro c
    apply KEnd.ext
    change L.liftArrow (e.inv ≫ₐ x.hom (Meter.right A C c) ≫ₐ e.hom) = _
    rw [Signal.hom_tensor_right]
    have h := L.liftArrow_tensor (aid (L.wire p.wire).gen) (q.signal.hom c)
    rw [liftArrow_aid] at h
    exact h
