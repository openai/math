module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPole
public import OAI.NumberTheory.Langlands.LatticeModifications.Root
public import OAI.NumberTheory.Langlands.LatticeModifications.BoundedAction
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesSwing

/-!
# Rails

Sweep through a supported correspondence. A rail manages **one** leg
`T → chain`. The source-lattice jet action on `T` (over the chain action)
is part of the data. We stretch the rail to arena (`I`), label (`Y`)
and current (`W`) spaces. For a pair of rails these spaces will be the same.

A jet varying on the marker space carries the arena path to the label
path. Swinging `T` along that jet simultaneously moves us from the arena
to the label picture of the support.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Railway
open AG Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
  {a t l : ℕ} {w u v : List (Step n E)}

def range (a t : ℕ) := t - 2*a

variable (r : MarkRange w a t l)

omit [Finite E] in
include r in
lemma range_pos : 0 < range a t := by
  have := Nat.cast_le.mp r.path; unfold range; omega

omit [Finite E] in
include r in
lemma clearance : (range a t : ℕ∞) + a + a ≤ t := by
  have := Nat.cast_le.mp r.path; unfold range; norm_cast; omega

omit [Finite E] in
include r in
lemma reach : JetReaches (range a t) w := by
  have := Nat.cast_le.mp r.path; unfold JetReaches range; norm_cast; omega

variable (p k σ)

abbrev mover := chain.jetAction p k (reach r)

abbrev arenaPath : piece p k σ w a t l ⟶ chain p k w :=
  pieceProject .. ≫ returnLeg.path ..

abbrev markPath : piece p k σ w a t l ⟶ chain p k w :=
  pb.snd .. ≫ bounded.path ..

def arrow : piece p k σ w a t l ⟶ (mover p k r).gd.arr :=
  pb.lift (pole bounded.ι_mapsBounded (clearance r) ≫ isoJet.F _ _ _ _ 1 σ)
    (arenaPath ..) (by
      change _ ≫ isoJet.src .. = (pieceProject .. ≫ _) ≫ _
      erw [Category.assoc, isoJet.F_src,Category.assoc (pieceProject ..),
          returnLeg.src, pole_src_assoc]; rfl)

open isoJet in
lemma arrow_tgt :
    arrow p k σ r ≫ (mover p k r).gd.tgt = markPath .. := by
  refine Space.hom_ext fun A d => ZariskiSep.eq_of_locEq ((locally_seen d).mono ?_)
  rintro B φ ⟨x,b,e⟩
  rw [← Hom.naturality,← Hom.naturality]
  generalize (piece ..).map φ d = y at *
  have pj := pole_key bounded.ι_mapsBounded (clearance r) y x e.key
  change transport ((isoJet.F ..).app _) _ _ = y.val.2.val.val
  simp only [pj,F_ofGauge,transport_ofGauge]
  rw [← piece.result_eq]
  exact e.path.symm

variable {p k σ}
  {T I Y W : Space k} {beam : I ⟶ T} {tie : Y ⟶ T} {seat : W ⟶ I}
  {start : T ⟶ latSpace p k n E} {M : (isoJet.gd p k n E (range a t)).Action start}

variable (σ beam tie seat M) in
structure Rail where
  leg : T ⟶ chain p k w
  motion : M.Equivariant (mover p k r) (GD.refl _) leg
  arm : I ⟶ uAtlas p k σ w l
  cartA : IsPullback beam arm leg (returnLeg.path ..)
  stop : Y ⟶ bounded p k σ w a
  cartY : IsPullback tie stop leg (bounded.path ..)
  node : W ⟶ piece p k σ w a t l
  cartW : IsPullback seat node arm (pieceProject ..)

namespace Rail

variable {r} (R : Rail σ r beam tie seat M)

lemma cart : IsPullback (seat ≫ beam) R.node R.leg (arenaPath ..) :=
  R.cartW.paste_horiz R.cartA

def seek : W ⟶ T :=
  R.motion.onRelative.swing R.cart (arrow p k σ r) rfl

lemma swung : IsPullback R.seek R.node R.leg (markPath ..) := by
  rw [← arrow_tgt p k σ r]
  exact R.motion.onRelative.swingSquare ..

def read : W ⟶ Y :=
  R.cartY.lift R.seek (R.node ≫ pb.snd ..) R.swung.w

@[reassoc] lemma read_tie : R.read ≫ tie = R.seek := R.cartY.lift_fst ..

lemma read_cart : IsPullback R.read R.node R.stop (pb.snd ..) :=
  .of_right (by rw [read_tie]; exact R.swung) (R.cartY.lift_snd ..) R.cartY

variable {s : MarkRange u a t l} (S : Rail σ s beam tie seat M)

structure Linked : Prop where
  tgt : R.leg ≫ chain.tgt .. = S.leg ≫ chain.tgt ..
  clutch : R.arm ≫ returnLeg.clutch .. = S.arm ≫ returnLeg.clutch ..
  key : R.node ≫ tagKey .. = S.node ≫ tagKey ..




lemma src : R.leg ≫ chain.src .. = start := Space.hom_ext fun _ => R.motion.over

variable {R S} (z : R.Linked S)

namespace Linked

include z

lemma symm : S.Linked R := ⟨z.tgt.symm,z.clutch.symm,z.key.symm⟩

lemma base : R.arm ≫ returnLeg.base .. = S.arm ≫ returnLeg.base .. := by
  simpa using (z.clutch =≫ isoJet.src ..)

lemma origin : R.node ≫ uBranch.origin .. = S.node ≫ uBranch.origin .. := by
  unfold uBranch.origin
  rw [← Category.assoc,← R.cartW.w,Category.assoc,z.base,← Category.assoc,S.cartW.w]
  rfl

lemma read : R.read = S.read := by
  have : Mono (bounded.path p k σ w a) := by unfold bounded.path; infer_instance
  have := R.cartY.flip.mono_snd_of_mono
  rw [← cancel_mono tie,read_tie,read_tie]
  refine Space.hom_ext fun A x => M.act_congr (congrArg (isoJet.F ..).app ?_) rfl
  simp only [pole,axle, Space.comp_app _ (isoJet.reverse ..)]
  simp only [← Space.comp_app R.node, z.key, z.origin]
  rfl

end Linked
end Rail
end OAI.NumberTheory.Langlands.LatticeModifications.Railway
