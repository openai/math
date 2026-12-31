module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Hinge
public import OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Cabin
import OAI.NumberTheory.Langlands.AG.GD.Composition

/-! Crossing in the loft. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rotary
open AG Space uBranch
open scoped Stroke

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type}

variable {v : List (Step n E)} {t l m b : ℕ} {σ : E ≃ E} {u : List (Step n E)}
    {X : Space k} [Finite E]
    {f : X ⟶ marked p k σ (u++v)} {g : X ⟶ marked p k σ (roll σ u v)}

namespace Hinge

variable (h : Hinge t l m b f g)

variable [BM (Space k)] [Biv (Space k)] [JetOrientation p k n E] [JetOrientationLaws p k n E]
    [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
    [JetAcyclic p k n E]

def low : Cabin h.T (ear f) (march p k v) h.r.low where
  strong := march_strong ..
  endpt := h.ear_src
  post := h.baseLo
  pin := h.cross ≫ h.r.click
  pjet := rfl
  wire := h.cross_click
  src := rfl
  tgt := h.cross_tgt_lo

def high : Cabin h.S (ear f) (retreat p k v) h.r.high where
  strong := retreat_strong ..
  endpt := rfl
  post := h.baseHi
  pin := h.move ≫ h.cross
  pjet := rfl
  wire := h.move_cross
  src := rfl
  tgt := h.cross_tgt

omit [JetAcyclic p k n E] in
lemma bolt_high :
    h.r.tail.Copy (prod.lift prod.snd (prod.fst ≫ ear f)) h.high.gate h.high.ascent :=
  h.r.tail.copy h.high.spliced.pb

lemma bolt_low :
    h.r.head.Copy (prod.lift prod.snd (prod.fst ≫ ear f)) h.low.gate h.low.ascent :=
  h.r.head.copy h.low.spliced.pb

def shift : hut l f ⟶ hut m g :=
  h.bolt_low.pb.lift (h.high.gate ≫ h.r.click) h.high.step (by
    erw [Category.assoc,h.r.click_ends]; exact h.bolt_high.pb.w)

lemma shift_step : h.shift ≫ h.low.step = h.high.step := h.bolt_low.pb.lift_snd ..

lemma shift_gate : h.shift ≫ h.low.gate = h.high.gate ≫ h.r.click := h.bolt_low.pb.lift_fst ..

lemma gate_move :
    h.move ≫ h.T.front ≫ h.low.gate = (h.S.front ≫ h.high.gate) ≫ h.r.click := by
  refine Space.hom_ext fun _ y => ?_
  have lo := h.low.triangle (h.move.app y)
  have hi := h.high.triangle y
  have p := h.r.tick.comp _ _ hi.link
  erw [hi.comp] at p
  exact h.r.low.gd.cancel_right <| lo.comp.trans
    ((congrArg (fun z => z.app y) h.move_base).trans p)

lemma front_move :
    h.move ≫ h.T.front = h.S.front ≫ h.shift := by
  refine h.bolt_low.pb.hom_ext ?_ ?_
  · erw [Category.assoc,Category.assoc,h.shift_gate]
    exact h.gate_move
  · change _ ≫ h.low.step = _ ≫ h.low.step
    rw [Category.assoc, Category.assoc,h.shift_step,h.low.step_front,h.high.step_front]
    refine prod.hom_ext rfl ?_
    change h.move ≫ h.baseLo ≫ h.r.low.gd.src = h.baseHi ≫ h.r.high.gd.src
    rw [← Category.assoc,h.move_base]; rfl

omit [JetAcyclic p k n E] in
lemma high_split :
    (h.r.head ⨟ h.r.key).Copy (prod.lift prod.snd (prod.fst ≫ ear f)) h.high.gate h.high.ascent := by
  rw [Ratchet.turn]
  exact h.bolt_high

def go : Stroke (hut m g) (hut l f) :=
  h.r.key.base (h.bolt_low.split h.high_split h.shift_gate.symm h.shift_step)

lemma ascend : h.low.ascent ⨟ h.go = h.high.ascent :=
  h.bolt_low.split_next h.high_split _ h.shift_step
lemma front_copy : h.T.R.Copy h.go.f h.move h.S.R :=
  h.S.copied_R h.T _ _ _ h.front_move

def hop : Stroke h.T.Slope h.S.Slope :=
  h.go.base h.front_copy.pb.flip

lemma ascent_hop :
    (h.low.ascent ⨟ h.T.R) ⨟ h.hop = h.high.ascent ⨟ h.S.R := by
  rw [hop,Stroke.assoc,← h.front_copy.swap (h.go.copy h.front_copy.pb.flip),← Stroke.assoc,h.ascend]

lemma copy_hop : h.r.key.Copy h.baseLo h.baseHi h.hop := by
  refine Stroke.Copy.triangle h.r.tick (BAcyclic.base ?_ (pb.isPullback ..)) rfl
    ((h.r.key.copy _).trans (h.go.copy h.front_copy.pb.flip)) h.cross
    (fun x => h.low.triangle x) (fun y => h.high.triangle y)
  exact (JetAcyclic.acyclic (Nat.cast_pos.mp ((Nat.cast_pos.mpr h.r.pos).trans_le h.r.room.le))).src

end OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Hinge
