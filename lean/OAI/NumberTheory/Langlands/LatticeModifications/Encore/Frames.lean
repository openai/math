module
public import OAI.NumberTheory.Langlands.LatticeModifications.Encore.Anchor
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Anchor

/-!
# Anchors through W and Wb

The camera lens looks at W with a frame and therefore at Wb
with an induced frame. Hence frames for these acted on by
the two actors of a Pack; we hear the comparison on W and Wb
at all live packets, in these frames. Cf. `Note.ring` for battery.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Encore

open DG Filter Supply Pair.Illum
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law]
    {f : Starlight} {U : UFrame I} {F : Face} {m : f.records I}
    {O : Objective (f.years I) U F m} {e : Spool f U} {g : Focus O}
    (k : Camera e g)

/-- Credible camera. -/
abbrev Credible := Heard k.showpiece k.cue

variable {a b : f.A U} (w : Pack (sign e g) a b)

abbrev Waver := Vibrates k.showpiece k.cue w

variable (r : Pair.Illum.Lens g) (p : O.Token) (l : O.fol.roll.live O.root p)

lemma frame (z) : (k.read r p l z).inv =
    overtone (k.cue.mod p) e.q (r.cells p l).read.inv z := by
  unfold overtone ActionA.ModData.aug
  rw [← Mor.seq_assoc]
  rfl

variable {r p l}

private lemma reaches (h : Credible k) (r : Pair.Illum.Lens g) (p) (l) :
    let d := (f.see U).map (r.cells p l).ι
    Active.Piece d ∧
      (r.cells p l).read.inv ≫ₐ d = (sign e g).row O.root p l := by
  obtain ⟨t,ht⟩ := h.row_piece O.root p l
  erw [sign_row] at ht
  dsimp only
  erw [← (r.cells p l).via,sign_row]
  exact ⟨⟨t ≫ₐ (r.cells p l).read.inv,by erw [Mor.seq_assoc,raₐ% ht,IsoA.hom_inv]⟩,
    IsoA.inv_hom_seq ..⟩

variable {k w}
    (h : Credible k)
    {u : O.fol.room.Region → Tie k.showpiece a b} (v : Waver k w u)

include h v

lemma hear :
    ∀ᶠ i in O.fol.room.tails, ∀ (r : Pair.Illum.Lens g) p l,
      Note (k.cue.mod p) e.q e.A (r.cells p l).read.inv (w i).hom (u i O.seed).hom := by
  refine (v.seed O.root).mono fun i d r p l => ?_
  obtain ⟨s,m⟩ := reaches k h r p l
  refine Note.smaller h.plays.good.active s (Active.Commute.passive_left ..) ?_
  erw [m]
  exact d p l

lemma hear_world (z) :
    ∀ᶠ i in O.fol.room.tails, ∀ (r : Pair.Illum.Lens g) p l,
      Note (k.cue.mod p) e.q e.A (k.read r p l z).inv (w i).hom
        (u i (k.world z)).hom := by
  refine (v.actor h O.root z).mono fun i d r p l => ?_
  obtain ⟨s,m⟩ := reaches k h r p l
  erw [frame]
  refine Note.smaller_after h.plays.good.active s (Active.Commute.passive_left ..) ?_
  erw [m]
  exact d p l

end OAI.NumberTheory.Langlands.LatticeModifications.Encore
