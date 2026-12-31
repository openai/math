module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Echo
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Crossfade
import OAI.NumberTheory.Langlands.EquivBasic

/-!
# Flash on the flattened frame

Practical interface to construct turns in the through player on retelling.
Entrance is a viewer comparison to a chosen repeated-station reading
of song arrows ("matrix"), departure just a viewer comparison.
We do not require either comparison to be coherent between viewers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair
open scoped Ac

namespace Matinee

variable {C D N E K : Ac.{0}} {x : C} {y : D} {z : N}
    {a : Matinee x y} {b : Matinee y z} {U : AF C E} {W : AF N E}

lemma Visual.through {V : AF D E}
    (p : a.Visual U V) (q : b.Visual V W) :
    (a.seq b).Visual U W := by
  obtain ⟨i⟩ := p
  obtain ⟨j⟩ := q
  exact ⟨i.trans (j.pre _)⟩

/-- Bring an entering-frame comparison down from after flattening. -/
lemma descend (F : AF E K) (full : F.Full) (faith : F.Faithful)
    {V : AF D K} {X : E} (c : IsoA (U x) X) (k : IsoA (F X) (V y))
    (p : a.Displays (U.seq F) V ((F.iso c).trans k))
    (q : b.Visual V (W.seq F)) :
    ∃ (v : AF D E) (h : IsoA X (v y)),
      a.Displays U v (c.trans h) ∧ b.Visual v W ∧
      ∀ (f : Mor X X) (g : Mor y y),
        F.map f ≫ₐ k.hom = k.hom ≫ₐ V.map g → f ≫ₐ h.hom = h.hom ≫ₐ v.map g := by
  let v := b.play.seq W
  obtain ⟨i,hi⟩ := p
  obtain ⟨j : AI V (v.seq F)⟩ := q
  let r := full.preimageAI faith (P := U) (Q := a.play.seq v) (i.trans (j.pre _))
  have rt : F.map (r.app x).hom = (i.app x).hom ≫ₐ (j.app _).hom := full.map_preimage _
  let h := full.preimageIso faith (Y := v y) (k.trans (j.app y))
  have hk : F.map h.hom = k.hom ≫ₐ (j.app y).hom := full.map_preimage _
  refine ⟨v,h,⟨r,?_⟩,⟨AI.refl _⟩,fun f g square => ?_⟩
  · apply faith
    have n := j.natural a.atSeat.hom
    rw [AF.seq_map] at n
    rw [F.map_seq,rt,Mor.seq_assoc,← n,← Mor.seq_assoc,hi]
    simp only [IsoA.trans_hom,AF.iso_hom,F.map_seq,hk,Mor.seq_assoc]
  · apply faith
    have n := j.natural g
    rw [AF.seq_map] at n
    rw [F.map_seq,F.map_seq,hk,← Mor.seq_assoc,square,Mor.seq_assoc,n,Mor.seq_assoc]

end Matinee

open Recast Echo Crossfade Reel Pocket DG

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
    {H : Ac.{0}} [Abel H] [Tensor H] [Measured H] [TensorMeasured H]
    {T : Store.{0}} {W : Stock H T} (e : Echo U W) (r : T.Region)
    {C : DGCat.{0}} [Stable C] {K : BUP U (fun _ => C)}
    {x : Player (unit e.d (zone U r)) C.triCat.ac}
    {D : Ac.{0}} {middle : D} (m : Crossfade x K middle)

abbrev VinylMat (_U : UFrame I) {D : Ac.{0}} (W : Stock H T) (r : T.Region) (middle : D) :=
  Song W.stored r I → Mor middle middle

abbrev Disc (U : UFrame I) (B : Ac.{0}) [Abel B] [Measured B] :=
  (retell U B).seq (overlay U B)

abbrev onDisc (a : Eyeline x) := Disc U W.C (e.F a.wire)

/-- Viewer frame-compatible criterion. -/
def Vinyl (p : VinylMat U W r middle) (a : Eyeline x) : Prop :=
  ∃ (V : AF D (world (rerun U) W.C)) (k : IsoA (onDisc e r a) (V middle)),
    m.enter.Displays (a.view.seq (Disc U W.C)) V
      (((Disc U W.C).iso a.fb.naked).symm.trans k) ∧
    (∃ j : K.Gather (plan U (world U W.C)) (fun _ => a.view),
      m.leave.Visual V (j.get.seq (overlay U W.C))) ∧
    ∀ u, (plan (rerun U) W.C).map (onDisc e r a) (onDisc e r a)
      (fun ij => (spool W.stored r (a.wire.rep ij.1)).play (u ij.1 ij.2)) ≫ₐ k.hom =
        k.hom ≫ₐ V.map (p u)

lemma Vinyl.flash (p : VinylMat U W r middle) (a : Eyeline x)
    (b : T.Bank r) (ok : m.Sound (e.socket r) p)
    (v : Vinyl e r m p a) :
    ∃ t : Flash m.showtime e.cast a, t.Upright := by
  obtain ⟨V,k,hi,⟨j,hj⟩,hs⟩ := v
  have eqv := U.rankedFlat_isEquiv (fun _ => U) (fun _ _ => W.C)
  obtain ⟨V₀,k₀,g,h,desc⟩ := Matinee.descend
    (U := a.view.seq e.cast.loc) (overlay U W.C) eqv.full eqv.faithful
    (e.cast.loc.iso a.fb.naked).symm k hi hj
  refine m.yearly_flash e.cast a V₀ (e.socket r) p ok k₀ (e.surj r b _ _)
    g ⟨j,h⟩ fun u => desc _ _ ?_
  erw [e.stripe]
  exact hs u

lemma Vinyl.tunes [W.Sound] (p : VinylMat U W r middle) (b : T.Bank r)
    (ok : m.Sound (e.socket r) p) : m.showtime.TunesAll e.cast := by
  have := e.lengths
  exact m.tunes e.cast (e.socket r) p (e.seated r) b e.shapely ok

abbrev bounce (U : UFrame I) (B : Ac.{0}) [Abel B] [Measured B] :=
  (U.bindFst (fun _ => U)).ranked (fun _ => B)

omit [Serre.Available] in
private lemma agitate {C D : Ac.{0}} (f : AF C D) {X Y} (g : Mor X Y)
    {h : AF C D} (e : f = h) : HEq (f.map g) (h.map g) := by rw [e]

lemma disc_map (U : UFrame I) (B : Ac.{0}) [Abel B] [Measured B]
    {X Y : world U B} (g : Mor X Y) :
    (Disc U B).map g = (bounce U B).map g :=
  eq_of_heq (agitate _ g (retell_overlay U B))

def lid (U : UFrame I) (B : Ac.{0}) [Abel B] [Measured B] :
    AI (Disc U B) (bounce U B) where
  app _ := IsoA.refl _
  natural _ := by
    simp only [IsoA.refl_hom,disc_map]
    erw [Mor.seq_aid,Mor.aid_seq]

lemma disc_enter (a : Eyeline x) (V : AF D (world (rerun U) W.C))
    (k : IsoA (onDisc e r a) (V middle))
    (h : m.enter.Displays (a.view.seq (bounce U W.C)) V
      (((bounce U W.C).iso a.fb.naked).symm.trans k)) :
    m.enter.Displays (a.view.seq (Disc U W.C)) V
      (((Disc U W.C).iso a.fb.naked).symm.trans k) := by
  obtain ⟨i,h⟩ := h
  refine ⟨((lid U W.C).pre a.view).trans i,?_⟩
  change (aid _ ≫ₐ _) ≫ₐ _ = (Disc ..).map _ ≫ₐ _
  erw [Mor.aid_seq,disc_map]
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
