module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Physics
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Fold
import OAI.NumberTheory.Langlands.DustStack
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Voice
import OAI.NumberTheory.Langlands.StringDiagramTactic

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Dust Supply Finset
open scoped Ac

namespace PhysicsProof

variable {N : Ac.{0}} [Tensor N] {F : Badges} {c : Cost N} {w : Weave N Badge}
variable (h : Easel.Installation F c w)

def twist (w : Weave N Badge) (d : Cell Badge) :=
  w.retain d ≫ₐ (tBraid ..).hom

include h

lemma compat {a b d : Cell Badge} (j : Join a b d) (m : d.Fits F) :
    w.mult a b d ≫ₐ w.retain d = w.retain a ⊗ₐ w.retain b ≫ₐ w.mul a b d := by
  rw [Weave.retain,h.valid.compat j m,Bits.top_res j.2.left,Bits.top_res j.2.right]
  rfl

lemma iso (B : Badges) (s : B ⊆ F) :
    (w.retain ⟨B,∅⟩).IsIso := by
  have : Subsingleton (Bits (∅ : Finset Badges)) :=
    ⟨fun x y => Subtype.ext ((subset_empty.mp x.sub).trans (subset_empty.mp y.sub).symm)⟩
  apply Mor.IsIso.seq
  · exact ⟨w.retract _, h.valid.split ⟨s,empty_subset _,by simp⟩, h.valid.plain s⟩
  · exact (bipro.singleton _ (Bits.top ∅)).hom_isIso

def unitIso (_h : Easel.Installation F c w) : IsoA (w.car ∅) (tUnit N) :=
  _h.valid.rotor.strong.unit_iso.iso.symm
lemma unplug {G : Finset Badges} (s : G ⊆ F.powerset) :
    w.r.book.mul G ∅ G =
      w.car G ◁ₐ (unitIso h).hom ≫ₐ (tRUnit _).hom := by
  apply ((tLeft (w.car G)).map_isIso (unitIso h).inv_isIso).cancel_left.mp
  change _ ◁ₐ w.r.book.unit ≫ₐ _ = _ ◁ₐ (unitIso h).inv ≫ₐ _
  rw [h.valid.rotor.strong.runit s, ←Mor.seq_assoc, ←wl_seq, IsoA.inv_hom,tMap_aid,Mor.aid_seq]

lemma beam {a b d : Cell Badge}
    (j : Join a b d) (p : b.G = ∅) (v : d.Fits F) :
    ∃ x y, Fold (w.mult a b d) (w.b.mul a.A b.A d.A) x y (twist w d) ∧
      c.loss x = c.loss (w.retain a) := by
  obtain ⟨A,G⟩ := a; obtain ⟨B,H⟩ := b; obtain ⟨D,J⟩ := d
  change H = ∅ at p; subst H
  have e := j.dust.eq
  change G ∪ ∅ = J at e
  rw [union_empty] at e; subst J
  let i := (iso h B (j.base.right.trans v.sub)).iso
  refine ⟨twist w _,i.trans (((IsoA.refl _).tensor (unitIso h)).trans (tRUnit _)),?_,?_⟩
  · unfold Fold twist
    rw [←Mor.seq_assoc,compat h j v,Mill.mul]
    erw [unplug h v.grains]
    dsimp only [i,tInterchange,IsoA.trans,IsoA.tensor,IsoA.refl,IsoA.symm,Mor.IsIso.iso]
    strings
  · rw [twist,Cost.loss,Cost.loss,h.workshop.cost_post _ (tBraid ..).hom_isIso]

open Vacuum Insert

lemma plain {d : Cell Badge} (p : d.G = ∅) (s : d.A ⊆ F) :
    c.rank (w.v d) = c.rank (w.b.v d.A) ∧ c.cost (w.retain d) = c.rank (w.b.v d.A) := by
  have i : (w.retain d).IsIso := by
    cases d; cases p; exact iso h _ s
  have m := h.workshop.toMeter
  have a := m.rank_iso i.iso
  rw [Mill.term,m.rank_tensor,h.light _ (p ▸ empty_subset _),mul_one] at a
  exact ⟨a,(m.split_mono i.iso.hom_inv).trans a⟩

lemma lower {a b d : Cell Badge} (p : a.G = ∅) {loss : ℝ}
    (j : Join a b d) (v : d.Fits F)
    (g : ∀ v : Spigot (w.v b), v.Rotor c.rank → c.loss (w.gate a.A b v) ≤ loss) :
    c.rank (w.b.v a.A) - loss ≤ c.cost (w.retain d) := by
  obtain ⟨u,r⟩ := h.workshop.supply (w.v b)
  let t := one (w.mul a b d) (u.val ≫ₐ w.retain b ▷ₐ _)
  have e : w.retain a ▷ₐ _ ≫ₐ t =
      one (w.mult a b d) u.val ≫ₐ w.retain d ▷ₐ _ := by
    rw [one_post, compat h j v]
    unfold t one
    strings
  have m := h.workshop.toMeter
  have z := m.cost_seq (w.retain a ▷ₐ _) t
  rw [e,m.cost_wr,r.rank,mul_one,(plain h p (j.base.left.trans v.sub)).2] at z
  have y := z.trans (m.cost_seq_r _ _)
  rw [m.cost_wr,r.rank,mul_one] at y
  have l : c.loss t = c.loss (w.gate a.A b u) := by
    rw [Weave.gate, j.base.eq]
    exact loss_speaker m (h.light _ (j.dust.left.trans v.grains)) (w.b.mul a.A b.A d.A)
      (h.valid.rotor.strong.mul_iso j.dust v.grains).iso u.val _
  rw [l] at y
  exact (sub_le_sub_left (g u r) _).trans y

end PhysicsProof

open PhysicsProof in
public theorem Physics.proved : Physics where
  plain h _ p v := PhysicsProof.plain h p v.sub
  lower h _ _ _ _ j v g := PhysicsProof.lower h (by rfl) j v g
  single h _ _ _ _ _ j p v s := by
    obtain ⟨x,y,f,b⟩ := beam h j p v
    rw [← b]
    exact Fold.single h.workshop.toMeter (h.light _ v.grains) f s
  row h _ _ _ _ _ _ _ _ j p v s := by
    choose x y f b using fun i => beam h (j i) (p i) v
    simp only [←b]
    exact Fold.rowwise h.workshop.toMeter (h.light _ v.grains) f s

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
