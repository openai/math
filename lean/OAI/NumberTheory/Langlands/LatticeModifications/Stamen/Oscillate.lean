module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Jaws
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Span
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Kiln
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.PullThrough
import OAI.NumberTheory.Langlands.LatticeModifications.ExactSends
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.FusionEdge
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.Neutral.SlotNeutral
import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Coal
import OAI.NumberTheory.Langlands.LatticeModifications.TandemProduct

/-!
# Paired movement at fixed marker

Follow through the common marker path, with the right packet
left untouched. Each fused vertex still swells with the right
mass. Thus across every step we have a movement of the recipe,
without any earnings leakage.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen

open PIT Sponge Cuisine Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I} [Serre.Available.{0}]
    {s : Station I} {S T : Finset ℕ} {p : Lamps M} {L R : Qty → ℝ}
    (D : Kiln s S T p L R)
    (h : Fabric s p S T)
    (bal : ∀ i, (p i).Balanced)
    (iso : Neuters s p)
    {C : Type} [GeneralizedBooleanAlgebra C]
    {r : Recipe s.U p C} {wide : Qty → Prop} {fee : Qty → C → ℝ}
    (g : r.Good s wide fee)
    {m : I → Marker} (stamp : Iris.Final s m)
    {y : Qty} {v : I → Qty} {Y : Batch M.N} {b}
    (w : Swell M (s.onSlots T) y Y v (Slots.markers m T) b)
    {x : Qty} (wx : wide (x+y))

include D h iso bal g stamp w wx

-- For the fusion iso, compare Sponge.Wound.wr.
private lemma oscillate {X X' a}
    (l : Jaws (s.onSlots S) p x (Slots.markers m S) a X X') :
    ∃ i, ChangesX s.U p (fusion M X Y) (fusion M X' Y) i ∧
      ∀ z, i.hom.push (r.k (x+y) _ z) = r.k (x+y) _ z := by
  induction l with
  | bite f l l' e n =>
    have ok := (stamp.valid.mono fun _ i => i.1).and stamp.gate
    have p₁ := D.join ok l w
    have p₂ := D.join ok l' w
    have u := l.swarm D.pad.ge
    have u' := l'.swarm D.pad.ge
    have k := w.swarm D.pad.ge
    have j := iso f (D.pays.fits l) (D.pays.fits l') n
    have i := iso (f.wr Y) (D.fits p₁) (D.fits p₂) (n.wr_disjoint
      (fun i => (bal i).toGood) h.left.solo h.left.sep u.toShoal.staysSlots
      u'.toShoal.staysSlots k.toShoal.staysSlots (h.flip.rbound k))
    refine ⟨i.iso, .edge (h.lined u k) (h.lined u' k) (isX_tape f Y j),
      g.sends_exact wx p₁ p₂ ?_ _ i⟩
    exact e.mono fun _ le => add_le_add le le_rfl
  | symm _ ih =>
    obtain ⟨i,t,a⟩ := ih
    refine ⟨_, t.symm, fun z => ?_⟩
    rw [← a, ← Mor.seq_push]
    simp
  | trans _ _ ih ij =>
    obtain ⟨i,t,a⟩ := ih
    obtain ⟨j,u,b⟩ := ij
    refine ⟨_, t.trans u, fun z => ?_⟩
    change (i.hom ≫ₐ j.hom).push _ = _
    rw [Mor.seq_push,a,b]

public theorem Kiln.shuttle [Haul.Ready] (hp : Reloaded (s.onSlots S) p) :
    Shuttle s r S (Slots.markers m S) x y Y :=
  fun l l' => oscillate D h bal iso g stamp w wx (hp.path (stamp.onSlots S) l l')

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
