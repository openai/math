module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Cameo
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet
import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-! Right-coefficient plug on price windows. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac
open Palet

variable {B : Bench} {G : Type} [AddCommGroup G]
variable {R S : Graded B.N G} (c : Coat R) (s : Socket B)
variable {g h k : G} {D E : B.N}

private lemma move_plug (α : R.Hom S) (e : g + h = k)
    (f : Mor D (R.v h ⊗ₒ E)) :
    plug f (R.mul e) ≫ₐ α.app k ▷ₐ E =
      α.app g ▷ₐ D ≫ₐ plug (f ≫ₐ α.app h ▷ₐ E) (S.mul e) := by
  let q := tAssoc_inv_nat (α.app g) (α.app h) (aid E)
  rw [← wl_seq_wr] at q
  rw [plug,plug,Mor.seq_assoc,Mor.seq_assoc, ← wr_seq, α.mul, wr_seq,
    raₐ% q.symm, ← raₐ% wl_seq, raₐ% wl_seq_wr,
    raₐ% wr_seq_wl]

namespace Coat

abbrev crown (g) := c.cameo s.eye.eval g

lemma carry_crown (H : Sb (s.eye.eval (R.v g))) (D : B.N) :
    s.rcyl D ((c.crown s g).pull H) =
      (s.eye.eval.map (c.π.app g ▷ₐ D)).pull
        ((s.eye.eval.map (c.i.app g ▷ₐ D)).push (s.rcyl D H)) := by
  erw [cameo_pull,s.rcyl_pull,s.rcyl_push,s.eye.active.wr_passive,s.eye.active.wr_passive]

def sputter (g) := c.π.app g ≫ₐ c.ρ g

def sent (f : Mor D (c.B.v g ⊗ₒ E)) : Mor D (R.v g ⊗ₒ E) :=
  f ≫ₐ c.sputter g ▷ₐ E

lemma sent_quote {f : Mor D (c.B.v g ⊗ₒ E)}
    (r : (s.eye.eval.map f).range ≤ s.rcyl E (c.crown s g).hi) :
    s.eye.eval.map (f ≫ₐ c.π.app g ▷ₐ E) =
      s.eye.eval.map (c.sent f ≫ₐ c.i.app g ▷ₐ E) := by
  rw [sent,sputter,wr_seq,Mor.seq_assoc,Mor.seq_assoc]
  simp only [AF.map_seq]
  rw [Sq.hi,c.carry_crown] at r
  apply Mor.ext
  intro x
  obtain ⟨y,_,e⟩ := (Mor.mem_push ..).mp ((Mor.mem_pull ..).mp (r ⟨x,rfl⟩))
  simp only [Mor.seq_apply,← e]
  rw [← Mor.seq_apply _ _ y,← AF.map_seq,← wr_seq,c.iρ,tMap_aid,AF.map_aid,
    Mor.aid_apply]

lemma epi_spray (g) (D : B.N) : (s.eye.eval.map (c.π.app g ▷ₐ D)).Epic :=
  c.cameo_epi ((tRight D).seq s.eye.eval) g

lemma mono_spray (g) (D : B.N) : (s.eye.eval.map (c.i.app g ▷ₐ D)).Monic :=
  c.cameo_mono ((tRight D).seq s.eye.eval) g

lemma spray (e : g+h=k) {f : Mor D (c.B.v h ⊗ₒ E)}
    (r : (s.eye.eval.map f).range ≤ s.rcyl E (c.crown s h).hi)
    (H : Sb (s.eye.eval (R.v g))) (K : Sb (s.eye.eval (R.v k))) :
    gap ((s.eye.eval.map (plug f (c.B.mul e))).push (s.rcyl D ((c.crown s g).pull H)))
        (s.rcyl E ((c.crown s k).pull K)) =
      gap ((s.eye.eval.map (plug (c.sent f) (R.mul e))).push (s.rcyl D H))
        (s.rcyl E K) := by
  have t : s.eye.eval.map (plug (f ≫ₐ c.π.app h ▷ₐ E) (c.A.mul e)) =
      s.eye.eval.map (plug (c.sent f ≫ₐ c.i.app h ▷ₐ E) (c.A.mul e)) := by
    rw [plug,plug,AF.map_seq,← s.eye.active.wl_passive,c.sent_quote s r,
      s.eye.active.wl_passive,← AF.map_seq]
  rw [carry_crown,carry_crown, ← Mor.gap_gc, ← Mor.seq_push, ← AF.map_seq,
    move_plug,AF.map_seq,Mor.seq_push,c.epi_spray _ _ _ |>.push_pull,t, ← Mor.seq_push,
    ← AF.map_seq,← move_plug,AF.map_seq,Mor.seq_push,Mor.gap_gc,
    c.mono_spray _ _ _ |>.pull_push]

lemma sputter_crown {g} (H : Sb (s.eye.eval (R.v g))) :
    (s.eye.eval.map (c.sputter g)).push ((c.crown s g).pull H) = H := by
  rw [sputter,AF.map_seq,Mor.seq_push,crown,cameo_pull,(c.cameo_epi _ _).push_pull,
    ← Mor.seq_push, ← AF.map_seq, c.iρ,AF.map_aid,Mor.aid_push]

end Coat
end OAI.NumberTheory.Langlands.LatticeModifications
