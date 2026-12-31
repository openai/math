module

public import OAI.NumberTheory.Langlands.LatticeModifications.ViewFresh.Frequency
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Power
import OAI.NumberTheory.Langlands.LatticeModifications.SpinFresh.Pinch
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Comparing viewer homogeneous matrices with passive-action matrices

For a passive spigot, the viewer-level expressions agree with passive tests
under any compatible action on the heart. This statement is independent of
support requirements.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ViewFresh

open scoped Ac

variable {B : Bench} {H : Heart} {e : B.Eye H} {X Y Z R : B.N} {r b : B.S.Region}

def Tone.lower (x : Tone e) : SpinFresh.Tone H.C := ⟨_, x.dil⟩

variable (d : e.Power) {x z : Tone e} {F : Family e Y x.obj z.obj}

private theorem wr (f : Arr e X Z) (R : B.N) :
    d.T.map f (aid R) ≫ₐ (d.move Z R).hom =
      (d.move X R).hom ≫ₐ e.active.wr f R := d.wr f R

private theorem wl (X : B.N) (g : Mor Y Z) :
    d.T.map (aid (e.eval X)) g ≫ₐ (d.move X Z).hom =
      (d.move X Y).hom ≫ₐ e.active.wl X (e.eval.map g) := by
  rw [e.active.wl_passive, ← e.eval.map_aid]
  exact d.m.natural (aid X) g

private theorem step_lower {f : Arr e (x.obj ⊗ₒ Y) z.obj} (h : Step x z f) :
    SpinFresh.Step d.T.semi x.lower z.lower ((d.move x.obj Y).hom ≫ₐ f) := by
  intro n hn
  change ((d.move x.obj Y).hom ≫ₐ f) ≫ₐ (z.dil n hn).hom =
    n • (d.T.map (x.dil n hn).hom (aid Y) ≫ₐ (d.move x.obj Y).hom ≫ₐ f)
  rw [← Mor.seq_assoc (d.T.map ..), wr, Mor.seq_assoc, Mor.seq_assoc, h, SpinFresh.seq_ns]

private theorem assoc (X Y R : B.N) :
    (d.T.assoc (e.eval X) Y R).inv ≫ₐ
      d.T.map (d.move X Y).hom (aid R) ≫ₐ (d.move (X ⊗ₒ Y) R).hom =
        (d.move X (Y ⊗ₒ R)).hom ≫ₐ e.eval.map (tAssoc X Y R).inv := by
  have h :
      d.T.map (d.move X Y).hom (aid R) ≫ₐ (d.move (X ⊗ₒ Y) R).hom ≫ₐ
        e.eval.map (tAssoc X Y R).hom =
          (d.T.assoc (e.eval X) Y R).hom ≫ₐ (d.move X (Y ⊗ₒ R)).hom :=
    d.m.assoc X Y R
  apply (e.eval.iso (tAssoc X Y R)).hom_isIso.cancel_right.mp
  change _ ≫ₐ e.eval.map (tAssoc X Y R).hom = _ ≫ₐ e.eval.map (tAssoc X Y R).hom
  rw [Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc, h, IsoA.inv_hom_seq,
      ← e.eval.map_seq, IsoA.inv_hom, e.eval.map_aid, Mor.seq_aid]

private theorem insert (f : Arr e (X ⊗ₒ Y) Z) (w : Mor R (Y ⊗ₒ R)) :
    d.T.semi.insert w ((d.move X Y).hom ≫ₐ f) ≫ₐ (d.move Z R).hom =
      (d.move X R).hom ≫ₐ linear f R (e.eval.map w) := by
  have h : d.T.map ((d.move X Y).hom ≫ₐ f) (aid R) =
      d.T.map (d.move X Y).hom (aid R) ≫ₐ d.T.map f (aid R) :=
    (d.T.right R).map_seq _ _
  change (d.T.map (aid _) w ≫ₐ (d.T.assoc ..).inv ≫ₐ
      d.T.map ((d.move X Y).hom ≫ₐ f) (aid R)) ≫ₐ (d.move Z R).hom = _
  rw [h, Mor.seq_assoc, Mor.seq_assoc, Mor.seq_assoc, wr,
    raₐ% assoc, raₐ% wl]
  rfl

/-- Passive restriction of a viewer test is a passive test, under the
identification of the forwarded batteries. -/
theorem Test.lower (h : Test e Y r x z F) :
    ∃ G, SpinFresh.Test d.T.semi Y x.lower z.lower G ∧
      ∀ v : Spigot Y, G v ≫ₐ (d.move z.obj v.carrier).hom =
        (d.move x.obj v.carrier).hom ≫ₐ F v.carrier (e.eval.map v.val) := by
  induction h with
  | @const x z f hf _ =>
    have hf' : SpinFresh.Even x.lower z.lower f := hf
    exact ⟨_, .const hf', fun v => wr d f v.carrier⟩
  | lin hf _ => exact ⟨_, .lin (step_lower d hf), fun _ => insert ..⟩
  | add _ _ ih jh =>
    obtain ⟨_, t, ht⟩ := ih
    obtain ⟨_, s, hs⟩ := jh
    refine ⟨_, .add t s, fun v => ?_⟩
    erw [Mor.add_seq, Mor.seq_add, ht, hs]
    rfl
  | seq _ _ ih jh =>
    obtain ⟨_, t, ht⟩ := ih
    obtain ⟨_, s, hs⟩ := jh
    refine ⟨_, .seq t s, fun v => ?_⟩
    erw [Mor.seq_assoc, hs, ← Mor.seq_assoc, ht, Mor.seq_assoc]
    rfl

end OAI.NumberTheory.Langlands.LatticeModifications.ViewFresh
