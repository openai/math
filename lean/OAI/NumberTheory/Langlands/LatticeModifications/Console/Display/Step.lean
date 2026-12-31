module

public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Bundle
public import OAI.NumberTheory.Langlands.GenerationAPI
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Multiplication steps on a PP display

Construct by naturality on singleton packets and PP fullness.
No relations amongst different steps are needed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open scoped Ac

variable {G : Type} [AddCommGroup G] {B : Bench} {W : Heart}
variable {R : Graded B.N G} {e : B.Eye W}

namespace Display

variable (D : Display R e) {v : G}

/-- Grade display. -/
abbrev slot (v) := D.E (screenGrade B v)

/-- The cell of a grade. -/
abbrev jack (v) := D.j (bead R e (cell B.N v))

def decoder (hv : D.allowed v) : Decoder v (D.j.seq (D.slot v)) :=
  (Decoder.context R e v).some.pull (D.read _ fun _ => hv)

variable (w : e.Power)

/-- A multiplication step on the PP display; on singleton packets,
it decodes as multiplication with unchanged spectator. -/
structure Step (v d z : G) where
  grade : v + d = z
  start : D.allowed v
  stop : D.allowed z
  act : AT ((D.slot v).seq (w.T.right (R.v d))) (D.slot z)
  decode (x) :
    act.app (D.j (bead R e x)) ≫ₐ ((D.decoder stop).iso x).hom =
    (w.T.right (R.v d)).map ((D.decoder start).iso x).hom ≫ₐ
      (w.move _ _).hom ≫ₐ e.eval.map (button R x grade)

theorem step [GenerationAPI] {d z : G} (h : v + d = z)
    (hv : D.allowed v) (hz : D.allowed z) : Nonempty (D.Step w v d z) := by
  let t := w.T.right (R.v d)
  let i := D.decoder hv
  let k := D.decoder hz
  let m (x) :=
    t.map (i.iso x).hom ≫ₐ (w.move _ _).hom ≫ₐ
    e.eval.map (button R x h) ≫ₐ (k.iso x).inv
  let F := D.j.seq ((D.slot v).seq t)
  let H := D.j.seq (D.slot z)
  have nat (x y) (f : Mor (bead R e x) (bead R e y)) :
      F.map f ≫ₐ m y = m x ≫ₐ H.map f := by
    apply (k.iso y).hom_monic.cancel.mp
    change (t.map ((D.j.seq (D.slot v)).map f) ≫ₐ _) ≫ₐ _ = _
    simp only [m, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]
    erw [k.nat, IsoA.inv_hom_seq,
      ← Mor.seq_assoc, ← t.map_seq, i.nat, t.map_seq, Mor.seq_assoc,
      raₐ% w.wr_eq, fire_button]
  obtain ⟨u, hu⟩ := (spans R e.active).extend F H m nat
  obtain ⟨a, ha⟩ := (D.generates.naturals W.C).lift
    ((D.exact _).seq (w.scales _).exact) (D.exact _) u
  refine ⟨⟨h,hv,hz,a,fun x => ?_⟩⟩
  rw [ha]
  erw [hu x]
  simp [m, t, i, k]

variable {D w} in
theorem Step.unit {d z : G} (t : D.Step w v d z) : (t.act.app (D.jack v)).IsIso := by
  let x := cell B.N v
  let i := (D.decoder t.stop).iso x
  change (t.act.app (D.j (bead R e x))).IsIso
  erw [← Mor.seq_aid (t.act.app _), ← i.hom_inv, ← Mor.seq_assoc, t.decode]
  exact (((w.T.right _).map_isIso (IsoA.hom_isIso _)).seq
    ((IsoA.hom_isIso _).seq (e.eval.map_isIso (button_cell ..)))).seq i.inv_isIso

/-- Single-spectator packets are nothing but powers. -/
theorem dressed [GenerationAPI] (hv : D.allowed v) (a : B.N) :
    Nonempty (AI ((D.slot v).seq (w.T.right a)) (D.E (.atom v a))) := by
  obtain ⟨u⟩ := Console.dressed w v a _ (D.decoder hv)
  obtain ⟨p,_⟩ := (D.generates.naturals _).lift_iso
    ((D.exact _).seq (w.scales a).exact) (D.exact _)
    (u.trans (D.read _ (fun _ => hv)).symm)
  exact ⟨p⟩

end Display
end OAI.NumberTheory.Langlands.LatticeModifications.Console
