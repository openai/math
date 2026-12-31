module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Choir
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Solo

/-!
# Universal payment on a marked tube
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space _root_.CategoryTheory
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
  {n d : ℕ} {X Y Z : Space k} {G : GD X} {H : GD Z} {s : GhostSystem p G n}
  {L M N : s.Lat} {f : Y ⟶ X}
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
  [PerfectRing k p]

def Standard (L : s.Lat) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (x : X A), L.atPt x = Lat.std ..

def Ticket (M : s.Lat) (j : X ⟶ Tube p k n d) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (x : X A),
    tipped p k n d (j.app x) = M.atPt x

namespace Dial

variable [ChartedAPI k] (D : Dial p k n d)

variable (std : Standard L) {j : X ⟶ Tube p k n d} (tk : Ticket M j)
include std tk

def organ : Organ L M d (pb.snd D.chime j) where
  atY y := D.flag.atPt y.val.1
  map φ y := D.flag.base_atPt φ y.val.1
  start y := (D.starts y.val.1).trans (std _).symm
  tip y := by rw [← D.chime_tip, y.2, tk]; rfl
  receives := by
    intro Z _ g t
    have h (A : CommAlgCat.{0} k) [PerfectRing A p] (z : Z A) :=
      D.onto (t.atY z) ((t.start _).trans (std _))
    choose a ha using h
    let b : Z ⟶ D.base := PerfectLocal.lift p (fun {A} _ => a A) (by
      intro A B _ _ φ z
      apply D.inj
      rw [ha, ← Ribbon.base_atPt, ha, t.map])
    have hb {A : CommAlgCat.{0} k} [PerfectRing A p] (z : Z A) :
        D.flag.atPt (b.app z) = t.atY z := by rw [PerfectLocal.lift_app, ha]
    have eq : b ≫ D.chime = g ≫ j := by
      apply (cancel_mono (tube p k n d)).mp
      apply PerfectLocal.hom_ext p
      intro A _ z
      simp only [comp_app]
      congr 1
      apply tipped_inj
      rw [chime_tip, hb, tk, t.tip]
    exact ⟨pb.lift b g eq, rfl, hb⟩
  separates same h := by
    refine pb.hom_ext ?_ same
    exact PerfectLocal.hom_ext p (fun A _ z => D.inj (h z))

omit std tk

lemma quiet [IsAlgClosed k] : Quiet p D.chime where
  uc := UniversallyClosed.of_comp D.uc (Cell.sep ..)
  onto _ _ _ _ _ := D.chime_onto
  quiet K _ _ _ _ := by
    have : Infinite K := Infinite.of_injective _ (algebraMap k K).injective
    have : CharP K p := charP_of_injective_ringHom (algebraMap k K).injective p
    obtain ⟨I,_⟩ := exists_interval k K p
    exact ⟨I,D.chime_still I⟩

end Dial

variable [PerfectLocal p X] [PerfectLocal p G.arr] [IsAlgClosed k] [ChartedAPI k]
  [AmpleAPI] [Grass.API] [DropAPI p k] [ProperDescent k]

attribute [local instance] action_perfect

lemma Ticket.team {j : X ⟶ Tube p k n d} (tk : Ticket M j)
    (std : Standard L) (hg : SpanGap L M d) : Team L M := by
  obtain ⟨D⟩ := Dial.exists_dial p k n d
  apply (D.organ std tk).team hg (D.quiet.base (pb.isPullback D.chime j))
  intro P h
  obtain ⟨C,eq⟩ := D.rings.2
  refine ⟨Pic.pull j C,?_⟩
  rw [← Pic.pull_comp, ← pb.condition, Pic.pull_comp, eq,
    ordinary D.flag h.stave (fun _ => rfl)]

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
