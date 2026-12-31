module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Power
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.ShapeBatch
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Normalizing the satellite

A single year's calculation in a powered observation.
The transmitted slit length ("yard") scales cleanly on amplifying
root, satellite and auxiliary dress independently.

Used in passing from year beam scores (root and satellite raw
words) to slit tests in the epoch (where words and bulbs must be
normalized already to have bounded size).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen

open scoped Ac

section

variable {C : Ac} [Tensor C] {Y D E : C}

/-- Cross the root X with a satellite beam. -/
def arc (X : C) (g : Mor D (Y ⊗ₒ E)) :
    Mor (X ⊗ₒ D) ((X ⊗ₒ Y) ⊗ₒ E) :=
  X ◁ₐ g ≫ₐ (tAssoc ..).inv

/-- Amplify satellite by J, dress by Q, independently. -/
def bulb (J Q : C) (g : Mor D (Y ⊗ₒ E)) :
    Mor (D ⊗ₒ J ⊗ₒ Q) ((Y ⊗ₒ J) ⊗ₒ (E ⊗ₒ Q)) :=
  g ▷ₐ _ ≫ₐ (tInterchange ..).hom

end

variable {B : Bench} {H : Heart} {e : B.Eye H} (w : e.Power)
    {X Y X' Y' Z D E : B.N} (I J Q : B.N)

abbrev Source (H : Heart) := AT (AF.id H.C) (AF.id H.C)

variable (s : Source H)

/-- The slit on any wire. -/
def slit (e : B.Eye H) (s : Source H) (X : B.N) : Sb (e.eval X) :=
  (s.app (e.eval X)).range

/-- Transmitted slit length in the eye. K is on the crossed wire,
e.g. a coupon pulled to it along multiplication. -/
def yard (w : e.Power) (s : Source H)
    (g : Mor D (Y ⊗ₒ E)) (K : Sb (e.eval (X ⊗ₒ Y))) : ℝ :=
  gap (slit e s (X ⊗ₒ D)) ((e.eval.map (arc X g)).pull (w.cyl E K))

/-- Amplify root by I and satellite by J. -/
def spread (K : Sb (e.eval (X ⊗ₒ Y))) :
    Sb (e.eval ((X ⊗ₒ I) ⊗ₒ (Y ⊗ₒ J))) :=
  (e.eval.map (tInterchange X I Y J).hom).pull (w.cyl (I ⊗ₒ J) K)

def Stable : Prop :=
  ∀ X I, w.cyl I (slit e s X) = slit e s (X ⊗ₒ I)

lemma stable
    (h : ∀ X I, e.active.wr (s.app (e.eval X)) I = s.app (e.eval (X ⊗ₒ I))) :
    Stable w s := by
  intro X I
  rw [slit, slit, ← Mor.push_top, w.cyl_push, h, w.cyl_top, Mor.push_top]

lemma cyl_gap (U V : Sb (e.eval X)) :
    gap (w.cyl I U) (w.cyl I V) = gap U V * B.rank I := by
  rw [gap, ← w.cyl_inf, Sb.rk_eq, Sb.rk_eq, w.cyl_sz, w.cyl_sz, ← sub_mul]
  rfl

lemma cyl_pull (f : Mor X Y) (K : Sb (e.eval Y)) :
    w.cyl I ((e.eval.map f).pull K) = (e.eval.map (f ▷ₐ I)).pull (w.cyl I K) := by
  rw [w.cyl_pull, e.active.wr_passive]

lemma slit_push (i : IsoA X Y) :
    (e.eval.map i.hom).push (slit e s X) = slit e s Y := by
  have h : e.eval.map i.hom ≫ₐ s.app (e.eval Y) = s.app (e.eval X) ≫ₐ e.eval.map i.hom :=
    s.natural _
  rw [slit, slit, ← Mor.range_seq, ← h]
  exact (e.eval.iso i).hom_epic.range_seq _

private lemma flatten (K : Sb (e.eval X)) :
    w.cyl J (w.cyl I K) = (e.eval.map (tAssoc X I J).hom).pull (w.cyl (I ⊗ₒ J) K) := by
  rw [← w.cyl_assoc]
  exact ((e.eval.iso _).hom_monic.pull_push _).symm

private lemma switch (i : IsoA Y Z) (K : Sb (e.eval X)) :
    w.cyl Y K = (e.eval.map (X ◁ₐ i.hom)).pull (w.cyl Z K) := by
  apply le_antisymm
  · exact Mor.push_le_iff.mp (w.cyl_nat i.hom K)
  · calc
      _ = (e.eval.map (X ◁ₐ i.inv)).push (w.cyl Z K) := by
        exact (e.eval.iso ((IsoA.refl X).tensor i)).pull_eq_push _
      _ ≤ _ := w.cyl_nat i.inv K

private def turn (I J E Q : B.N) :
    IsoA ((I ⊗ₒ J) ⊗ₒ (E ⊗ₒ Q)) (E ⊗ₒ I ⊗ₒ J ⊗ₒ Q) :=
  (tInterchange ..).trans <| ((tBraid I E).tensor (.refl _)).trans (tAssoc ..)

variable {s} in
lemma yard_spread (hs : Stable w s) (g : Mor D (Y ⊗ₒ E))
    (K : Sb (e.eval (X ⊗ₒ Y))) :
    yard w s (bulb J Q g) (spread w I J K) =
      yard w s g K * B.rank (I ⊗ₒ J ⊗ₒ Q) := by
  rw [yard, yard, ← cyl_gap w, hs,
    ← slit_push s (tInterchange X I D _), Mor.gap_gc]
  congr 1
  rw [spread, cyl_pull, flatten, switch w (turn I J E Q), cyl_pull, flatten w E]
  simp only [← Mor.seq_pull, ← AF.map_seq]
  congr 2
  unfold arc bulb turn tInterchange
  strings

lemma yard_change (r : IsoA X' X) (t : Mor Y' Y)
    (g : Mor D (Y' ⊗ₒ E)) (K : Sb (e.eval (X ⊗ₒ Y))) :
    yard w s g ((e.eval.map (r.hom ⊗ₐ t)).pull K) =
      yard w s (g ≫ₐ t ▷ₐ E) K := by
  rw [yard, yard, ← slit_push s (r.tensor (.refl D)), Mor.gap_gc, cyl_pull]
  simp only [← Mor.seq_pull, ← AF.map_seq]
  congr 3
  unfold arc
  strings

/-- Spread as on a normalized joint packet. -/
def expand (w : e.Power) {I J : B.N}
    (r : IsoA X' (X ⊗ₒ I)) (t : IsoA Y' (Y ⊗ₒ J)) (K : Sb (e.eval (X ⊗ₒ Y))) :
    Sb (e.eval (X' ⊗ₒ Y')) :=
  (e.eval.map (r.hom ⊗ₐ t.hom)).pull (spread w I J K)

/-- Normalized satellite. -/
def lamp (Q : B.N) {J : B.N} (t : IsoA Y' (Y ⊗ₒ J)) (g : Mor D (Y ⊗ₒ E)) :
    Mor (D ⊗ₒ J ⊗ₒ Q) (Y' ⊗ₒ E ⊗ₒ Q) :=
  bulb J Q g ≫ₐ t.inv ▷ₐ _

variable {s I J} in
theorem yard_expand (hs : Stable w s)
    (r : IsoA X' (X ⊗ₒ I)) (t : IsoA Y' (Y ⊗ₒ J))
    (g : Mor D (Y ⊗ₒ E)) (K : Sb (e.eval (X ⊗ₒ Y))) :
    yard w s (lamp Q t g) (expand w r t K) =
      yard w s g K * (B.rank I * (B.rank J * B.rank Q)) := by
  rw [expand, yard_change, lamp, Mor.seq_assoc, ← wr_seq, t.inv_hom, tMap_aid,
    Mor.seq_aid, yard_spread w _ _ _ hs, B.rank_tensor, B.rank_tensor]

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
