module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Traverse
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Trawler

/-!
# Auxiliary probe aligned in a second direction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open Filter Stem

variable {I : Type} {U : UFrame I} {b c : Bay U}

open Probe Functor Limits

variable {ι : Type} {d : ι → ℕ}

variable {S : Type} [Category.{0} S] [Preadditive S] [Linear ℚ S]
variable [RoofLaw] [BUP.Law] [U.CI]

variable {s : Set (ι → ℚ)}

-- For elaboration performance at definitional equalities through stacked diagrams.
set_option backward.isDefEq.lazyProjDelta false


abbrev swell (s : Set (ι → ℚ)) (d : ι → ℕ) (c : Bay U) :
    (SubLine.cat d s (Probe.cat ℚ d c.sea)).Obj ⥤ (SubLine d s ⥤ Pole d ⥤ c.sky.Obj) :=
  dial d s _ ⋙ act (depth d c) _

variable (g : b.Ride c (SubLine.shape d s))

/-- Ride reading in the sky, starting from ground. -/
abbrev shore := g.glass ⋙ dial d s _

private abbrev cloud := g.high.h ⋙ dial d s _

private lemma tides :
    Nonempty (shore g ≅ b.sail.h ⋙ cloud g) :=
  ⟨isoWhiskerRight (Bay.square_h g.lift).some _⟩

private lemma crest :
    Nonempty (((g.low.h ⋙ dial d s _) ⋙ act c.arch.h _) ≅ b.arch.h ⋙ cloud g) := by
  rw [Functor.assoc, ← dial_post, ← Functor.assoc]
  exact ⟨isoWhiskerRight (Bay.square_h g.rise).some _⟩

abbrev turn {C D P Q : Type} [Category.{0} C] [Category.{0} D]
    [Category.{0} P] [Category.{0} Q] (F : C ⥤ P ⥤ D) : (Q ⥤ C) ⥤ P ⥤ Q ⥤ D :=
  act F _ ⋙ flipFunctor _ _ _


omit [RoofLaw] [BUP.Law] in
private lemma turn_iso {C D E P Q : Type} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    [Category.{0} P] [Category.{0} Q] {F : C ⥤ P ⥤ E} {G : C ⥤ D} {H : D ⥤ P ⥤ E}
    (e : Nonempty (F ≅ G ⋙ H)) :
    Nonempty (turn F ≅ act G Q ⋙ turn H) :=
  ⟨isoWhiskerRight ((whiskeringRight ..).mapIso e.some) _⟩

omit [RoofLaw] [BUP.Law] in
private lemma finish
    {C D E A B P Q R S : Type}
    [Category.{0} C] [Category.{0} D] [Category.{0} E]
    [Category.{0} A] [Category.{0} B] [Category.{0} R] [Category.{0} S]
    [Category.{0} P] [Category.{0} Q]
    {r : C ⥤ Q ⥤ A} {f : C ⥤ D} {d : D ⥤ P ⥤ E} {w : E ⥤ Q ⥤ B}
    {g : A ⥤ P ⥤ B} {a : A ⥤ R} {b : B ⥤ S} {h : R ⥤ P ⥤ S}
    (k : f ⋙ d ⋙ act w _ = r ⋙ act g Q ⋙ flipFunctor _ _ _)
    (e : Nonempty (g ⋙ act b _ ≅ a ⋙ h)) :
    Nonempty ((f ⋙ (d ⋙ act (w ⋙ act b _) _)) ≅ (r ⋙ act a _) ⋙ turn h) := by
  change Nonempty (((f ⋙ d ⋙ act w _) ⋙ act (act b _) _) ≅ _)
  rw [k]
  exact ⟨isoWhiskerLeft r (turn_iso e).some⟩

private lemma wave :
    Nonempty (loopRide g.low (Probe.shape ℚ d) ⋙ swell s d c ≅
      depth d b ⋙ turn (cloud g)) :=
  finish (loop_dial g.low _) (crest g)

omit [RoofLaw] [BUP.Law] in
private lemma swivel
    {A B C D E P Q : Type} [Category.{0} A] [Category.{0} B] [Category.{0} C]
    [Category.{0} D] [Category.{0} E] [Category.{0} P] [Category.{0} Q]
    {a : A ⥤ B} {b : B ⥤ C} {c : C ⥤ D} {d : D ⥤ E}
    {w : C ⥤ P} {t : P ⥤ E} {f : A ⥤ Q} {g : Q ⥤ P} {r : Q ⥤ E}
    (x : Nonempty (c ⋙ d ≅ w ⋙ t)) (y : Nonempty ((a ⋙ b) ⋙ w ≅ f ⋙ g))
    (z : Nonempty (r ≅ g ⋙ t)) :
    Nonempty ((a ⋙ b ⋙ c) ⋙ d ≅ f ⋙ r) :=
  ⟨isoWhiskerLeft (a ⋙ b) x.some ≪≫ isoWhiskerRight y.some t ≪≫ isoWhiskerLeft f z.some.symm⟩

theorem Trawler.Casts.align [SubLine.PatchAPI.{0}] [Finite ι] [c.Coins]
    {t : Trawler S d b} {N : (cpx S ⇉ Probe.cat ℚ d b.sea).Obj} (h : t.Casts N)
    (F : (cpx S).Obj ⥤ (SubLine.cat d s (Probe.cat ℚ d c.sea)).Obj) (f : Rig F)
    (sync : Nonempty (t.net ⋙ turn (shore g) ≅ (cpx.ι _ ⋙ F) ⋙ swell s d c)) :
    Nonempty (N.h ⋙ loopRide g.low (Probe.shape ℚ d) ≅ F) := by
  have l : Lens (fun X => ∀ i j, Cash c ((X.obj i).obj j)) (swell s d c) :=
    (arch_lens.rayed d polar.set (.tail 0 le_rfl)).dialed d s
  have e : Nonempty (((cpx.ι _ ⋙ N.h ⋙ loopRide g.low _) ⋙ swell s d c) ≅
      t.net ⋙ turn (shore g)) :=
    swivel (wave g) h (turn_iso (tides g))
  refine l.iso (cpx.control _) ((Rig.enh _).comp ((Rig.enh _).comp (Rig.strict _)))
    f (e.some ≪≫ sync.some) (fun a => l.stays (e.some.app a).symm ?_)
  exact fun i j => ((t.foam a j).pays (g.pays i)).cash

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
