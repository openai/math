module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Censors

/-!
# Auxiliary probe extension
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

/-- The auxiliary ray data. -/
structure Trawler (S : Type) [Category.{0} S] [Preadditive S] (d : ι → ℕ)
    (b : Bay U) where
  net : S ⥤ Pole d ⥤ b.germ.Obj
  [add : net.Additive]
  additive a : (net.obj a).Additive
  foam a x : Foam b ((net.obj a).obj x)
  long a : Long (net.obj a ⋙ b.sail.h)

attribute [instance] Trawler.add

namespace Trawler

variable (t : Trawler S d b) {N : (cpx S ⇉ Probe.cat ℚ d b.sea).Obj}

/-- Lift comparison on generators. -/
def Casts (N : (cpx S ⇉ Probe.cat ℚ d b.sea).Obj) : Prop :=
  Nonempty ((cpx.ι _ ⋙ N.h) ⋙ depth d b ≅ t.net ⋙ act b.sail.h _)

variable [b.Coins]

lemma launch [RegionAPI] [SubLine.PatchAPI.{0}] [Finite ι] : ∃ N, t.Casts N :=
  launch_ray t.net t.additive t.foam t.long

variable {t}

-- For elaboration performance at definitional equalities through stacked diagrams.
set_option backward.isDefEq.lazyProjDelta false


lemma Casts.pin (h : t.Casts N) (x : Pole d)
    (F : (cpx S).Obj ⥤ b.sky.Obj) (f : Rig F)
    (e : Nonempty (t.net.flip.obj x ⋙ b.sail.h ≅ cpx.ι _ ⋙ F)) :
    Nonempty (N.h ⋙ Probe.eval ℚ d b.sea x.level ⋙ b.arch.h ≅ F) := by
  let G := N.h ⋙ Probe.eval ℚ d b.sea x.level ⋙ b.arch.h
  have g : Rig G := (Rig.enh _).comp ((Rig.strict _).comp (Rig.enh _))
  let i : cpx.ι _ ⋙ G ≅ t.net.flip.obj x ⋙ b.sail.h :=
    isoWhiskerRight h.some ((evaluation _ _).obj x)
  exact cash_lens.iso (cpx.control _) g f (i ≪≫ e.some)
    (fun a => ((t.foam a x).cash).stays (i.app a).symm)

lemma Casts.pull (h : t.Casts N) (x : Pole d)
    {P} (s : b.germ.triCat.Stable P) (p : ∀ a, P ((t.net.obj a).obj x)) (Y) :
    ∃ X, b.Tickets X ((N.ob Y).ob (corner d x.level)) ∧ P X := by
  let f := t.net ⋙ (evaluation _ _).obj x
  obtain ⟨F,e⟩ := cpx.enhance f (fun a b => (t.foam a x).neg (t.foam b x))
  obtain ⟨i⟩ := h.pin x _ ((Rig.enh F).comp (Rig.enh b.sail))
    ⟨isoWhiskerRight (eqToIso e.symm) b.sail.h⟩
  exact ⟨_,⟨(i.app Y).symm⟩, planted (s.comap F.exact)
    (fun a => by change P ((cpx.ι _ ⋙ F.h).obj a); rw [e]; exact p a) Y⟩

end Trawler
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
