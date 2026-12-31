module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.ReloadAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Play
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Tuning
import OAI.NumberTheory.Langlands.Price.Comparison

/-! # From songs to reloads -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Emission Supply PIT

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m} {g : Focus O} {e : Spool f U}
variable {a : O.Scope}

open Recast Pocket
abbrev socket (e : Spool f U) := e.toEcho.socket f.regionSeed
abbrev tucked (f : Starlight) := passive f.W.stored f.regionSeed
abbrev cloak (e : Spool f U) := passive e.toEcho.d (f.zone U)

omit [Db.Law] in
lemma tucked_natural (e : Spool f U) (v w : f.A U) (h : ∀ i, Mor (v.rep i) (w.rep i)) :
    (socket e).port v w (fun i => (tucked f).map (h i)) =
    (cloak e).map ((plan U f.H).map v w h) :=
  forget_inj _ _ (e.toEcho.map _ _ _).symm

variable (k : Mount e g) (r : Lens g) (u : a.Open)

lemma cloak_cast {v w : f.A U} (p : Mor v w) :
    (k.setup r u).stage.cast.map ((cloak e).map p) = k.patrons.map p :=
  Periscope.lift_passive (k.setup r u).ok.static (k.setup r u).ok.detects p

lemma liftable {v w : f.A U} (p : Mor v w) :
    ∃ h, (k.setup r u).stage.cast.map ((socket e).port v w h) = k.patrons.map p := by
  obtain ⟨h,hh⟩ := e.toEcho.surj _ e.bank v w ((cloak e).map p)
  exact ⟨h, (congrArg _ hh).trans (cloak_cast k r u p)⟩

variable {k r u} {d : O.Acc}
variable [Stock.StepLaw] [Law.PortCriterion]

lemma reloadable (bf : f.Bright) (t : Trailer d k r u)
    (song : Croons t.reel (socket e)) (fw : ∀ z, z ∈ O.L.tube →
      ProjectsForward d (O.venue.P.price z)) :
    ∃ s : Reload d k r u, s.reel = t.reel := by
  let seat := e.toEcho.seated f.regionSeed
  have := e.toEcho.lengths
  let b := fun v : f.A U => (Socket.blocks f.W.stored _ e.bank e.toEcho.shapely v).some
  choose q h s using fun v => pitch t.reel (socket e) seat (b v) song
  have fast := fun v w => pitch_natural t.reel (socket e) (s v) (s w) (b v)
  have ready := t.ready bf e.bank
  refine ⟨⟨t,ready,fun z hz =>
      ⟨(fw z hz).fits,(fw z hz).disp.of_iso t.same.some.symm⟩, q, ?_, fast,
    fun f _ u d v => reads_at t.reel (h v) ready.legal f u d,
    sing_unit t.reel (socket e) (s _)⟩, rfl⟩
  intro v w g
  have a := fast v w (fun i => (tucked f).map (g i))
  erw [tucked_natural] at a
  refine a.trans (congrArg (_ ≫ₐ ·) (t.reel.dub.cong _ _ (Filter.Eventually.of_forall fun i => ?_)))
  have j := tucked_natural e (diagonal U (v.rep i)) (diagonal U (w.rep i)) (fun _ => g i)
  exact (congrArg (k.setup r u).stage.cast.map j).trans (cloak_cast ..)

omit [Stock.StepLaw] [Law.PortCriterion] in
theorem Reload.honest (s : Reload d k r u)
    (v w : f.A U) (h : ∀ i, Mor (v.rep i) (w.rep i)) :
    s.reel.acc.map (k.patrons.map ((plan U f.H).map v w h)) ≫ₐ (s.rise w).hom =
      (s.rise v).hom ≫ₐ s.reel.dub.map (s.reel.useRow v) (s.reel.useRow w)
        (fun i => k.patrons.map (diagonalMap U (h i))) := by
  rw [← cloak_cast k r u]
  exact s.natural _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
