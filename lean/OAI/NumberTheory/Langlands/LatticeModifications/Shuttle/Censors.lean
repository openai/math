module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Polar
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Foam
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Sheaf

/-!
# Long rays detected and lifted
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open Filter Stem

variable {I : Type} {U : UFrame I} {b c : Bay U}

open Probe Functor Limits

variable {ι : Type} {d : ι → ℕ}

variable {J : Type}

/-- Jointly detecting family of annual tests. -/
structure Censors (b c : Bay U) (J : Type) where
  tested : b.germ.Obj → Prop
  look : J → b.germ.Obj ⥤ c.germ.Obj
  stable : b.germ.triCat.Stable tested
  rig j : Rig (look j)
  pays j : b.Pays c (look j).obj
  detect X : b.Bulk X → tested X → (∀ j, c.Gone ((look j).obj X)) → b.Gone X

variable [RoofLaw] [BUP.Law] [U.CI]
variable [RegionAPI] [Finite ι]

-- For elaboration performance at definitional equalities through stacked diagrams.
set_option backward.isDefEq.lazyProjDelta false


lemma Censors.long [c.Coins] (t : Censors b c J)
    (X : Pole d ⥤ b.germ.Obj) [X.Additive]
    (p : ∀ i, Foam b (X.obj i))
    (a : ∀ i, t.tested (X.obj i))
    (h : ∀ j, Long ((X ⋙ t.look j) ⋙ c.sail.h)) :
    Long (X ⋙ b.sail.h) := by
  obtain ⟨F,rfl⟩ := cpx.enhance X (fun i j => (p i).neg (p j))
  have f := Rig.enh F
  refine Shuttle.long (f.comp (Rig.enh b.sail)) (fun Z z => b.verdier.isZero_iff.mpr ?_)
  apply t.detect
  · exact planted (b.bulk_stable.comap f.exact) (fun i => (p i).bulk) Z
  · exact planted (t.stable.comap f.exact) a Z
  · exact fun j => c.verdier.isZero_iff.mp (Long.zero cash_lens
      ((f.comp (t.rig j)).comp (Rig.enh c.sail))
      (fun i => ((p i).pays (t.pays j)).cash) (h j) _ z)

lemma Long.scuba (X : Pole d ⥤ b.sky.Obj) [X.Additive]
    (p : ∀ i, Cash b (X.obj i)) (h : Long X) :
    ∃ V, Nonempty (X ≅ (ray d _ b.sea ⋙ act b.arch.h _).obj V) := by
  obtain ⟨F,⟨e⟩⟩ := arch_lens.extend X p (fun i => by
    obtain ⟨_,⟨i⟩,_⟩ := p i
    exact ⟨_,⟨i.symm⟩⟩)
  have f := Rig.enh F
  have k (Z) (z : (polar.spec d).rel Z) : IsZero (F.h.obj Z) := by
    have w := Long.zero cash_lens (f.comp (Rig.enh b.arch))
      (fun i => (p i).stays ((e.app i).symm)) (h.iso e.symm) Z z
    rw [IsZero.iff_id_eq_zero]
    apply b.arch.h.map_injective
    exact w.eq_of_src _ _
  obtain ⟨V,⟨i⟩⟩ := long f k
  exact ⟨V,⟨e.symm ≪≫ isoWhiskerRight i.symm _⟩⟩

abbrev depth (d : ι → ℕ) (b : Bay U) : (Probe.cat ℚ d b.sea).Obj ⥤ Pole d ⥤ b.sky.Obj :=
  ray d polar.set b.sea ⋙ act b.arch.h _

variable {C : Type} [Category.{0} C] [Preadditive C] [Linear ℚ C]

open SubLine

lemma launch_ray [b.Coins] [PatchAPI.{0}]
    (X : C ⥤ Pole d ⥤ b.germ.Obj) [X.Additive] (x : ∀ i, (X.obj i).Additive)
    (p : ∀ i j, Foam b ((X.obj i).obj j)) (h : ∀ i, Long (X.obj i ⋙ b.sail.h)) :
    ∃ N : (cpx C ⇉ Probe.cat ℚ d b.sea).Obj,
      Nonempty ((cpx.ι _ ⋙ N.h) ⋙ depth d b ≅ X ⋙ act b.sail.h _) := by
  have l := (arch_lens (b := b)).rayed d polar.set (.tail 0 le_rfl)
  exact l.extend _ (fun i j => (p i j).cash)
    (fun i => Long.scuba (X.obj i ⋙ b.sail.h) (fun j => (p i j).cash) (h i))

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
