module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Batch
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Player
public import OAI.NumberTheory.Langlands.ActionA.ModData

/-!
# Chorus

Combining action and pocket presentations of views, and summing.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac
open Pocket ActionA

variable {I : Type} [Finite I] {S E C D : Ac.{0}}

section

/-- Assemble through an additive functor. -/
def multi (F : AF C D) {x : I → C} {y : I → D}
    (e : ∀ i, IsoA (F (x i)) (y i)) : IsoA (F (bipro x)) (bipro y) :=
  (F.biproIso x).trans (bipro.iso e)

lemma multi_proj (F : AF C D) {x : I → C} {y : I → D} (e : ∀ i, IsoA (F (x i)) (y i)) (i : I) :
    (multi F e).hom ≫ₐ bipro.proj y i = F.map (bipro.proj x i) ≫ₐ (e i).hom := by
  change (_ ≫ₐ bipro.map _) ≫ₐ _ = _
  rw [Mor.seq_assoc, bipro.map_proj, AF.biproIso_hom_proj_seq]

end

variable [Tensor S]

section

variable {x : ActionA C S} {y : ActionA E S}
variable {v : I → AF C E} (g : ∀ i, x.ModData y (v i))

def choir (X : C) (a : S) :
    IsoA (y (afSum v X) a) (afSum v (x X a)) :=
  multi (y.right a) (fun i => (g i).move X a)

lemma choir_proj (X : C) (a : S) (i : I) :
    (choir g X a).hom ≫ₐ bipro.proj (fun i => v i (x X a)) i =
      y.map (bipro.proj (fun i => v i X) i) (aid a) ≫ₐ ((g i).move X a).hom :=
  multi_proj (y.right a) _ i

def choirMod : x.ModData y (afSum v) where
  move := choir g
  natural {X X' a a'} f t := by
    change y.map (bipro.map _) t ≫ₐ _ = _ ≫ₐ bipro.map _
    refine bipro.ext_in fun i => ?_
    rw [Mor.seq_assoc, choir_proj, ← Mor.seq_assoc,
      ← y.map_seq, bipro.map_proj, Mor.seq_aid,
      Mor.seq_assoc (choir g X a).hom, bipro.map_proj,
      ← Mor.seq_assoc, choir_proj, Mor.seq_assoc, ← (g i).natural,
      ← Mor.seq_assoc _ (y.map _ _), ← y.map_seq, Mor.aid_seq]
  unit X := by
    change _ ≫ₐ bipro.map _ = _
    refine bipro.ext_in fun i => ?_
    rw [Mor.seq_assoc, bipro.map_proj, ← Mor.seq_assoc, choir_proj,
      Mor.seq_assoc, (g i).unit, y.unit_nat]
    rfl
  assoc X a b := by
    change _ ≫ₐ _ ≫ₐ bipro.map _ = _
    refine bipro.ext_in fun i => ?_
    rw [Mor.seq_assoc, Mor.seq_assoc, bipro.map_proj,
      ← Mor.seq_assoc (choir _ _ _).hom, choir_proj, Mor.seq_assoc,
      ← Mor.seq_assoc, ← y.map_seq, choir_proj]
    rw [y.map_seq, Mor.seq_assoc, (g i).assoc,
      ← Mor.seq_assoc, y.assoc_nat, tMap_aid,
      Mor.seq_assoc, ← choir_proj, Mor.seq_assoc]
    rfl
end

variable {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
    {x : Player (unit d r) C}

namespace Eyeline

variable (a : I → Eyeline x)

abbrev sumView := afSum (fun i => (a i).view)
abbrev sumWire := bipro (fun i => (a i).wire)

def sumNaked : IsoA (F (sumWire a)) (sumView a x.idol) :=
  multi F (fun i => (a i).fb.naked)

def sumRun (v : Pocket d r) :
    IsoA (F (sumWire a ⊗ₒ Pocket.wire d r v)) (sumView a (x.act v)) :=
  multi ((tRight _).seq F) (fun i => (a i).fb.run.app v)

abbrev projWire (i : I) := bipro.proj (fun i => (a i).wire) i

lemma run_proj (v : Pocket d r) (i : I) :
    (sumRun a v).hom ≫ₐ bipro.proj (fun i => (a i).view (x.act v)) i =
      F.map (projWire a i ▷ₐ Pocket.wire d r v) ≫ₐ ((a i).fb.run.app v).hom :=
  multi_proj ((tRight _).seq F) _ _

lemma naked_proj (i : I) :
    (sumNaked a).hom ≫ₐ bipro.proj (fun i => (a i).view x.idol) i =
      F.map (projWire a i) ≫ₐ (a i).fb.naked.hom :=
  multi_proj F _ _

@[instance_reducible] def sum : Eyeline x where
  view := sumView a
  wire := sumWire a
  fb := {
    run := {
      app := sumRun a
      natural := by
        intro v w g
        change A.wl _ g.1 ≫ₐ _ = _ ≫ₐ bipro.map _
        refine bipro.ext_in fun i => ?_
        erw [Mor.seq_assoc, run_proj,
          Mor.seq_assoc (sumRun a v).hom, bipro.map_proj,
          ← Mor.seq_assoc (sumRun a v).hom, run_proj,
          ← Mor.seq_assoc, A.wl_natural,
          Mor.seq_assoc, (a i).fb.run.natural g, Mor.seq_assoc]
        rfl
    }
    naked := sumNaked a
    unit := by
      change F.map (tRUnit _).hom ≫ₐ _ =
        (sumRun a _).hom ≫ₐ bipro.map _
      refine bipro.ext_in fun i => ?_
      erw [Mor.seq_assoc, naked_proj, ← Mor.seq_assoc,
        ← F.map_seq, ← tRUnit_nat, F.map_seq, Mor.seq_assoc, (a i).fb.unit,
        Mor.seq_assoc (sumRun a _).hom, bipro.map_proj,
        ← Mor.seq_assoc (sumRun a _).hom, run_proj, Mor.seq_assoc]
      rfl
  }
end Eyeline

namespace Album.SetUp

variable [Abel S] [Measured S] [Abel E] [Measured E]
  {D : TriCat.{0}} {J : Type*} {y : ActionA E S} {v : Album F D J}
  {z : (regular S).ModData y F}
  (s : v.SetUp z d r)

abbrev player : Player (unit d r) D.ac where
  act := s.stage.cast
  idol := v.seed
  stop := s.chair

abbrev eye (j : J) : Eyeline s.player where
  view := v.view j
  wire := v.wire j
  fb := {
    run := s.stage.read j
    naked := v.read j
    unit := (Periscope.go_unit (s.toRoles.reading j) z).symm
  }

lemma play (f : Mor v.seed v.seed) (p : Mor (unit d r) (unit d r))
    (test : ∀ i, (s.toRoles.reading i).ScalarReading A ((forget d r).map p) f) :
    s.player.play p = f := by
  unfold Player.play
  erw [Periscope.atSeed_scalar s.ok.static s.ok.detects f p test, IsoA.inv_hom_seq]

lemma move_read (j : J) (u : S) :
    (z.move _ _).hom ≫ₐ ((s.eye j).fb.run.app (passive d r u)).hom =
      y.map (v.read j).hom (aid u) ≫ₐ (s.compatible j |>.move v.seed u).hom := by
  change (z.move (v.wire j) u).hom ≫ₐ (z.move (v.wire j) u).inv ≫ₐ _ = _
  erw [IsoA.hom_inv_seq]
  rfl

variable (g : I → J)

abbrev set := Eyeline.sum (fun i => s.eye (g i))

abbrev asMod : s.x.ModData y (s.set g).view := choirMod (fun i => s.compatible (g i))

lemma set_move (u : S) :
    (z.move (s.set g).wire u).hom ≫ₐ
      ((s.set g).fb.run.app (passive d r u)).hom =
      y.map (s.set g).fb.naked.hom (aid u) ≫ₐ ((s.asMod g).move v.seed u).hom := by
  refine bipro.ext_in fun i => ?_
  have eq := z.natural (Eyeline.projWire (fun i => s.eye (g i)) i) (aid u)
  erw [Mor.seq_assoc, Eyeline.run_proj, ← Mor.seq_assoc,
    ← eq, Mor.seq_assoc, s.move_read, ← Mor.seq_assoc,
    ← y.map_seq, Mor.aid_seq, ← Eyeline.naked_proj]
  symm
  erw [Mor.seq_assoc, choir_proj, ← Mor.seq_assoc, ← y.map_seq, Mor.aid_seq]
  rfl

end Album.SetUp
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
