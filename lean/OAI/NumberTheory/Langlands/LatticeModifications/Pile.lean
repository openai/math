module

public import OAI.NumberTheory.Langlands.ScenePack
public import OAI.NumberTheory.Langlands.BUP.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step
public import OAI.NumberTheory.Langlands.AF.Scales

/-! # Packed coefficient mint on a step -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open DG _root_.CategoryTheory

namespace Mint

variable {H J : Heart}

abbrev pull (Y : Mint J) (F : AF H.C J.C) : Mint H where
  metal := Y.metal
  lift := F.seq Y.lift

theorem Good.pull {Y : Mint J} {r} (y : Y.Good r)
    {F : AF H.C J.C} {s} (f : F.Scales s) (s0 : 0 < s) :
    (Y.pull F).Good (s*r) where
  metal := y.metal
  exact := fun _ _ _ _ _ a => y.exact (f.exact a)
  pos := mul_pos s0 y.pos
  mass X := by
    refine (y.mass (F X)).trans ?_
    rw [f.len_mul,mul_comm s r,mul_assoc]

theorem Good.pull_one {Y : Mint J} {r} (y : Y.Good r)
    {F : AF H.C J.C} (f : F.Scales 1) : (Y.pull F).Good r := by
  simpa only [one_mul] using y.pull f one_pos

end Mint

variable {I : Type} (U : UFrame I) [Serre.Available.{0}]
  {H : I → Heart} (Y : ∀ i, Mint (H i))

namespace Mint

abbrev pileBup := Metal.bup U (fun i => (Y i).metal)
abbrev pileMetal := Metal.pack U (fun i => (Y i).metal)

/-- Data for lifting a step to the packed metal. -/
structure Pile where
  lift : AF (Heart.step U H).C (pileMetal U Y).heart

namespace Pile

variable {U Y} (L : Pile U Y)

abbrev mint : Mint (Heart.step U H) where
  metal := pileMetal U Y
  lift := L.lift

-- through nested Step projections
set_option backward.isDefEq.lazyProjDelta false

/-- Calculation on chosen representatives. -/
structure Record where
  bulk (x : (Heart.step U H).C) :
    (pileBup U Y).Bulk (fun i => (Y i).up.obj (x.rep i))
  iso (x) :
    L.mint.up.obj x ≅ (pileBup U Y).ob ⟨_, bulk x⟩
  map (x x' : (Heart.step U H).C) (f : ∀ i, Mor (x.rep i) (x'.rep i)) :
    L.mint.up.map ((Heart.plan U H).map x x' f) ≫ (iso x').hom =
    (iso x).hom ≫ (pileBup U Y).q.h.map ((pileBup U Y).hom
      (X := ⟨_, bulk x⟩) (Y := ⟨_, bulk x'⟩) (fun i => (Y i).up.map (f i)))

structure Valid : Prop where
  good : L.mint.Good 1
  record : Nonempty L.Record

end Pile
end Mint

class PileLaw : Prop where
  pile {I : Type} (U : UFrame I) [U.CI] [Serre.Available.{0}]
    {H : I → Heart} (Y : ∀ i, Mint (H i)) :
    (∀ i, (Y i).Good 1) → ∃ L : Mint.Pile U Y, L.Valid

namespace Heart

/-- Edgewise clasp of a quiver diagram over hearts. -/
structure Clusters {G : Graph} {A : Ac.{0}} (E : AF A (step U H).C)
    (x : G.Rep A) (z : ∀ i, G.Rep (H i).C) where
  clasp (v) : Clasp E (x.obj v) (fun i => (z i).obj v)
  rel {v w} (e : G.edge v w) :
    (clasp v).Rel (clasp w) (x.map e) (fun i => (z i).map e)

end Heart

namespace Mint.Pile.Record

variable {U Y} {L : Mint.Pile U Y}
variable {G : Graph} {J : Heart} {E : AF J.C (Heart.step U H).C}
  {x : G.Rep J.C} {z : ∀ i, G.Rep (H i).C}

-- through nested Step projections
set_option backward.isDefEq.lazyProjDelta false

omit [Serre.Available] in
private theorem paste {A D : Type} [Category.{0} A] [Category.{0} D] (F : A ⥤ D)
    {X Y X' Y' : A} {f : X ⟶ Y} {g : X' ⟶ Y'} {i : X ⟶ X'} {j : Y ⟶ Y'}
    {U V : D} {k : F.obj X' ⟶ U} {l : F.obj Y' ⟶ V} {a : U ⟶ V}
    (p : f ≫ j = i ≫ g) (q : F.map g ≫ l = k ≫ a) :
    F.map f ≫ F.map j ≫ l = (F.map i ≫ k) ≫ a := by
  rw [← Category.assoc, ← Functor.map_comp, p, Functor.map_comp, Category.assoc, q,
    Category.assoc]

theorem issues (r : L.Record) (c : Heart.Clusters U E x z) :
    (pileBup U Y).Issues (fun i => (z i).post (Y i).up)
      (x.post (L.mint.pull E).up) := by
  let p : (pileBup U Y).RepBulk (fun i => (z i).post (Y i).up) :=
    fun v => r.bulk (c.clasp v).obj
  refine ⟨p.load,p.iso,?_⟩
  let e v : E (x.obj v) ≅ (c.clasp v).obj :=
    let a := (c.clasp v).iso
    ⟨a.hom,a.inv,a.hom_inv,a.inv_hom⟩
  apply Nonempty.map Iso.symm
  refine ⟨Graph.Rep.isoMk (fun v =>
    L.mint.up.mapIso (e v) ≪≫ r.iso (c.clasp v).obj) ?_⟩
  intro v w a
  have h : E.map (x.map a) ≫ (e w).hom =
      (e v).hom ≫ (c.clasp v).map (c.clasp w) (fun i => (z i).map a) :=
    (Heart.Clasp.rel_iff ..).mp (c.rel a)
  simp only
  change L.mint.up.map (E.map _) ≫ _ = _
  exact paste L.mint.up h
    (r.map (c.clasp v).obj (c.clasp w).obj (fun i => (z i).map a))

end Mint.Pile.Record
end OAI.NumberTheory.Langlands.LatticeModifications
