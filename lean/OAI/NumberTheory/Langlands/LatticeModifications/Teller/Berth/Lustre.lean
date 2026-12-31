module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth.Shine
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-!
# Relations for the seed relief maps
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth

open PIT Wall DG _root_.CategoryTheory _root_.Filter

private lemma face {A C : Type} [SmallCategory A] [SmallCategory C]
    {F : A ⥤ C} {x y z : A} {x' y' z' : C}
    {l : x' ⟶ F.obj x} {m : y' ⟶ F.obj y} {r : z' ⟶ F.obj z}
    {e : x ⟶ y} {f : y ⟶ z} {g : x ⟶ z}
    {a : x' ⟶ y'} {b : y' ⟶ z'} {c : x' ⟶ z'}
    (h : a ≫ m = l ≫ F.map e) (k : b ≫ r = m ≫ F.map f) (s : c ≫ r = l ≫ F.map g)
    (v : e ≫ f = g) :
    (a ≫ b) ≫ r = c ≫ r := by
  rw [Category.assoc,k,← Category.assoc,h,Category.assoc, ← F.map_comp,v,s]

namespace Exposure

variable {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {Q : Counter S σ} {M : Machine I}
    {b : Berth M D Q} {Y : Mint b.B.reader.heart}
    {Z : b.B.seeds.Rep (b.B.test.Rep Y.metal.C).Obj}
    {n : ℕ} [CastLaw] [RoofLaw] (u : b.Exposure Y Z) (h : b.On n)

include u h

/-- Any exposure; relations can be tested eventually. -/
lemma detects {x z} {f g : Z.obj x ⟶ Z.obj z} :
    b.B.test.Tail (fun p => ∀ (_ : b.B.roll.live x p) (r : b.B.roll.live z p),
      ((b.observe Y).map f).app p ≫ (u.window r).hom =
      ((b.observe Y).map g).app p ≫ (u.window r).hom) → f = g := by
  intro e
  have c := h.stocked.correct
  let P := b.B.test.portrait Y.metal
  have w : P.Clean := Test.clean c.rich.resolves
  have l x : P.Lit (Z.obj x) := w.lit c.positive (u.vertex _)
  apply w.faithful (l _) (l _)
  have t : ∀ᶠ p in P.high, _ := (e.and (c.tail x)).and (c.tail z)
  refine t.mono ?_
  rintro p ⟨⟨m,l⟩,r⟩
  exact (Iso.cancel_iso_hom_right _ _ (u.window r)).mp (m l r)

omit [Finite σ] [CastLaw] [RoofLaw] h in
lemma seen {x y} (e : b.B.seeds.edge x y) (p)
    (l : b.B.roll.live x p) (r : b.B.roll.live y p) :
    ((b.observe Y).map (Z.map e)).app p ≫ (u.window r).hom =
      (u.window l).hom ≫ Y.up.map (b.B.reader.map _ _ (b.B.edgeMX e p)) :=
  u.naturality e p l r

lemma triangle {x y z} (e : b.B.seeds.edge x y) (f : b.B.seeds.edge y z)
    (g : b.B.seeds.edge x z)
    (t : ∀ p, (b.B.edgeMX e p).seq (b.B.edgeMX f p) = b.B.edgeMX g p) :
    Z.map e ≫ Z.map f = Z.map g := by
  apply u.detects h
  apply (show b.B.test.Tail (b.B.roll.live y) from h.stocked.correct.tail y).mono
  intro p m l r
  rw [Functor.map_comp,NatTrans.comp_app]
  refine face (u.seen e p l m) (u.seen f p m r) (u.seen g p l r) ?_
  obtain ⟨a,v,d⟩ := h.stocked.verified.via
  have i := (d.seq (h.stocked.lit l) (h.stocked.lit m) (h.stocked.lit r)
    (h.stocked.cast.pass v.toAdmits e p l m)
    (h.stocked.cast.pass v.toAdmits f p m r)).2
  rw [t] at i
  exact i.symm

lemma identity {x} (e : b.B.seeds.edge x x)
    (t : ∀ p, b.B.edgeMX e p = MX.id _ _) :
    Z.map e = 𝟙 _ := by
  apply u.detects h
  refine ⟨0,?_⟩
  intro p _ l _
  obtain ⟨a,v,d⟩ := h.stocked.verified.via
  rw [u.seen e p l l,(b.observe Y).map_id,NatTrans.id_app, Category.id_comp,t,
    (d.id _ (h.stocked.lit l)).2]
  refine Eq.trans (congrArg ((u.window l).hom ≫ ·) (Y.up.map_id _)) (Category.comp_id _)

variable (x : b.B.grove.V) {a c d : D}
abbrev Slide (b : Berth M D Q) := (PIT.relief b.B.edict.head.eff).edge

abbrev slope (e : Slide b a c) : b.B.seeds.edge (x,a) (x,c) :=
  .vertical (G := b.B.grove.graph) x e

set_option backward.isDefEq.respectTransparency.types false in
omit u h [Finite σ] [CastLaw] [RoofLaw] in
lemma vertical_id (e : Slide b a c) (p) :
    b.B.edgeMX (slope x e) p = MX.id _ (b.B.plate (x,a) p.val).box := by
  suffices z : b.B.grove.mx _ (.vertical x e) = MX.id _ (b.B.grove.sheet (x,a)).box by
    unfold Playbill.edgeMX Playbill.stampMX
    erw [z,MX.wl_id,MX.wr_id]
    rfl
  funext i j k l
  cases k; cases l
  simp only [MX.id, Mat.id, Mat.rows, onlyAt]
  rfl

theorem rest (e : Slide b a a) : Z.map (slope x e) = 𝟙 _ :=
  u.identity h _ (vertical_id x e)

theorem cascade (e : Slide b a c) (f : Slide b c d) (g : Slide b a d) :
    Z.map (slope x e) ≫ Z.map (slope x f) = Z.map (slope x g) := by
  apply u.triangle h
  intro p
  let v : MX M (b.B.plate (x,a) p.val).box (b.B.plate (x,a) p.val).box :=
    b.B.edgeMX (slope x e) p
  change v.seq v = v
  rw [show v = MX.id _ _ from vertical_id x e p, MX.id_seq]

end Exposure
end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth
