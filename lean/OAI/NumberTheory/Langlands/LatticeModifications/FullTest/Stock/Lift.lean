module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Packet
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Support
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.PackTest
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Raise
import OAI.NumberTheory.Langlands.TriCat.StableOrth
import OAI.NumberTheory.Langlands.Cube.Triangle
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Assemble
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Climb

/-!
# Advancement kernel: tiling natural deformation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open Cube DG

/-- A high 'booster' cube. -/
structure Booster {n} (S : Stock M) (X : Board M Idle n) : Prop where
  runs : S.book.Runs X
  tile : S.book.Tile X
  central {v w} (d : v ≤ w) : (X.map d).Uses S.U ⊥
  post (r) : ThinZone S.U r → ∃ f g,
    S.book.Go false (X.obj ⊥) 1 f ∧ S.book.Go false 1 (X.obj ⊥) g ∧
    (f.seq g).Same S.U (MX.id _ _) ∧ (g.seq f).Same S.U (MX.id _ _) ∧
    f.Uses S.U (Upper.Outside r)

lemma slide {x y p q : S.Packet}
    {f : MX M x.val.box y.val.box} (hf : S.book.Go false x.val y.val f)
    (a : Compatible x p)
    (b : Compatible x q)
    (c : Compatible y p)
    (d : Compatible y q)
    {r} (u : f.Uses S.U (Upper.Outside r)) (g : p ⟶ q) (v : (S.book.rep g).Uses S.U r) :
    S.book.arrow (pair a) _ (f.wr p.val.box) ≫ whisk c d g =
      whisk a b g ≫ S.book.arrow (pair b) _ (f.wr q.val.box) := by
  have h := S.book.go_rep g
  rw [← S.book.arrow_rep g, whisk_arrow _ _ h, whisk_arrow _ _ h]
  exact Program.arrow_square (go_wr hf _) (go_wr hf _) (go_wl h _) (go_wl h _)
    (u.interchange v (.of_forall fun _ => disjoint_compl_left))

namespace Booster

variable {n : ℕ} {X : Board M Idle n} (b : S.Booster X) (a : S.Ideal)

abbrev L := b.runs.cube

variable {C : Type} [SmallCategory C] (F : C ⥤ S.Packet)
  (d : ∀ v x, Compatible (b.L.obj v) (F.obj x))

@[implicit_reducible]
def wave : Vtx n ⥤ (C ⥤ S.Packet) where
  obj v := acted F (d v)
  map {v w} e := {
    app x := S.book.arrow _ _ ((X.map (Cube.le e)).wr _)
    naturality x y f := (slide (b.runs.go (Cube.le e)) (d v x) (d v y) (d w x) (d w y)
      ((b.central _).mono (.of_forall fun _ => bot_le))
      _ (uses (S.book.go_rep (F.map f)))).symm
  }
  map_id v := by
    ext x
    have e := (b.runs.comm.id v).wr (F.obj x).val.box
    rw [MX.wr_id] at e
    exact S.book.arrow_congr _ _ e
  map_comp {v w z} e f := by
    ext x
    symm
    refine (S.book.arrow_comp (go_wr (b.runs.go (Cube.le e)) _)
      (go_wr (b.runs.go (Cube.le f)) _)).trans ?_
    apply S.book.arrow_congr
    rw [← MX.wr_seq]
    exact (b.runs.comm.seq _ _).wr _

instance [Preadditive C] [F.Additive] (v) : ((b.wave F d).obj v).Additive :=
  inferInstanceAs (acted F (d v)).Additive

abbrev point (x) := b.wave F d ⋙ (evaluation _ _).obj x

abbrev act (x) := acted b.L (fun v => swap a (d v x))

@[implicit_reducible]
def iso (x) : b.point F d x ≅ b.act a F d x :=
  NatIso.ofComponents (fun v => braid a (d v x)) (fun {v w} e => by
    have h := b.runs.go (Cube.le e)
    change _ = _ ≫ whisk _ _ (S.book.arrow _ _ _)
    rw [whisk_arrow _ _ h]
    refine Program.arrow_square (go_wr h _) (go_wl h _)
      (rib_go _ (add_comm ..)) (rib_go _ (add_comm ..)) ?_
    erw [Rib.braid_left])

lemma rel (x) : S.test.rel (tot (b.act a F d x)) := by
  rw [act, ← b.runs.cube_wl (fun v => swap a (d v x))]
  exact ⟨_, _, _, b.tile.wl b.runs (F.obj x).ok, rfl⟩

end Booster

lemma thin_family {J : Type*} [Finite J] {p q : J → Batch M.N} (U : UFrame I)
    (f : ∀ j, MX M (p j) (q j)) :
    ∃ r, ThinZone U r ∧ ∀ j, (f j).Uses U r := by
  let := Fintype.ofFinite J
  choose r t u using fun j => MX.tiny (U := U) (f j)
  have h j : r j ≤ Finset.univ.sup r := Finset.le_sup (Finset.mem_univ j)
  refine ⟨_,?_,fun j => (u j).mono (.of_forall (h j))⟩
  exact Finset.sup_induction (.of_forall fun _ => Store.tiny_bot _)
    (fun _ h _ => Upper.thin_sup h) (fun j _ => .of_forall (t j))

namespace Booster

open cpx

variable {n : ℕ} {X : Board M Idle n} (b : S.Booster X) (a : S.Ideal)
  {C : Type} [SmallCategory C] [Preadditive C] [Linear ℚ C]
  (F : C ⥤ S.Packet) [F.Additive]
  (d : ∀ v x, Compatible (b.L.obj v) (F.obj x))

include a in
lemma base (Y : (cpx C).Obj) :
    Nonempty ((map ((b.wave F d).obj ⊥)).obj Y ≅ (map F).obj Y) := by
  obtain ⟨r,t,u⟩ := thin_family S.U (fun j : Y.idx × Y.idx =>
    S.book.rep (F.map (Y.d j.1 j.2)))
  obtain ⟨f,g,h,k,fg,gf,m⟩ := b.post r t
  let w (x) : pair (d ⊥ x) ≅ pair (one_com a (F.obj x)) :=
    Program.arrowIso (go_wr h _) (go_wr k _) (by
      erw [← MX.wr_seq, ← MX.wr_id]
      exact fg.wr _) (by
      erw [← MX.wr_seq, ← MX.wr_id]
      exact gf.wr _)
  refine ⟨permIso _ _ (.refl _) (fun _ => rfl)
    (fun i => w (Y.cell i) ≪≫ left a _) ?_⟩
  intro i j
  let p := Y.cell i
  let q := Y.cell j
  let l := F.map (Y.d i j)
  change ((w p).hom ≫ (left a (F.obj p)).hom) ≫ l =
    whisk (d ⊥ p) (d ⊥ q) l ≫ (w q).hom ≫ (left a (F.obj q)).hom
  have sq : (w p).hom ≫ whisk (one_com a _) (one_com a _) l =
      whisk (d ⊥ p) (d ⊥ q) l ≫ (w q).hom :=
    slide h _ _ _ _ m l (u (i,j))
  rw [Category.assoc, ← left_nat, ← Category.assoc, sq, Category.assoc]

include a in
lemma reach [RoofLaw] (Y : (cpx C).Obj) (p : S.Packet → Prop)
    (k : ∀ v ≠ ⊥, ∀ x, p (pair (d v x))) :
    S.test.Reach ((map F).obj Y) p := by
  have h (x) : S.test.null (tot (b.point F d x)) :=
    S.test.thick_null.toStable.via_iso ((totFunctor _ _).mapIso (b.iso a F d x).symm)
      (S.test.null_of_rel (b.rel a F d x))
  have r := @Test.reach_of_cube _ S.test _ _ _ _ _ _ Y p (b.wave F d)
    (fun v => inferInstanceAs ((b.wave F d).obj v).Additive)
    (fun i => h (Y.cell i)) (fun v hv i => k v hv (Y.cell i))
  exact r.pre (b.base a F d Y).some.inv (by infer_instance)

end Booster

end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

/-!
# Giant boosters and resolution
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Program Supply _root_.CategoryTheory
open Upper (Addr In Away)

variable {I : Type} {M : Machine I} {S : Stock M}

open Cube DG

/-- Booster compatible with context extension, with inventory. -/
structure Lift {n} (S : Stock M) (X : Board M Idle n) (A : Addr I) : Prop
    extends S.Booster X where
  holds : S.Holds A
  inside (v) : In S.s (X.obj v).box.use A
  parcel (v) : Parcel M S.s S.w.roles (X.obj v)
  width (v) : 0 ≤ (X.obj v).tag.width

section

variable (h : S.E.Basic)
  {l : Launch M Idle}
  (e : l.OK S.E S.w.roles ⊥)

include e

private lemma lic : l.Local S.E :=
  {e with support d := (e.support d).mono (.of_forall fun _ => bot_le)}

private lemma central {v w} (d : v ≤ w) :
    (l.convoy.board.map d).Uses S.U ⊥ := by
  rw [← MX.seq_id (l.convoy.board.map d), ← Rib.hom_inv (Upper.unitor l w),
    ← MX.assoc, ← Upper.unitor_nat]
  exact ((Upper.unitor l v).uses_hom.seq (e.support d)).seq (Upper.unitor l w).uses_inv

omit e in
private lemma hom_inv {p q k : Batch M.N} (r : Rib p q)
    {f : MX M q k} {g} (h : (f.seq g).Same S.U (MX.id _ _))
    (w : (g.seq f).Same S.U (MX.id _ _)) :
    ((r.hom.seq f).seq (g.seq r.inv)).Same S.U (MX.id _ _) ∧
    ((g.seq r.inv).seq (r.hom.seq f)).Same S.U (MX.id _ _) := by
  rw [MX.assoc, ← MX.assoc f, MX.assoc g, r.inv_hom_seq]
  refine ⟨((MX.Same.refl _).seq (h.seq (.refl r.inv))).trans ?_,w⟩
  rw [MX.id_seq, r.hom_inv]

include h

private lemma post {r} (t : ThinZone S.U r) :
    ∃ f g,
      S.book.Go false (l.convoy.board.obj ⊥) 1 f ∧ S.book.Go false 1 (l.convoy.board.obj ⊥) g ∧
      (f.seq g).Same S.U (MX.id _ _) ∧ (g.seq f).Same S.U (MX.id _ _) ∧
      f.Uses S.U (Upper.Outside r) := by
  obtain ⟨u⟩ := Upper.pedestal h (lic e) (.of_forall fun _ => sdiff_le)
    (Upper.bank_sdiff h.bank t)
  let r := Upper.unitor l ⊥
  have w : (l.convoy.board.obj ⊥).tag.width = 0 := by
    rw [Upper.tag_convoy, Upper.bot_tag]; rfl
  refine ⟨r.hom.seq u.f, u.g.seq r.inv, go w.le ?_, go w.ge ?_, ?_, ?_, ?_⟩
  · exact r.uses_hom.seq (u.uses.mono (.of_forall fun _ => sdiff_le))
  · exact (u.uses'.mono (.of_forall fun _ => sdiff_le)).seq r.uses_inv
  · exact (hom_inv (S := S) r u.fg u.gf).1
  · exact (hom_inv (S := S) r u.fg u.gf).2
  · exact r.uses_hom.seq (u.uses.mono (.of_forall fun _ => by rw [sdiff_eq]; exact inf_le_right))

omit h e in
private lemma level_mono {n} {v w : Vtx n} (d : v ≤ w) : level v ≤ level w := by
  refine Finset.sum_le_sum fun i _ => ?_
  have := d i
  cases e₁ : v i <;> cases e₂ : w i <;> simp_all
  exact (by decide : ¬ true ≤ false) this

private lemma lift_convoy (a : S.Ideal) (p : S.policy l.all) (g : S.Cord l.q l.fee)
    (nn : 0 ≤ l.fee.width) :
    S.Lift l.convoy.board l.all := by
  have c := Upper.candidate h (lic e)
  have ok (v) := S.E.ok_iff.mp (c.ok v)
  have inb (v) : In S.s (l.convoy.board.obj v).box.use l.all := by
    rw [Upper.use_convoy]
    exact .of_forall (Upper.use_all l v)
  have runs : S.book.Runs l.convoy.board := by
    refine ⟨fun v => ⟨.ofParcel (ok v), a.mono p (inb v)⟩, fun {v w} d => ?_, c.runs.comm⟩
    refine go ?_ ((central e d).mono (.of_forall fun _ => bot_le))
    rw [Upper.tag_convoy, Upper.tag_convoy]
    exact nsmul_le_nsmul_left nn (level_mono d)
  refine ⟨⟨runs, .root runs (.inr ⟨_, ?_, .inr ⟨_,g,rfl⟩, rfl⟩), central e, fun _ => post h e⟩,
    ⟨e.usage,p⟩, inb, ok, ?_⟩
  · exact ⟨fun m s => ⟨l.fee.year,c.motion m s⟩, c.sound.mono fun _ z k => (z k).1⟩
  · intro v
    rw [Upper.tag_convoy]
    exact nsmul_nonneg nn _

end

open Lab

lemma lift (h : S.E.Basic) (a : S.Ideal) (r : S.Spire)
    {B} (u : S.Used B) {P : Set (S.F → ℝ)} (k : P.Finite) :
    ∃ n, ∃ X : Board M Idle n, ∃ A, S.Lift X A ∧ Away S.s A B ∧
      ∀ x ∈ P, ∀ v ≠ ⊥, S.test.cone.Pos (x + qr (S.book.lab (X.obj v).tag)) := by
  obtain ⟨z,p,t⟩ := Upper.large S.test.cone P k
  obtain ⟨l,e,w,rfl,f,g⟩ := r z p B u
  refine ⟨_,_,_, lift_convoy h e a f g ?_, (Away.symm w), ?_⟩
  · intro c
    by_cases hc : c ∈ S.F
    · exact_mod_cast (show (0 : ℝ) ≤ (l.fee.width c : ℝ) from (p ⟨c,hc⟩).le)
    exact (e.width.supports c hc).ge
  · intro x hx v hv
    rw [Upper.tag_convoy]
    change S.test.cone.Pos (x + qr (level v • S.E.head.lab l.fee))
    rw [map_nsmul]
    exact t x hx _ (Upper.level_pos hv)

lemma label_pair {p q : S.Packet} (d : Compatible p q) :
    S.test.label (pair d) = S.test.label p + S.test.label q := rfl

theorem resolves [RoofLaw] (h : S.E.Basic) (a : S.Ideal) (r : S.Spire) :
    S.test.Resolves := by
  rintro p ⟨x,hx⟩
  rw [Test.resolvesOn_iff]
  intro Y
  let L := Set.range Y.cell
  have fin : L.Finite := Set.finite_range _
  obtain ⟨B,b,u⟩ := hold_set a L fin
  obtain ⟨_,X,A,e,w,t⟩ := lift h a r b.used
    (fin.image (fun q => qr (S.test.label q) - x))
  let f := e.toBooster
  have d (v) (q : FullDom (· ∈ L)) : Compatible (f.L.obj v) q.val :=
    compat a ((w.of (u _ q.ok)).symm.of (e.inside v)).symm
  refine f.reach a (FullDom.inc _) d (cpx.scope (· ∈ L) Y (fun i => ⟨i,rfl⟩)) p ?_
  intro v hv q
  apply hx
  rw [label_pair, map_add, add_sub_assoc, add_comm]
  exact t _ ⟨_, q.ok, rfl⟩ v hv

end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
