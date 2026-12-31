module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Assessment
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Trail
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Rack.Realize
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# The rally specialization theorem

A team of positive triplet operations, with trails to a family of realizable
ones over the limit coefficients, is already realizable, and compares to it
on all compatible assessments. In particular we need not construct
realizations functorially in the trail index nor the limiting process.

* Restrict all trails to any one row in either variable. These are additive
  negative-orthogonal data, hence lift as far as **free** stable extensions.
* Compare on each relation complex for the row. On this complex we have
  domination of sine-ranks at each spot by lifting trails (`Trail`); and zero
  value at the top. Thus the row relations already hold by the toll hypothesis.
* Hence full pack realizability, by row detection.
* Now compare **these** realizations along each trail. Domination persists
  to the limit on compatible assessments.

Variant of the Rees specialization method used in the manuscripts.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open _root_.CategoryTheory Limits DG


variable {S : Type} [SmallCategory S] [Preadditive S] [Linear ℚ S]
  {D : DGCat.{0}} [Stable D] {r : Rack S}
  {src dst : Turf} {e : Rally src dst} {J : Type}

lemma atGens_clear [MoritaLaw] :
    Clear (cpx S ⇉ D).triCat (atGens D) where
  ff := atGens_quietFF
  exact x := by
    intro F G H a b h
    simp only [Functor.comp_map, evaluation_obj_map, atGens_app]
    exact (vert D ((cpx.ι S).obj x)).exact h

namespace Rally

section Row
variable [MoritaLaw]

/-- Any complex killed over the limit is also killed at the source when
testing free stable realizations along positive trails. -/
private lemma raw (s : e.Sound)
    {f : J → S ⥤ src.D.Obj} (p : ∀ j, Pos (f j)) (a : ∀ j, (f j).Additive)
    {j} {g : S ⥤ e.pre.D.Obj}
    (tr : ∀ i,
      Trail (fun k => f k ⋙ e.stair.h) (f j ⋙ e.stair.h) (g ⋙ (e.spot i).h))
    {F : Enh (cpx S) src.D} {G : Enh (cpx S) e.pre.D}
    (hF : (atGens _).obj F = f j) (hG : (atGens _).obj G = g)
    {U} (hz : IsZero (e.top.ob (G.ob U))) : IsZero (F.ob U) := by
  have pl k := s.stair.post (p k)
  obtain ⟨P,h⟩ := s.toll
  refine h _ _ hz fun i => ?_
  have stair : (atGens _).obj (e.stair.comp F) = f j ⋙ e.stair.h := by
    rw [atGens_post,hF]
  have spot : (atGens _).obj ((e.spot i).comp G) = g ⋙ (e.spot i).h := by
    rw [atGens_post,hG]

  have al : ∀ k, ∃ L, Nonempty ((atGens _).obj L ≅ f k ⋙ e.stair.h) := by
    intro k
    obtain ⟨L,eql⟩ := cpx.enhance _ (Pos.quiet s.part_pos (pl k) (pl k))
    exact ⟨L,⟨eqToIso eql⟩⟩
  have b := (tr i).below atGens_clear s.part_pos pl al (eqToIso stair) (eqToIso spot)
  exact (b _ _ (vert _ U).exact P).rank

private lemma row {K : Shape} {c : Curtain S K} {d : S → Prop}
    (v : c.Resolves d) (s : e.Sound) {f : J → FullDom d ⥤ src.D.Obj}
    (p : ∀ j, Pos (f j)) (a : ∀ j, (f j).Additive)
    {g : FullDom d ⥤ e.pre.D.Obj} (pg : Pos g) (ag : g.Additive)
    {j} (tr : ∀ i,
      Trail (fun k => f k ⋙ e.stair.h) (f j ⋙ e.stair.h) (g ⋙ (e.spot i).h))
    (top : c.Possible d (g ⋙ e.top.h)) :
    c.Possible d (f j) := by
  obtain ⟨_,r⟩ := v
  have pt := s.top.post pg
  have q := Pos.quiet s.src_pos (p j) (p j)
  obtain ⟨F,hF⟩ := cpx.enhance _ q
  obtain ⟨G,hG⟩ := cpx.enhance _ (Pos.quiet s.pre_pos pg pg)
  change (atGens _).obj G = _ at hG
  have ht : (atGens _).obj (e.top.comp G) = g ⋙ e.top.h := by
    rw [atGens_post,hG]
  refine ((r _).kills_iff (F := F) q (eqToIso hF)).2 fun U hU =>
    raw s p a tr hF hG ?_
  exact ((r _).kills_iff (Pos.quiet s.dst_pos pt pt) (eqToIso ht)).1 top U hU

end Row

variable {f : J → r.trip ⥤ src.D.Obj} {g : J → r.Pack dst.D}

namespace Team

lemma possible [MoritaLaw] (t : e.Team r f g) (v : r.Valid) (s : e.Sound) (j) :
    r.Possible (f j) := by
  have p k : Pos (f k) := t.pos k
  obtain ⟨h,ph,mh,⟨iso⟩,tr⟩ := t.reach j
  have ok : r.Possible (h ⋙ e.top.h) := ⟨_,⟨iso.symm⟩⟩
  refine v.of_rows (Pos.quiet s.src_pos (p j) (p j)) (t.multi j) ?_ ?_
  · intro b
    let u := Trip.rowX r.x.d r.y.d b
    exact row (v.1.room.resolves _) s (f := fun k => u ⋙ f k)
      (fun k _ => p k _) (fun k => (t.multi k).addX _)
      (g := u ⋙ h) (fun _ => ph _) (mh.addX _)
      (fun i => (tr i).trail.restrict u)
      (ok.rowX b)
  · intro b
    let u := Trip.rowY r.x.d r.y.d b
    exact row (v.2.room.resolves _) s (f := fun k => u ⋙ f k)
      (fun k _ => p k _) (fun k => (t.multi k).addY _)
      (g := u ⋙ h) (fun _ => ph _) (mh.addY _)
      (fun i => (tr i).trail.restrict u)
      (ok.rowY b)

end Team
end Rally


lemma Clear.survey {C : DGCat.{0}} [Stable C]
    {I X : Type} [SmallCategory I] [SmallCategory X] [Preadditive X] [Linear ℚ X]
    {K : Shape} {c : Curtain X K} {d : I → X → Prop}
    {E : C.Obj ⥤ I ⥤ (K ⤇ D).Obj} (h : Clear C.triCat E) (v : c.Room d) :
    Clear C.triCat (E ⋙ c.survey d D) where
  ff := v.quietFF.comp E fun x y q => h.ff (x := x) (y := y) (v.quiet q)
  exact a := by
    intro F G H f g t
    simp only [Functor.comp_map, evaluation_obj_map, Curtain.survey_app]
    exact (vert D (c.vertex a.x)).exact (h.exact a.s t)

lemma Aisle.Valid.clear [MoritaLaw] {a : Aisle S} (v : a.Valid) :
    Clear (cpx S ⇉ a.K ⤇ D).triCat (a.glance D) :=
  atGens_clear.survey v.room

namespace Rack

abbrev table (r : Rack S) (D : DGCat.{0}) [Stable D] :=
  (cpx S ⇉ r.pair D).triCat

lemma Valid.clear [MoritaLaw] (v : r.Valid) :
    Clear (r.table D) (r.glance D) := by
  unfold glance
  rw [reify_eq_survey]
  unfold survey
  have := (v.1.clear (D := r.y.K ⤇ D)).survey (c := r.y.curtain)
    (C := cpx S ⇉ r.pair D) v.room
  exact this

lemma corner {F G : r.Pack D} (h : Below (r.table D) F G) (x t)
    (A : Assay r.y.K D) :
    Dominated A.price (A.read.ob ((F.ob x).ob t)) A.price (A.read.ob ((G.ob x).ob t)) :=
  h _ _ (TriCat.Exact.comp (vert _ x).exact
      (TriCat.Exact.comp (vert _ t).exact A.read.exact)) A.price

end Rack

namespace Rally

open Filter

private lemma of_stage
    {F : r.Pack src.D} {G : r.Pack e.pre.D}
    (b : ∀ i, Below (r.table _) (r.transform F e.stair) (r.transform G (e.spot i))) :
    e.Leads F (r.transform G e.top) :=
  fun x t => ⟨_,⟨Iso.refl _⟩,fun i => Rack.corner (b i) x t⟩

lemma Leads.iso {F : r.Pack src.D} {G H : r.Pack dst.D}
    (l : e.Leads F G) (i : G ≅ H) : e.Leads F H := by
  intro x t
  obtain ⟨w,⟨k⟩,j⟩ := l x t
  exact ⟨w,⟨k ≪≫ (vert _ t).h.mapIso ((vert _ x).h.mapIso i)⟩,j⟩

namespace Team

variable [MoritaLaw] {f : J → r.trip ⥤ src.D.Obj} {g : J → r.Pack dst.D}

lemma leads (t : e.Team r f g) (v : r.Valid) (s : e.Sound)
    {j} {F : r.Pack src.D} (u : (r.glance _).obj F ≅ f j) :
    e.Leads F (g j) := by
  obtain ⟨h,ph,mh,⟨iso⟩,tr⟩ := t.reach j
  have ps i := (s.spot i).post ph
  have pl k := s.stair.post (t.pos k)
  have al k := (t.possible v s k).post e.stair

  -- The pack over Pre exists by detection.
  obtain ⟨G,⟨w⟩⟩ := v.of_detect (Pos.quiet s.pre_pos ph ph) mh e.spot
    (fun _ => s.test) (fun i => Pos.quiet s.part_pos (ps i) (ps i))
    (fun i => (tr i).trail.possible v.clear s.part_pos pl al)

  -- Its top recovers the destination pack.
  let wt : (r.glance _).obj (r.transform G e.top) ≅ h ⋙ e.top.h :=
    eqToIso (r.glance_post _ _) ≪≫ Functor.isoWhiskerRight w _
  have pt := s.top.post ph
  obtain ⟨k,_⟩ := v.quietFF.iso
    ((Pos.quiet s.dst_pos pt pt).of_iso wt.symm iso) (wt ≪≫ iso)

  let := s.ne
  refine (of_stage ?_).iso k
  intro i
  exact (tr i).trail.below v.clear s.part_pos pl al
    (eqToIso (r.glance_post _ _) ≪≫ Functor.isoWhiskerRight u _)
    (eqToIso (r.glance_post _ _) ≪≫ Functor.isoWhiskerRight w _)

end Team
end Rally

theorem rallyLaw [MoritaLaw] : RallyLaw where
  transfer v s t j :=
    ⟨t.possible v s j,fun _ h => t.leads v s h.some⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
