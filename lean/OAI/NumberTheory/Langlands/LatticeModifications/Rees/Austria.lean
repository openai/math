module
import OAI.NumberTheory.Langlands.Price.Scale
import OAI.NumberTheory.Langlands.Price.SplitCells
public import OAI.NumberTheory.Langlands.LatticeModifications.Pile
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Span
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Loop

/-!
Compatibility of pile records with a two-step ultraproduct rally. "Stair" is
the first diagonal map; the second pre-quotient stage supplies evaluations.
`Transit.chain` chooses both pile mints and obtains a sound Rally and Span,
as needed to transport a positive Rees pack.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees
open DG _root_.CategoryTheory

namespace Collect

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} (K : BUP U C)
  {S : Type} [SmallCategory S] (F : ∀ i, S ⥤ (C i).Obj)
  (l : ∀ X, K.Bulk (fun i => (F i).obj X))

@[instance_reducible]
def wrap (l : ∀ X, K.Bulk (fun i => (F i).obj X)) : S ⥤ K.pre.Obj where
  obj X := ⟨_, l X⟩
  map f := K.hom (fun i => (F i).map f)
  map_id X := K.pre_hom_ext fun i => by erw [K.eval_hom, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl
  map_comp f g := K.pre_hom_ext fun i => by
    erw [Functor.map_comp, K.eval_hom, K.eval_hom, K.eval_hom, Functor.map_comp]
    rfl

instance [Preadditive S] [∀ i, (F i).Additive] : (wrap K F l).Additive where
  map_add := K.pre_hom_ext fun i => by
    unfold wrap
    dsimp
    erw [Functor.map_add, K.eval_hom, K.eval_hom, K.eval_hom, Functor.map_add]
    rfl

lemma eval (i : I) : wrap K F l ⋙ (K.eval i).h = F i := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro X Y f
  change (K.eval i).h.map (K.hom (X := (wrap K F l).obj X) (Y := (wrap K F l).obj Y)
    (fun j => (F j).map f)) = 𝟙 _ ≫ (F i).map f ≫ 𝟙 _
  rw [K.eval_hom, Category.id_comp, Category.comp_id]


lemma combined {A B : S ⥤ K.pre.Obj}
    (h : ∀ i, Nonempty (A ⋙ (K.eval i).h ≅ B ⋙ (K.eval i).h)) :
    Nonempty (A ≅ B) := by
  let e i := (h i).some
  choose d hd using fun X => K.pre_iso_exists (X := A.obj X) (Y := B.obj X)
    fun i => (e i).app X
  refine ⟨NatIso.ofComponents d ?_⟩
  intro X Y f
  exact K.pre_hom_ext fun i => by
    rw [Functor.map_comp, Functor.map_comp, hd, hd]
    exact (e i).hom.naturality f

end Collect


namespace Collect
open CategoryTheory.Functor

lemma stitch {I : Type} {U : UFrame I} {C : DGCat.{0}} [Stable C] (K : BUP U (fun _ => C))
    {G : C ⟶ K.cat} (g : K.Exec (fun _ => 𝟙 C) G)
    {S : Type} [SmallCategory S]
    (A : S ⥤ C.Obj) (B : S ⥤ K.pre.Obj)
    (l : ∀ i, Nonempty (B ⋙ (K.eval i).h ≅ A)) :
    Nonempty (B ⋙ K.q.h ≅ A ⋙ G.h) := by
  obtain ⟨F,t,rfl⟩ := g
  obtain ⟨e⟩ : Nonempty (B ≅ A ⋙ F.h) := combined K fun i => by
    let d : F.h ⋙ (K.eval i).h ≅ 𝟭 _ :=
      isoWhiskerLeft _ (K.eval i).hArr.symm ≪≫
      (DMap.hComp F (K.small i)).symm ≪≫
      eqToIso (congrArg DMap.h (t i)) ≪≫ DMap.hId _
    exact ⟨(l i).some ≪≫ (rightUnitor _).symm ≪≫
      isoWhiskerLeft _ d.symm ≪≫ (associator ..).symm⟩
  exact ⟨isoWhiskerRight e _ ≪≫ associator .. ≪≫ isoWhiskerLeft _
    (isoWhiskerLeft _ (DMap.hMk K.q).symm ≪≫ (DMap.hComp F K.promote).symm)⟩

end Collect


namespace Train

variable {I : Type} {U : UFrame I}
  {H : Heart} {Y : Mint H}

abbrev hop (U : UFrame I) (H : Heart) [Serre.Available.{0}] :=
  Heart.step U (fun _ => H)

abbrev box (U : UFrame I) (Y : Mint H) := Mint.pileBup U (fun _ => Y)
abbrev mail (U : UFrame I) (Y : Mint H) := Mint.pileMetal U (fun _ => Y)
abbrev plan (U : UFrame I) (H : Heart) := stagePlan U H.C

abbrev spot (U : UFrame I) (Y : Mint H) (i : I) :=
  viewAF ((plan U H).eval i) ⋙ Y.up

variable [Serre.Available.{0}]

abbrev link (U : UFrame I) (Y : Mint H) := Mint.Pile U (fun _ => Y)

variable {L : link U Y} (r : L.Record)

include r in
lemma volume (X : (plan U H).Seq) : (box U Y).Bulk (fun i => (spot U Y i).obj X) :=
  r.bulk ((plan U H).q.obj X)

@[instance_reducible]
def accept (r : L.Record) :=
  Collect.wrap (box U Y) (spot U Y) (volume r)

lemma evaluate (i : I) : accept r ⋙ ((box U Y).eval i).h = spot U Y i :=
  Collect.eval ..

instance : (accept r).Additive := by
  unfold accept
  infer_instance


lemma post : Nonempty (viewAF (plan U H).q ⋙ L.mint.up ≅ accept r ⋙ (box U Y).q.h) := by
  refine ⟨NatIso.ofComponents (fun X => r.iso ((plan U H).q.obj X)) ?_⟩
  intro X Z f
  exact r.map ((plan U H).q.obj X) ((plan U H).q.obj Z)
    (fun i => ((plan U H).eval i).map f)


open CategoryTheory.Functor

include r in
lemma entry : Nonempty (viewAF (diagAF U H.C) ⋙ L.mint.up ≅ Y.up ⋙ (box U Y).diagonal.h) := by
  let F := viewAF (seqConst U H.C)
  have e : Nonempty ((F ⋙ accept r) ⋙ (box U Y).q.h ≅ Y.up ⋙ (box U Y).diagonal.h) := by
    refine Collect.stitch _ (Metal.matchesNow U (fun _ => Y.metal)).exec_diagonal _ _ ?_
    exact fun i => ⟨associator .. ≪≫ isoWhiskerLeft F (eqToIso (evaluate r i))⟩
  exact ⟨associator F (viewAF (plan U H).q) L.mint.up ≪≫ isoWhiskerLeft F (post r).some ≪≫
    (associator ..).symm ≪≫ e.some⟩


omit [Serre.Available]
lemma inStock {N : Metal} (n : N.Good) (X : N.heart) : Loop.ZeroPhase N X.val := by
  have e : (0 : ℤ) - (1/2 : ℝ) = -1/2 := by norm_num
  have h := n.integral.pure_of_band (X := X.val) (k := 0)
    (by rw [e]; exact X.property.1) (by rw [e]; exact X.property.2)
  rw [Int.cast_zero] at h
  exact h

lemma shows (y : Y.Good 1) : Rally.ShowsCards Y.up := by
  apply Rally.showsCards
  intro X Z W f g h
  unfold Mint.up
  exact Cuts.shortExact_iff.mp (y.exact h)

end Train

namespace Transit

open Train Loop

variable {H : Heart} {Y : Mint H}
  {I T : Type} (U : UFrame I) (V : UFrame T)

abbrev mid (U : UFrame I) (Y : Mint H) := mail U Y

abbrev last (Y : Mint H) := Metal.pack V (fun _ => mid U Y)

variable [BUP.Law] [V.CI]

abbrev pattern (Y : Mint H) :
    Rally (turf Y.metal) (turf (last U V Y)) :=
  rally (Metal.matchesNow V (fun _ => mid U Y)) (box U Y).diagonal.rep


/-- Shape of a rally for purposes of numerical comparison. -/
inductive Rails (M : Metal) : ∀ {N : Metal}, Rally (turf M) (turf N) → Prop where
  | mk {T : Type} {U : UFrame T} [U.CI] (L : Metal) (l : L.Good)
      {K : BUP U (fun _ => L.C)} (k : K.MatchesNow (fun _ => L.price))
      (F : Enh M.C L.C) (f : M.price.Display L.price F.h)
      (shows : (DMap.mk F).Shows M.price L.price 1) :
      Rails M (N := apex k) (rally k F)

lemma Rails.sound {M N : Metal} {e : Rally (turf M) (turf N)} (r : Rails M e) : e.Sound := by
  cases r with | mk _ _ k _ f _ => exact Loop.sound k f

theorem rails [U.CI] (y : Y.metal.Good) :
    Rails _ (pattern U V Y) := by
  have := (Metal.Good.shows_pack (U := U) y).display
  rw [Price.scale_one] at this
  refine .mk (mid U Y) (Metal.pack_good (fun _ => y)) _ _ this ?_
  rw [DMap.mk_rep]
  exact Metal.Good.shows_pack y

variable [Serre.Available.{0}] {U V}

omit [BUP.Law] [Serre.Available] in
private lemma plus (A : Mint H) : A.up.Additive := inferInstance

set_option backward.isDefEq.lazyProjDelta false in
theorem span {L : link U Y} {M : link V L.mint}
    (y : Y.Good 1) (l : L.Valid) (m : M.Valid) :
    (pattern U V Y).Span U V Y.up M.mint.up := by
  obtain ⟨s⟩ := m.record
  refine ⟨fun X => inStock y.metal (Y.lift X), inferInstanceAs Y.up.Additive,
    L.mint.up, accept s, plus L.mint,
    inferInstanceAs (accept s).Additive, ?_, ?_,
    shows l.good, entry l.record.some, ⟨(post s).some.symm⟩, ?_⟩
  · intro X
    exact inStock l.good.metal (L.mint.lift X)
  · intro X i
    exact inStock l.good.metal (L.mint.lift _)
  · intro i
    refine ⟨i, ⟨?_⟩⟩
    change spot V L.mint i ≅ accept s ⋙ ((box V L.mint).eval i).enh.h
    rw [Strict.enh_h]
    exact eqToIso (evaluate s i).symm


theorem chain [PileLaw] [U.CI] (y : Y.Good 1) :
    ∃ (R : Mint (hop V (hop U H))) (e : Rally (turf Y.metal) (turf R.metal)),
      R.Good 1 ∧ Rails _ e ∧ e.Span U V Y.up R.up := by
  obtain ⟨L,l⟩ := PileLaw.pile U (fun _ => Y) (fun _ => y)
  obtain ⟨M,m⟩ := PileLaw.pile V (fun _ => L.mint) (fun _ => l.good)
  exact ⟨M.mint, pattern U V Y, m.good, rails U V y.metal, span y l m⟩

end Transit
end OAI.NumberTheory.Langlands.LatticeModifications.Rees
