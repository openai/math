module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Climate
import OAI.NumberTheory.Langlands.DG.Induct
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Outfit

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

/-!
## Packing flakes in script vertices
-/

@[expose] public section

open _root_.CategoryTheory DG

section
variable {C : Type} [Category.{0} C] [Preadditive C] [Linear ℚ C]

/-- Predicates on individual cells, including shift. -/
def CutCells (p : C → ℤ → Prop) (X : (cpx C).Obj) : Prop :=
  ∀ i, p (X.cell i) (X.shift i)

def UpToCells (p : C → ℤ → Prop) (X : (cpx C).Obj) : Prop :=
  ∃ Y, CutCells p Y ∧ Nonempty (Y ≅ X)

variable {p : C → ℤ → Prop}
open scoped ZeroObject

lemma UpToCells.one {x n} (h : p x n) :
    UpToCells p ((cpx C).triCat.shift ((cpx.ι _).obj x) n) := by
  refine ⟨_, ?_, (tw.shift ((cpx.ι _).obj x) n).tri_iso⟩
  intro i
  change p x (0+n)
  rwa [zero_add]

lemma UpToCells.zero : UpToCells p (0 : (cpx C).Obj) := by
  let X : (cpx C).Obj := tw.zero _
  have : IsEmpty X.idx := inferInstanceAs (IsEmpty Empty)
  exact ⟨X, isEmptyElim, ⟨(tw.isZero_of_empty X).isoZero⟩⟩

lemma UpToCells.mid {X Y Z} (t : (cpx C).triCat.ext X Y Z)
    (x : UpToCells p X) (z : UpToCells p Z) : UpToCells p Y := by
  obtain ⟨X',x',⟨e⟩⟩ := x
  obtain ⟨Z',z',⟨e'⟩⟩ := z
  let s := tw.shift Z' (-1)
  have b : (cpx C).triCat.susp s.obj Z' := s.step (.refl Z')
  obtain ⟨f,_,h⟩ := (t.of_iso e.symm (.refl (show (cpx C).Obj from Y)) e'.symm).rot' b
  obtain ⟨f,rfl⟩ := (cpx C).π_surjective f
  let c := tw.coneOf f
  obtain ⟨i,_⟩ := TriCat.tri.cone_iso (C := (cpx C).triCat) c.tri h
  refine ⟨c.obj, ?_, ⟨i⟩⟩
  rintro (j|j)
  · change p (Z'.cell j) (Z'.shift j + -1 + 1)
    rw [neg_add_cancel_right]
    exact z' j
  · exact x' j

lemma pack_vertices (p : C → ℤ → Prop) (X : Diag seq (cpx C))
    (h : ∀ n, UpToCells p (X.ob n)) :
    ∃ Y : Diag seq (cpx C), (∀ n, CutCells p (Y.ob n)) ∧ Nonempty (Y ≅ X) := by
  exact repack (Strict.id _) (by rw [Strict.id_h]; infer_instance) (fun _ => CutCells p) X h

end

open Supply PIT

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
    {A : Face} {q : ℤ} {l u : Col → ℚ}

lemma flakes_cells {X : (cpx (Raw H v)).triCat.Obj} (x : Flakes A l u q X) :
    UpToCells (C := Raw H v) (fun a n =>
      (faceAt H A).Grown a.grain ∧ a.grain.width ∈ Set.Icc (-u) (-l) ∧ -n ≤ q) X := by
  unfold Flakes at x
  induction x with
  | zero => exact .zero
  | item hx =>
    obtain ⟨d,a,b,g,w,rfl⟩ := hx
    exact .one ⟨g,w,by simpa only [neg_neg]⟩
  | mid t _ _ x y => exact UpToCells.mid t x y

variable {B : Crate A} {D : DGCat.{0}} [Stable D]
    {j : Enh (cpx (Raw H v)) D} {P : Price D.triCat} {p : ℝ}
    {K X : Diag seq (cpx (Raw H v))}

lemma predicted_gold (dc : P.DirectComplete) (lo : B.Core (-l)) (hi : B.Core (-u))
    (f : K ⟶ X) (h : ∀ n, Flakes A l u q (K.ob n))
    (pred : Predict P p ((j.post seq).h.map f)) :
    Predicted j P p (B.Gold q) X := by
  obtain ⟨Y,g,⟨e⟩⟩ := pack_vertices _ K (fun n => flakes_cells (h n))
  refine ⟨Y,e.hom ≫ f, ⟨⟨⟨-u,hi,?_⟩,?_⟩,?_⟩,?_⟩
  · exact fun n i => (g n i).2.1.1
  · exact fun n i => ⟨(g n i).1, fun c hc =>
      ⟨(hi.2 c hc).1.trans_le ((g n i).2.1.1 c),
        ((g n i).2.1.2 c).trans_lt (lo.2 c hc).2⟩⟩
  · exact fun n i => (g n i).2.2
  · refine pred.iso dc ((j.post seq).h.mapIso e.symm) (.refl _) ?_
    intro n
    rw [← atV_comp, ← atV_comp, Iso.refl_hom, Category.comp_id, Functor.mapIso_hom,
      Iso.symm_hom, ← Functor.map_comp, Iso.inv_hom_id_assoc]

end

/-!
## Factor a dressed lot through a tilted site
-/

@[expose] public section

open _root_.CategoryTheory DG Supply PIT Filter

variable {I : Type} {M : Machine I}

namespace Parking.Spot

private lemma salvage {S : Store} {a b r : S.Region} (x : a ≤ r) (y : b ≤ r)
    (bank : S.Bank b) (fresh : Disjoint a b) :
    ∃ m, S.act m ⊤ ≤ r ∧ S.Agree a m 1 := by
  obtain ⟨n,hn⟩ := bank
  obtain ⟨m,e,f⟩ := S.glue (r := a) (m := 1) (n := n) (by
    rw [S.one_act]; exact fresh.mono_right ((S.act_mono _ le_top).trans hn))
  refine ⟨m, ?_, e⟩
  rw [← sup_compl_eq_top (x := a), S.act_sup, e _ le_rfl, S.one_act, f _ le_rfl]
  exact sup_le x (((S.act_mono _ le_top).trans hn).trans y)

variable {U : UFrame I} {r : Region M}

/-- Tilt fixes the bay containing dressed arrows. -/
def Echo (p : Spot U r) (t : Tilt U r) : Prop :=
  ∀ᶠ i in U.f, (M.bench i).S.Agree (p.bay i) (t.move i) 1

lemma echo (p : Spot U r) : ∃ t, Echo p t := by
  obtain ⟨m,h⟩ := U.eventually_exists.mp
    (((p.inside.and p.sub).and (p.bank.and p.fresh)).mono fun _ i =>
      salvage i.1.1 i.1.2 i.2.1 i.2.2)
  obtain ⟨x,y⟩ := eventually_and.mp h
  exact ⟨⟨m,x⟩,y⟩

end Parking.Spot

namespace Outfit

variable {H : Hedge M} {v : Viewer M} {s : Lot H} (o : Outfit s v)

def site : Site H where
  inv := Set.range (fun a => (o.obj a).grain)
  good := by
    rintro _ ⟨a,rfl⟩
    exact (o.obj a).grown
  small := by
    let := s.small.to_subtype
    have surj : Function.Surjective (fun x : s.goods => (⟨x.1,x.2⟩ : s.yard v)) := by
      rintro ⟨a,h⟩; exact ⟨⟨a,h⟩,rfl⟩
    let := surj.countable
    exact Set.countable_range _

variable (h : Hinged H v) (p : Parking.Spot H.st.U H.region)

def send : s.yard v ⥤ o.site.yard v where
  obj a := ⟨(o.obj a).grain, ⟨a,rfl⟩⟩
  map f := (o.lift h p).map f
  map_id := (o.lift h p).map_id
  map_comp := (o.lift h p).map_comp

instance : (o.send h p).Additive where
  map_add := (o.lift h p).map_add

variable {t : Tilt H.st.U H.region}

lemma factor (e : p.Echo t) :
    o.send h p ⋙ t.shift o.site.good = o.lift h p := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro a b f
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id ((o.lift h p).map f))).symm
  apply Yard.year_ext
  filter_upwards [t.year_shift o.site.good ((o.send h p).map f), o.stored h p f, e] with i g u v
  exact g.trans (u.fix v)

private lemma via {A B C : Type} [Category.{0} A] [Category.{0} B] [Category.{0} C]
    [Preadditive A] [Preadditive B] [Preadditive C] [Linear ℚ A] [Linear ℚ B] [Linear ℚ C]
    {f : A ⥤ B} {g : B ⥤ C} {k : A ⥤ C} [f.Additive] [g.Additive] [k.Additive]
    (e : f ⋙ g = k) (X) :
    (shuttleSeq g).obj ((shuttleSeq f).obj X) = (shuttleSeq k).obj X := by
  subst k; rfl

lemma sell (X) :
    ∃ t Y, o.site.push t Y = (shuttleSeq (o.lift h p)).obj X := by
  obtain ⟨t,e⟩ := p.echo
  exact ⟨t,_,via (o.factor h p e) X⟩

end Outfit

end

/-!
## From prefix outfits to lot sweeps
-/

@[expose] public section

open _root_.CategoryTheory DG Supply PIT Filter Parking

variable {I : Type} {M : Machine I} {H : Hedge M} {s : Lot H} {v : Viewer M}
    {D : DGCat.{0}}

structure Outfit.Retains (o : Outfit s v) (A : Face) : Prop where
  width (a) : (o.obj a).grain.width = a.grain.width
  face (a : s.yard v) : (faceAt H A).Grown a.grain → (faceAt H A).Grown (o.obj a).grain

/-- Given climate inventory guard, can schedule & dress on a full site and reboard. -/
def PrefixOutfits (j : Enh (cpx (Raw H v)) D) (h : Hinged H v) (A : Face) : Prop :=
  ∀ (s : Lot H) (w), s.High w → ∀ p : Spot H.st.U H.region,
    ∀ (g : I → Tokens) (c : ℕ → Col → ℚ), (∀ᶠ i in H.st.U.f, g i ⊆ (H.st.K i).tokens) →
      BatchSpare H.st.U g → (∀ n, A.supports (c n)) → Monotone c →
      ∃ G Z T, (∀ᶠ i in H.st.U.f, g i ⊆ G i) ∧
        PrefixSchedule H.st.U H.st.K A H.roles G c Z T ∧
        ∃ o : Outfit s v, o.site.Full (-w) G Z ∧ o.Retains A ∧
          Reboard j (s.visit v p) (o.lift h p)

variable {j : Enh (cpx (Raw H v)) D} {A : Face} {B : Crate A}
    {h : Hinged H v} {p : Spot H.st.U H.region}

lemma Outfit.Retains.packed {o : Outfit s v} (r : o.Retains A) (X)
    (a : B.Packed ((shuttleSeq (s.visit v p)).obj X)) :
    B.Packed ((shuttleSeq (o.lift h p)).obj X) := by
  obtain ⟨⟨w,hw,g⟩,f⟩ := a
  refine ⟨⟨w,hw, fun n i => ?_⟩, fun n i => ⟨?_,?_⟩⟩
  · exact le_trans (g n i) (r.width ((X.ob n).cell i)).ge
  · exact r.face ((X.ob n).cell i) (f n i).1
  · change B.inside (o.obj ((X.ob n).cell i)).grain.width
    rw [r.width]
    exact (f n i).2

private lemma below {w} (a : B.Core w) : A.supports (-w) :=
  fun c hc => by rw [Pi.neg_apply, a.1 c hc, neg_zero]

lemma PrefixOutfits.floats [Stable D] (k : PrefixOutfits j h A)
    {P θ} (c : Climate j A P θ) (dc : P.DirectComplete) (B : Crate A) :
    Lot.Floats j P B θ := by
  intro w hw r q gap s high X strong p
  obtain ⟨b,hb,lt⟩ := hw.smaller
  obtain ⟨c,g,supp,mono,allowed,spare,run⟩ :=
    c (-w) (-b) (below hw) (below hb) (fun i hi => neg_lt_neg (lt i hi))
      r q gap X strong
  obtain ⟨G,Z,T,sub,sched,o,full,retains,board⟩ := k s w high p g c allowed spare supp mono
  refine ⟨o.lift h p, inferInstance, board, retains.packed, fun V => ?_⟩
  obtain ⟨t,Y,e⟩ := o.sell h p V
  rw [← e]
  rintro ⟨i⟩
  obtain ⟨_,f,flakes,pred⟩ := run G sub Z T sched o.site full t Y ⟨i.symm⟩
  exact predicted_gold dc (by rwa [neg_neg]) (by rwa [neg_neg]) f flakes pred

end

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
