module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Vein
public import OAI.NumberTheory.Langlands.AG.GD.FF
import OAI.NumberTheory.Langlands.AG.EQCDescent
import OAI.NumberTheory.Langlands.AG.PicEquivalence
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
import OAI.NumberTheory.Langlands.AG.SchemeFpqc
import Mathlib.RingTheory.LocalProperties.Reduced

/-!
# Vein descent on changes of atlas

A vein descends along a fully faithful map of groupoids surjective on
objects for the Zariski topology. In particular, this lets us use veins
across roofs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

variable {k : Type} [CommRing k] {X Y : Space k}
  {G : GD X} {H : GD Y} {f : X ⟶ Y} {F : GD.Map G H f}

private lemma pull_split (hff : F.FF) (hf : FpqcSurj f) :
    ∃ inv : EPic G →+ EPic H,
      Function.LeftInverse (RealCoeff.map inv) (EPicR.pull F) := by
  have := hff.pull_isEquivalence hf
  let e := AddEquiv.ofBijective _ (EPic.pull_bijective F)
  refine ⟨e.symm, ?_⟩
  unfold EPicR.pull
  intro x
  induction x using RealCoeff.inductionOn with
  | of' x => rw [RealCoeff.map_of,RealCoeff.map_of]; exact congrArg RealCoeff.of (e.symm_apply_apply x)
  | add _ _ h i => rw [map_add,map_add,h,i]
  | smul _ _ h => rw [map_smul,map_smul,h]

namespace Notch

private lemma desc_sec (n : Notch G) (h : n.Valid)
    (L : ELine H) [(EQC.pull F).IsEquivalence]
    (e : (L.pull F).sheaf ≅ n.line.sheaf) :
    ∃ s, L.sheaf.InvariantSec s ∧ s.pull f = QC.Sec.map e.inv.hom n.sec := by
  let r : EQC.unit G ⟶ n.line.sheaf := ⟨n.sec.hom, by
    intro A x y a ha v
    change (v : A) • n.sec.eval y = n.line.sheaf.act ha ((v : A) • n.sec.eval x)
    rw [map_smul,h.invariant ha]⟩
  obtain ⟨q,hq⟩ : ∃ q : EQC.unit H ⟶ L.sheaf, (EQC.pull F).map q = r ≫ e.inv :=
    ⟨_,Functor.map_preimage _ _⟩
  refine ⟨QC.Sec.ofHom q.hom, fun _ _ _ _ ha => (q.app_act ha 1).symm, ?_⟩
  rw [← QC.Sec.ofHom_hom (QC.Sec.map ..), QC.Sec.hom_map]
  exact congrArg (fun w => QC.Sec.ofHom w.hom) hq

private lemma descend (n : Notch G) (h : n.Valid)
    (hff : F.FF) (hf : FpqcSurj f) :
    ∃ m : Notch H, m.Valid ∧ EPicR.pull F m.cls = n.cls ∧
      ptMap f ⁻¹' m.sec.nonvanishing = n.sec.nonvanishing ∧
      ∀ A x, m.price A (f.app x) = n.price A x := by
  have := hff.pull_isEquivalence hf
  obtain ⟨L,⟨e⟩⟩ := ELine.exists_descEquiv F n.line
  let e' : (L.pull F).sheaf.val ≅ n.line.sheaf.val := (EQC.forget G).mapIso e
  obtain ⟨s,hs,he⟩ := desc_sec n h L e
  let m : Notch H := ⟨L,s,n.rate⟩
  change (m.pull F).sec = _ at he
  refine ⟨m,⟨h.pos,h.rat,hs⟩,?_,?_,?_⟩
  · rw [← m.cls_pull]
    exact congrArg (fun x => n.rate • RealCoeff.of x) (ELine.cls_eq e)
  · rw [← m.nonvanishing_pull F, he]
    exact n.sec.nonvanishing_map_iso e'.symm
  · intro A x
    obtain ⟨t⟩ := QC.Line.Frame.nonempty (m.pull F).line.val x
    rw [← m.price_pull F, price_eq _ _ _ t, n.price_eq _ _ (t.transport e'), he]
    rfl

end Notch

namespace Tine

variable {s : Set X.Pt} {t : Set Y.Pt}

/-- On a reduced-algebra point, we lift Zariski locally, still
over reduced algebras. -/
private lemma loc_reduced (hf : ZarSurj f)
    (hst : s = ptMap f ⁻¹' t)
    {A : CommAlgCat.{0} k} [IsReduced A] (y : Y A) (hy : ∀ p, point y p ∈ t) :
    FLocal A fun φ => ∃ x, (X.red s).mem x ∧ f.app x = Y.map φ y := by
  apply ZLocal.fpqc
  intro p
  obtain ⟨a,hp,h⟩ := hf y p
  obtain ⟨x,hx⟩ := h _ (isUnit_toAway a)
  have : IsReduced (AwayAlg a) := inferInstanceAs (IsReduced (Localization (Submonoid.powers a)))
  have hm : (X.red s).mem x := (mem_red_iff x).mpr fun q => by
    rw [hst,Set.mem_preimage,ptMap_point,hx,point_map]
    apply hy
  refine ⟨a,hp,?_⟩
  intro B φ hφ
  obtain ⟨ψ,rfl⟩ := exists_liftAway _ φ hφ
  exact ⟨X.map ψ x,(X.red s).map _ hm,by rw [f.naturality,hx,Y.map_comp]⟩

private lemma restrict_surj (hf : ZarSurj f) (h : Set.MapsTo (ptMap f) s t)
    (hst : s = ptMap f ⁻¹' t) :
    FpqcSurj (restrict f h) := by
  rintro A ⟨y,hy⟩
  refine ((AG.mem_red _).mp hy).bind ?_
  rintro B φ ⟨C,_,z,hz,ψ,e⟩
  refine ((loc_reduced hf hst z hz).base ψ).mono ?_
  rintro D σ ⟨x,hx,hx'⟩
  refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
  change f.app x = Y.map _ y
  rw [hx',Y.map_comp,e,Y.map_comp]

private lemma restrict_ff (hff : F.FF) (h : Set.MapsTo (ptMap f) s t) :
    (restrictMap F h).FF := by
  refine GD.Map.FF.of_trans ?_ (H.ff_restrict _)
  exact (G.ff_restrict _).trans hff

end Tine

namespace Vein

open Langlands

/-- Arrow map surjective via fullness, locally. -/
private lemma arr_surj (hff : F.FF) (hf : FpqcSurj f) :
    FpqcSurj F.arr := by
  intro A a
  refine ((hf (H.src.app a)).and (hf (H.tgt.app a))).mono ?_
  rintro B φ ⟨⟨x,hx⟩,y,hy⟩
  have ha : H.Edge (H.arr.map φ a) (f.app x) (f.app y) :=
    ⟨(H.src.naturality ..).trans hx.symm,(H.tgt.naturality ..).trans hy.symm⟩
  obtain ⟨b,-,hb⟩ := hff.surj ha
  exact ⟨b,hb⟩

/-- Any two points over the same point are related. -/
private lemma pt_equiv (hff : F.FF) (x y : X.Pt) (e : ptMap f x = ptMap f y) :
    ∃ a : G.arr.Pt, ptMap G.src a = x ∧ ptMap G.tgt a = y := by
  obtain ⟨p,rfl,rfl⟩ := (pb.isPullback f f).exists_pt x y e
  cases p with
  | point A z q =>
    let u := (pb.fst f f).app z
    let v := (pb.snd f f).app z
    have huv : f.app u = f.app v :=
      congrArg (fun w : pb f f ⟶ Y => w.app z) (pb.condition ..)
    have hh := H.edge_id (f.app u)
    obtain ⟨a,⟨ha,hb⟩,-⟩ := hff.surj
      (show H.Edge _ _ (f.app v) from ⟨hh.1,hh.2.trans huv⟩)
    exact ⟨point a q, by rw [ptMap_point,ha]; rfl, by rw [ptMap_point,hb]; rfl⟩

variable {β : Type*} [PartialOrder β] {v : Vein G β}

private lemma sig_desc (h : v.Valid) (hff : F.FF) (hf : FpqcSurj f) :
    ∃ s : Y.Pt → β, ∀ x, s (ptMap f x) = v.sig x := by
  choose g hg using hf.pt
  refine ⟨v.sig ∘ g, fun x => ?_⟩
  obtain ⟨a,ha,rfl⟩ := pt_equiv hff _ _ (hg (ptMap f x))
  rw [Function.comp_apply, ← ha]
  exact le_antisymm
    ((h.stable _ (Set.mem_range_self ..) a).mpr le_rfl)
    ((h.stable _ (Set.mem_range_self ..) a).mp le_rfl)

open Tine

private lemma stamp_desc (h : v.Valid) (hff : F.FF) (hf : ZarSurj f)
    (l : EPicR H) (hl : EPicR.pull F l = v.horiz)
    (s : Y.Pt → β) (hs : ∀ x, s (ptMap f x) = v.sig x)
    (b : β) (hb : b ∈ Set.range v.sig) :
    ∃ n : Notch (H.restrict (Y.red {y | s y ≤ b}).ι),
      n.Valid ∧ n.cls = EPicR.pull (H.restrictMap _) l ∧
      n.sec.nonvanishing = ptMap (Y.red _).ι ⁻¹' {y | s y = b} ∧
      ∀ (A : ValEnv k) (x : X A.R)
        (y : (Y.red {y | s y ≤ b}).space A.R), y.val = f.app x →
        v.sig (point x ⊥) = b → n.price A y = v.pay A x := by
  have he : v.lower b = ptMap f ⁻¹' {y | s y ≤ b} := by ext; simp [hs,lower]
  have hr : Set.MapsTo (ptMap f) (v.lower b) {y | s y ≤ b} := he.subset
  have hf' := restrict_surj hf hr he
  have hff' := restrict_ff hff hr
  obtain ⟨n,hn,hcls,hnz,hprice⟩ := Notch.descend _ (h.valid b hb) hff' hf'
  refine ⟨n,hn,?_,?_,?_⟩
  · obtain ⟨_,hi⟩ := pull_split hff' hf'
    apply hi.injective
    rw [hcls,restrict_pull,hl,h.cls]
  · ext y
    obtain ⟨x,rfl⟩ := hf'.pt y
    rw [← Set.mem_preimage,hnz,h.nonvanishing]
    simp only [Set.mem_preimage,Set.mem_ofPred_eq,restrict_pt,hs]
  · intro A x y hy hx
    let x' : (X.red (v.lower b)).space A.R := ⟨x,h.mem A x hx⟩
    have e : y = (restrict f hr).app x' := Subtype.ext hy
    rw [e,hprice,v.pay_eq A x b hb x' rfl hx]

lemma Valid.descend (h : v.Valid) (hff : F.FF) (hf : ZarSurj f)
    (l : EPicR H) (hl : EPicR.pull F l = v.horiz) :
    ∃ w : Vein H β, w.Valid ∧ w.horiz = l ∧
      (∀ x, w.sig (ptMap f x) = v.sig x) ∧
      (∀ A x, w.pay A (f.app x) = v.pay A x) := by
  obtain ⟨s,hs⟩ := sig_desc h hff hf.fpqc
  have sub : Set.range s ⊆ Set.range v.sig := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := hf.fpqc.pt y
    rw [hs]
    exact Set.mem_range_self ..
  choose n hn hc hnz hp using (fun b hb => stamp_desc h hff hf l hl s hs b (sub hb))
  let w : Vein H β := ⟨s,l,n⟩
  have he b : ptMap f ⁻¹' w.lower b = v.lower b := by ext; simp [w,hs,lower]
  have hw : w.Valid := by
    refine ⟨?_,h.finite.subset sub,?_,?_,hn,hc,hnz⟩
    · obtain ⟨g,hg⟩ := pull_split hff hf.fpqc
      change RealCoeff.Rational l
      rw [← hg l,hl]
      exact h.rational.map g
    · intro b hb
      apply hf.fpqc.joint.isClosed
      intro _
      rw [he]
      exact h.closed b (sub hb)
    · intro b hb a
      obtain ⟨a,rfl⟩ := (arr_surj hff hf.fpqc).pt a
      have hs' : G.Stable (ptMap f ⁻¹' w.lower b) := by rw [he]; exact h.stable b (sub hb)
      rw [F.pt_src,F.pt_tgt]
      exact hs' a
  refine ⟨w,hw,rfl,hs,fun A x => ?_⟩
  have hb := Set.mem_range_self (f := w.sig) (point (f.app x) ⊥)
  rw [w.pay_eq A (f.app x) _ hb ⟨_,hw.mem A _ rfl⟩ rfl rfl]
  exact hp _ hb A x _ rfl (hs (point x ⊥)).symm

end Vein
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
