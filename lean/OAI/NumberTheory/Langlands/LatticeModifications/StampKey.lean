module

public import OAI.NumberTheory.Langlands.LatticeModifications.Relative
public import OAI.NumberTheory.Langlands.LatticeModifications.Bounded
import OAI.NumberTheory.Langlands.LatticeModifications.LatPerfect

/-! # Inverse translation of markers -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E} {u v w : List (Step n E)}
    {a b : ℕ} {t t' l l' s s' : ℕ∞}
    {A B : CommAlgCat.{0} k} {X Y : Space k}

namespace J

/-- Can shift a key of precision t by j, retaining precision t'. -/
def Stamp (j : J p k n σ) (t t' : ℕ∞) : Prop :=
  ∃ d : ℕ, j.gauge.Bounded d ∧ t' + d + d ≤ t

omit [Finite E] in
lemma stamp_one (e : t' ≤ t) : Stamp (1 : J p k n σ) t t' :=
  ⟨0,by simp,by simpa⟩

end J
namespace uBranch

variable {j : J p k n σ} (h : j.Stamp t t')

def stampJet (j : J p k n σ) (t : ℕ∞) (A : CommAlgCat.{0} k) : isoJet p k n E t A :=
  ofGauge t (latSpace.std p n E A) (J.point A j)

lemma map_stampJet (φ : A ⟶ B) :
    (isoJet ..).map φ (stampJet j t A) = stampJet j t B := by
  simp only [stampJet,map_ofGauge,J.point_map,latSpace.map_std]

lemma key_src (d : uBranch p k σ w t l A) :
    (src ..).app d.val.2.2 = latSpace.std p n E A := by
  refine ZariskiSep.eq_of_locEq ((locally_witness d.property).mono ?_)
  rintro B φ ⟨x,g,w⟩
  rw [← Hom.naturality,latSpace.map_std]
  exact (congrArg (src ..).app w.key).trans (src_ofGauge ..)

omit [Finite E] in
lemma fx_point (j : J p k n σ) :
    fx σ (J.point A j) = J.point A j := by

  rw [fx, ← j.point_map (unitMap A),Hom.naturality]
  congr 1
  rw [J.point_eq]
  rw [← fx,fx_pt,J.ghost_fixed]

include h

lemma stampCan (d : uBranch p k σ w t l A) :
    CanShift t' d.val.2.2 ((tgt ..).app (stampJet j t' A)) := by
  obtain ⟨a,ha,e⟩ := h
  refine ⟨a,?_,e⟩
  rw [key_src,stampJet,tgt_ofGauge]
  exact (latSpace.within_translate j A ha).symm

def stampData (d : uBranch p k σ w t l A) :
    dataSpace p k σ w t' l A :=
  (d.val.1,(marked.translate j⁻¹ w).app d.val.2.1,
    castAfter (stampJet j t' A) d.val.2.2 (stampCan h d))

lemma map_stampData (φ : A ⟶ B) (d : uBranch p k σ w t l A) :
    (dataSpace ..).map φ (stampData h d) =
      stampData h ((uBranch ..).map φ d) := by
  refine Prod.ext rfl (Prod.ext ((marked.translate ..).naturality ..).symm ?_)
  change (isoJet ..).map φ (castAfter ..) = castAfter ..
  simp only [map_castAfter,map_stampJet]
  rfl

lemma witness_stampData {d : uBranch p k σ w t l A} {x g} (hw : Witness d.val x g) :
    Witness (stampData h d) (J.point A j⁻¹ * x) g := by
  have hf : fx σ (J.point A j⁻¹ * x) = J.point A j⁻¹ * fx σ x := by
    rw [fx,(ghostGauge.isHom_F ..).mul,← fx,fx_point]
  constructor
  · exact hw.clutch
  · simp only [stampData,stampJet,hw.key,castAfter_ofGauge,mul_inv_rev,map_inv,inv_inv]

  · rw [hf]
    simp only [stampData,stampJet,hw.mark,castAfter_ofGauge,mul_inv_rev,map_inv,inv_inv,mul_assoc]
  · rw [hf,Gr.Ac.mul_act]
    exact congrArg ((chain.ghostAc ..).act (J.point A j⁻¹)) hw.path
  · rw [Gr.Ac.mul_act]
    exact congrArg ((latSpace.ghostAc ..).act (J.point A j⁻¹)) hw.endpoint

lemma mem_stampData (d : uBranch p k σ w t l A) :
    (locus ..).mem (stampData h d) := by
  refine perfectGen_saturated _ _ ((locally_witness d.property).mono ?_)
  rintro B φ ⟨x,g,hh⟩
  rw [map_stampData]
  exact (witness_stampData h hh).mem

variable {f g : X ⟶ marked p k σ w} (e : g ≫ marked.translate j w = f)
include e

def stampOver : over t l f ⟶ over t' l g where
  app d := ⟨(⟨_,mem_stampData h d.val.1⟩,d.val.2),by
    change (marked.translate ..).app ((result ..).app _) = _
    subst f
    rw [d.property,← Space.comp_app, Category.assoc,← marked.translate_mul,inv_mul_cancel,
      marked.translate_one,Category.comp_id]⟩
  naturality _ _ := Subtype.ext (Prod.ext (Subtype.ext (map_stampData h ..).symm) rfl)

@[reassoc (attr := simp)]
lemma stampOver_project : stampOver (l := l) h e ≫ project .. = project .. := rfl

@[reassoc (attr := simp)]
lemma stampOver_snd : stampOver (l := l) h e ≫ pb.snd .. = pb.snd .. := rfl

omit h e in
private lemma castAssoc (x : isoJet p k n E t' A) (y : isoJet p k n E t A)
    (z : isoJet p k n E s A) (h₁ h₂ h₃ h₄) :
    castAfter x (castAfter y z h₁) h₂ = castAfter (castAfter x y h₃) z h₄ := by
  refine ZariskiSep.eq_of_locEq
    ((((locally_gauge x).and (locally_gauge y)).and (locally_gauge z)).mono ?_)
  rintro B φ ⟨⟨⟨_,_,hx⟩,⟨_,_,hy⟩⟩,⟨_,_,hz⟩⟩
  simp only [map_castAfter,← hx,← hy,← hz,castAfter_ofGauge,mul_assoc]

lemma stampOver_equivariant (r : MarkRange w a t l) (hf : marked.MapsBounded f a)
    (r' : MarkRange w b t' l) (hg : marked.MapsBounded g b)
    (H : uAtlas.Room w l s) :
    (rel r hf H).Equivariant (rel r' hg H) (GD.refl _) (stampOver h e) := by
  refine ⟨fun _ => rfl, fun i d hi => over_ext rfl ?_ rfl⟩
  exact castAssoc _ _ i.val.1 ..


def stampDown (el : l' ≤ l) := stampOver h e ≫ lowerOver g le_rfl el

lemma stampDown_equivariant (r : MarkRange w a t l) (hf : marked.MapsBounded f a)
    (r' : MarkRange w b t' l') (hg : marked.MapsBounded g b)
    (H : uAtlas.Room w l s) (H' : uAtlas.Room w l' s')
    (el : l' ≤ l) (es : s' ≤ s) :
    (rel r hf H).Equivariant (rel r' hg H') (uAtlas.lowerGD p k σ H H' el es)
      (stampDown h e el) :=
  (stampOver_equivariant h e r hf (r'.increase el) hg H).trans
    (rel_lower _ _ _ r' H' le_rfl el es)

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
