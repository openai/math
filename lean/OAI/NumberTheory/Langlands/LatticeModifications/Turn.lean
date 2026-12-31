module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tumble
public import OAI.NumberTheory.Langlands.LatticeModifications.Relative
public import OAI.NumberTheory.Langlands.LatticeModifications.Rotation
import OAI.NumberTheory.Langlands.LatticeModifications.MarkedGrowth

/-! # Rotating markers -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E} {u v w : List (Step n E)}
    {a b : ℕ} {t t' l l' s s' : ℕ∞}
    {A B : CommAlgCat.{0} k} {X Y : Space k}

namespace uBranch

private lemma endpoint_of_path (d : dataSpace p k σ w t l A) x
    (e : d.2.1.val = (chain.ghostAc ..).act (fx σ x) d.1.path) :
    d.2.1.val.tgt = (latSpace.ghostAc ..).act x d.1.base := by
  refine ((isIso_iff_bijective (latSpace.F p k n 1 σ)).mp inferInstance A).1 ?_
  rw [latSpace.F_gauge, ← d.1.src, ← (marked.isMarked d.2.1).equation,e]
  rfl

private lemma ghost_eq (g g') (y : chain p k v A)
    (h : latSpace.SameJet ((v.length : ℕ∞)+v.length) y.tgt g g') :
    (chain.ghostAc ..).act g y = (chain.ghostAc ..).act g' y := by
  let q := (v.length : ℕ∞)+v.length
  have c (x) : CanTransport (ofGauge q y.tgt x) y := by
    intro i
    have z := canTransport (c := (chain.rev ..).app y) (src_ofGauge (l := q) y.tgt x)
      (by simp [q])
    by_cases hi : v.length ≤ i
    · rw [y.v_last i hi]
      exact z.src
    rw [← Nat.sub_sub_self (show i ≤ v.length by omega)]
    exact z (v.length-i)
  rw [← transport_ofGauge _ _ (c g),← transport_ofGauge _ _ (c g')]
  congr 1

omit [Finite E] in
private lemma swap (g) (y z : chain p k v A) :
    y = (chain.ghostAc ..).act g z ↔ (chain.ghostAc ..).act g⁻¹ y = z :=
  ⟨fun e => by rw [e,← Gr.Ac.mul_act, inv_mul_cancel,Gr.Ac.one_act],
    fun e => by rw [← e,← Gr.Ac.mul_act,mul_inv_cancel,Gr.Ac.one_act]⟩

variable (h : uAtlas.Room v l' l)

def turnData (d : dataSpace p k σ (u++v) t l A) :
    dataSpace p k σ (v.map (Step.map σ) ++ u) t l' A :=
  ((uAtlas.rotate p k σ u v h).app d.1, (marked.rotate p k σ u v).app d.2.1,d.2.2)

lemma map_turnData (φ : A ⟶ B) (d : dataSpace p k σ (u++v) t l A) :
    (dataSpace ..).map φ (turnData h d) = turnData h ((dataSpace ..).map φ d) :=
  Prod.ext ((uAtlas.rotate ..).naturality ..).symm (Prod.ext ((marked.rotate ..).naturality ..).symm rfl)

omit [Finite E] in
private lemma path_eq_iff {c c' : chain p k (u++v) A} :
    c = c' ↔ c.left = c'.left ∧ c.right = c'.right :=
  ⟨by rintro rfl; exact ⟨rfl,rfl⟩,fun h => chain.path_ext h.1 h.2⟩


variable (r : MarkRange (u++v) a t l)

include r in
lemma witness_turnData {d : dataSpace p k σ (u++v) t l A} {x g}
    (hb : (marked.piece p k σ (u++v) a).mem d.2.1)
    (hg : d.1.clutch = ofGauge l d.1.base g) :
    Witness d x g ↔ Witness (turnData h d) x g := by
  have path (hl : latSpace.SameJet t (latSpace.std p n E A) x⁻¹ (fx σ x * g)⁻¹) :
      d.2.1.val = (chain.ghostAc ..).act (fx σ x) d.1.path ↔
      (turnData h d).2.1.val = (chain.ghostAc ..).act (fx σ x) (turnData h d).1.path := by
    rw [path_eq_iff,path_eq_iff (c := (turnData h d).2.1.val),and_comm]
    simp only [chain.ghost_left,chain.ghost_right,turnData,marked.rotate_left,marked.rotate_right,
      uAtlas.rotate_left,uAtlas.rotate_right,uAtlas.turn_ofGauge h _ hg]
    apply and_congr _ Iff.rfl
    erw [fx,← chain.F_ghost,
      ((isIso_iff_bijective (chain.F p k 1 σ v)).mp inferInstance A).1.eq_iff,swap x]
    have w : Within a (latSpace.std p n E A) d.2.1.val.right.tgt := (Within.symm hb)
    erw [ghost_eq _ _ d.2.1.val.right (hl.nearby w (by
      refine le_trans ?_ r.path
      norm_cast
      rw [List.length_append]; omega)), mul_inv_rev, Gr.Ac.mul_act]
    erw [← swap g, ← Gr.Ac.mul_act,mul_inv_cancel,Gr.Ac.one_act,← swap (fx σ x)]
    exact Iff.rfl
  constructor
  · intro hy
    have e := (path (hy.key.symm.trans hy.mark)).mp hy.path
    exact ⟨uAtlas.rotate_clutch_ofGauge _ _ hg,hy.key,hy.mark,e,endpoint_of_path _ _ e⟩
  · intro hy
    have e := (path (hy.key.symm.trans hy.mark)).mpr hy.path
    exact ⟨hg,hy.key,hy.mark,e,endpoint_of_path _ _ e⟩

include r

lemma mem_turnData {d : dataSpace p k σ (u++v) t l A}
    (hb : (marked.piece p k σ (u++v) a).mem d.2.1) (hd : (locus ..).mem d) :
    (locus ..).mem (turnData h d) := by
  refine perfectGen_saturated _ _ ((locally_witness hd).mono ?_)
  rintro B φ ⟨x,g,y⟩
  rw [map_turnData]
  exact ((witness_turnData h r ((marked.piece ..).map φ hb) y.clutch).mp y).mem

lemma of_mem_turnData {d : dataSpace p k σ (u++v) t l A}
    (hb : (marked.piece p k σ (u++v) a).mem d.2.1)
    (r' : MarkRange (v.map (Step.map σ) ++ u) b t l')
    (hb' : (marked.piece _ _ _ _ b).mem (turnData h d).2.1)
    (hd : (locus ..).mem (turnData h d)) : (locus ..).mem d := by
  refine perfectGen_saturated _ _ (((locally_witness hd).and (locally_gauge d.1.clutch)).mono ?_)
  rintro B φ ⟨⟨x,_,y⟩,⟨L,g,hg⟩⟩
  let d' := (dataSpace ..).map φ d
  have hg' : ofGauge l L g = d'.1.clutch := hg
  have s := d'.1.start
  rw [← hg',src_ofGauge] at s
  subst L
  refine ((witness_turnData h r (x := x) ((marked.piece ..).map φ hb) hg'.symm).mpr ?_).mem
  rw [← map_turnData]
  apply witness r' ((locus ..).map φ hd) ((marked.piece ..).map φ hb')


  refine ⟨?_, y.key⟩
  erw [map_turnData,returnLeg.Point.start]
  exact uAtlas.rotate_clutch_ofGauge h d'.1 hg'.symm

variable {f : X ⟶ marked p k σ (u++v)}
    {g : X ⟶ marked p k σ (v.map (Step.map σ) ++ u)}
    (hf : marked.MapsBounded f a) (e : f ≫ marked.rotate .. = g)
include hf e

def turnOver : over t l f ⟶ over t l' g where
  app d :=
    ⟨(⟨_,mem_turnData h r (by
        change (marked.piece ..).mem ((result ..).app d.val.1)
        rw [d.property]; exact hf _) d.val.1.property⟩, d.val.2), by
      change (marked.rotate ..).app ((result ..).app d.val.1) = _
      rw [d.property, ← e]; rfl⟩
  naturality _ _ := Subtype.ext (Prod.ext (Subtype.ext (map_turnData ..).symm) rfl)

@[reassoc (attr := simp)]
lemma turnOver_project :
    turnOver h r hf e ≫ project .. = project .. ≫ uAtlas.rotate p k σ u v h := rfl

@[reassoc (attr := simp)]
lemma turnOver_tagKey : turnOver h r hf e ≫ tagKey .. = tagKey .. := rfl

@[reassoc (attr := simp)]
lemma turnOver_snd : turnOver h r hf e ≫ pb.snd .. = pb.snd .. := rfl

lemma turnOver_cart (r' : MarkRange (v.map (Step.map σ) ++ u) b t l')
    (hg : marked.MapsBounded g b) :
    IsPullback (turnOver h r hf e) (project ..) (project ..) (uAtlas.rotate p k σ u v h) := by
  refine isPullback_of_app rfl ?_ ?_
  · intro A x y hh he
    exact over_ext he (congrArg (fun z => z.val.1.val.2.2) hh) (congrArg (fun z => z.val.2) hh)
  · intro A x y he
    let d : dataSpace p k σ (u++v) t l A := (y, f.app x.val.2,x.val.1.val.2.2)
    have hb : (turnData h d).2.1 = g.app x.val.2 := congrArg (fun g => Hom.app g x.val.2) e
    have hr : turnData h d = x.val.1.val :=
      Prod.ext he.symm (Prod.ext (hb.trans x.property.symm) rfl)
    have hd := of_mem_turnData (d := d) h r (hf _) r' (by rw [hb]; exact hg _)
      (by rw [hr]; exact x.val.1.property)
    exact ⟨⟨(⟨_,hd⟩,x.val.2),rfl⟩,Subtype.ext (Prod.ext (Subtype.ext hr) rfl), rfl⟩


omit r hf e in
private lemma lower_castAfter_shift (q : isoJet p k n E t A) (j : isoJet p k n E s A)
    (L : latSpace p k n E A) (et : t' ≤ t) (h₁ h₂ h₃) :
    (isoJet.lower et).app (castAfter q j h₁) =
      castAfter ((isoJet.lower et).app q) (shift s' j L h₂) h₃ := by
  refine ZariskiSep.eq_of_locEq (((locally_gauge q).and (locally_gauge j)).mono ?_)
  rintro B φ ⟨⟨_,_,ha⟩,⟨_,_,hb⟩⟩
  simp only [map_castAfter,map_shift,← Hom.naturality,← ha,← hb,castAfter_ofGauge,
    lower_ofGauge,shift_ofGauge]

def turnDown (et : t' ≤ t) := turnOver h r hf e ≫ lowerOver g et le_rfl

@[reassoc (attr := simp)]
lemma turnDown_project (et : t' ≤ t) :
    turnDown h r hf e et ≫ project .. = project .. ≫ uAtlas.rotate p k σ u v h := by
  simp [turnDown]

lemma turnDown_equivariant (et : t' ≤ t)
    (r' : MarkRange (v.map (Step.map σ) ++ u) b t' l')
    (hg : marked.MapsBounded g b)
    (H : uAtlas.Room (u++v) l s)
    (H' : uAtlas.Room (v.map (Step.map σ) ++ u) l' s')
    (rs : uAtlas.Room v s' s) :
    (rel r hf H).Equivariant (rel r' hg H')
      (uAtlas.rotateMap p k σ h H H' rs) (turnDown h r hf e et) := by
  refine ⟨fun d => congrArg (fun k => Hom.app k d) (turnDown_project h r hf e et), ?_⟩
  intro A j d ej
  apply over_ext
  · rw [GD.Action.app_act, ← Space.comp_app,turnDown_project, Space.comp_app,
      GD.Action.app_act,GD.Map.tgt]
  · exact lower_castAfter_shift ((tagKey ..).app d) j.val.1 _ et ..
  · rfl

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
