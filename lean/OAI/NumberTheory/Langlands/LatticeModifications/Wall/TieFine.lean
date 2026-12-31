module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Klavier
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Till
public import OAI.NumberTheory.Langlands.WallPolicy
import OAI.NumberTheory.Langlands.AG.Trivial
import OAI.NumberTheory.Langlands.AG.EQC.Dual

/-!
# Fineness of till stages

Vertical classes away from their support come with a nonvanishing
section. They are weak there; if that support is disjoint from a
second invariant closed set, they even charge zero on bills there.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Set Space

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}

lemma fee_escalates {t : Parameter G} (h : t.Good) {d : VDivR t} (hd : d.Eff) :
    EPicR.Shade (VDivR.cls d) d.suppᶜ := by
  obtain ⟨n,hn,a,ha,e⟩ := hd
  refine ⟨n,hn,VDiv.cls a,by rw [← map_nsmul,e,VDivR.cls_of],?_⟩
  rw [VDivR.supp_eq h.toRegular ha hn e]
  obtain ⟨L,rfl,s,hs⟩ := ha
  refine ⟨L.line,rfl,s,hs.inv h,?_⟩
  rw [hs.supp h.toRegular]
  rw [QC.Sec.zeroSet_eq,compl_compl]

lemma shade_univ_zero {r : EPicR G} (h : r.Shade univ) : r = 0 := by
  obtain ⟨n,hn,l,e,L,rfl,s,hs,u⟩ := h
  have iso : IsIso hs.hom := by
    have : IsIso ((EQC.forget G).map hs.hom) := QC.Sec.isIso_hom_of_univ (L := L.val) s u
    exact isIso_of_reflects_iso _ (EQC.forget G)
  have eq : L.cls = 0 := (ELine.cls_eq_iff L (.one G)).mpr ⟨(asIso hs.hom).symm⟩
  rw [eq,map_zero] at e
  rw [← Nat.cast_smul_eq_nsmul ℝ] at e
  exact (smul_eq_zero.mp e).resolve_left (by positivity)

lemma shade_neg {U W} {r : EPicR G} (h : r.Shade U)
    (cl : IsClosed W) (st : G.Stable W) (sub : W ⊆ U)
    {x} (hx : x ∈ W) :
    -r ∈ G.weakAt x := by
  rintro b rfl
  have k := h.pull b.map
  rw [preimage_eq_univ_iff.mpr
    ((b.principal.range_subset b.map cl st hx).trans sub)] at k
  change 0 ≤ b.charge (EPicR.pull b.map (-r))
  rw [map_neg,shade_univ_zero k,neg_zero,map_zero]

variable {R : Roster} {S : Shape R} {O : Layer S}

lemma Farm.priceLight (X : Farm O) (h : X.param.Good) {d : VDivR X.param} (hd : d.Eff) :
    EPicR.Shade (X.cl d) (X.supp d)ᶜ :=
  (fee_escalates h hd).pull X.gdSp

lemma Farm.dayCross (X : Farm O) (h : X.param.Good) {d w : VDivR X.param}
    (hd : d.Eff) (hw : w.Eff) (dis : X.supp w ⊆ (X.supp d)ᶜ)
    {x} (hx : x ∈ X.supp w) :
    -X.cl d ∈ X.special.gd.weakAt x := by
  have a := X.priceLight h hw
  exact shade_neg (X.priceLight h hd) (isOpen_compl_iff.mp a.isOpen)
    (by simpa using a.stable.compl) dis hx

lemma Till.fine_of_day {Z : Type*} {D : Till S Z} {i : D.Stage} {n}
    (h : (D.farm i).Day n) :
    D.Fine i where
  good := h.good
  rows := h.rows
  shelter hd _ hx := ((D.farm i).priceLight h.good hd).weakAt hx
  shade hd hw dis _ hx := (D.farm i).dayCross h.good hd hw (fun x => dis x) hx
  seen := h.center
  total x hx := by
    have g := h.sees (VDivR.eff_scalar _)
    rw [VDivR.supp_scalar h.good.toRegular] at g
    obtain ⟨y,rfl⟩ := g hx
    exact h.center y

namespace Bunker
variable {B : Bunker S}

lemma Policy.clip_together (h : B.Policy)
    (i : B.I) {d e : B.Fee i} (rd : RealCoeff.Rational d) (re : RealCoeff.Rational e) :
    ∃ j, ∃ f ∈ B.moves i j, ∃ u : B.Fee j,
      RealCoeff.Rational u ∧
      ∀ y : (B.M j).param.Touch, y.eval u = min (y.eval (f.fee d)) (y.eval (f.fee e)) := by
  obtain ⟨n,w⟩ := (h.day i).rows.some.bounded (rd.sub re)
  have en := (VDivR.eff_scalar (B.M i).param).smul (show (0:ℚ) ≤ n by positivity)
  rw [Nat.cast_smul_eq_nsmul] at en
  obtain ⟨j,f,fmove,c,l,r,_,el,er,de,ee,dis⟩ :=
    h.split i en w
  refine ⟨j,f,fmove,f.fee d - l, ((h.transfer fmove).rational rd).sub el.rational, ?_⟩
  intro y
  rw [map_sub, de, map_sub] at ee
  have eq := congrArg y.eval ee
  rw [map_sub,map_add,map_sub,map_add] at eq
  have lo := y.eval_nonneg el.effective
  have ro := y.eval_nonneg er.effective
  rw [map_sub]
  rcases lo.eq_or_lt with z|z
  · rw [← z,sub_zero]
    exact (min_eq_left (by linarith only [eq,z,ro])).symm
  have reg := (h.day j).good.toRegular
  have p := (y.center_mem reg el).mpr z
  obtain ⟨x,xe⟩ := (h.day j).sees el p
  have rz : y.eval r ≤ 0 := by
    rw [← not_lt, ← y.center_mem reg er, ← xe]
    rw [← xe] at p
    have m : x ∈ (B.M j).supp l := p
    exact Set.disjoint_left.mp dis m
  rw [min_eq_right (by linarith only [eq,z,rz])]
  linarith only [eq,ro,rz]

end Bunker
namespace Ordnance
open Filter
variable {A : Ordnance S} {X : A.Rig} {u : ℝ} (h : A.bunker.Policy)

include h
private lemma transport {i j : X.Above} {f : X.Fingers → ℝ}
    (tr : f ∈ (X.till u).traded) (a : i.val.Arrow j.val)
    {d} (hd : (X.till u).Fits i f d) :
    (X.till u).Fits j f (a.transplant.fee d) := by
  intro y
  rw [a.eval_drop y,hd]
  congr 1
  refine tr _ _ (LinearMap.ext fun w => ?_)
  rw [Rig.till_look,Rig.till_look,← Rig.Arrow.eval_drop,
    ← Rig.Arrow.eval_drop,← Rig.Arrow.eval_drop]
  have eq := h.uniq (((i.val.prompt i.property).trans a).move) (j.val.prompt j.property).move
  rw [Rig.Arrow.transplant_trans] at eq
  rw [←eq]
  rfl

lemma of_policy : A.Klavier where
  toPolicy := h
  fine _ _ i := Till.fine_of_day (h.day i.val)
  good X u pos cash := by
    refine ⟨(fun _ _ _ => rfl), ?_,.of_forall (fun i => Till.fine_of_day (h.day i.val)), ?_⟩
    · obtain ⟨q,rfl⟩ := cash
      exact ⟨q,by exact_mod_cast pos,rfl⟩
    intro f g hf hg
    have tr : f ⊓ g ∈ (X.till u).traded := fun x y e =>
      congrArg₂ min (hf.1 x y e) (hg.1 x y e)
    refine ⟨tr,?_⟩
    have : IsDirectedOrder X.Above := ⟨fun i j => by
      obtain ⟨z,x,y⟩ := h.upper i.val j.val
      erw [bunker_below] at x y
      exact ⟨⟨z,i.property.trans x⟩,x,y⟩⟩
    have : Nonempty X.Above := ⟨X,le_refl _⟩
    have : (X.till u).filter.NeBot := inferInstanceAs (atTop : Filter X.Above).NeBot
    obtain ⟨i,⟨d,rd,df⟩,e,re,eg⟩ := (hf.ev.and hg.ev).exists
    obtain ⟨Y,a,⟨ar,rfl⟩,c,rc,ev⟩ := h.clip_together i.val rd re
    let j : X.Above := ⟨Y,i.property.trans ar.le⟩
    have cj : (X.till u).Fits j (f ⊓ g) c := by
      intro y
      have t := (ev y).trans (congrArg₂ min
        (transport (j:=j) h hf.1 ar df y) (transport (j:=j) h hg.1 ar eg y))
      exact t.trans (mul_min_of_nonneg _ _ pos.le).symm
    refine (eventually_ge_atTop j).mono fun k jk => ?_
    let b := k.val.prompt (X := j.val) jk
    exact ⟨_,(h.transfer b.move).rational rc,transport h tr b cj⟩

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
