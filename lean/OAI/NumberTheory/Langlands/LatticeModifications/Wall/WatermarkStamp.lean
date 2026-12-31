module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Store.Vault
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Gleam
public import OAI.NumberTheory.Langlands.AG.Ideal
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Day

/-!
# Canopy ideal

On the fixed reservoir model the reservoir fee (up to positive multiple)
corresponds to an ideal vanishing everywhere through the canopy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}


namespace Farm.Day
variable {O : Layer S} {M : Farm O} {m}

lemma sp_of_zeroSet (h : M.Day m) : Set.range (ptMap M.spIncl) = M.param.sec.zeroSet := by
  rw [← VDivR.supp_scalar h.good.toRegular]
  refine Set.Subset.antisymm ?_ (h.sees (VDivR.eff_scalar _))
  rintro _ ⟨x,rfl⟩
  exact show x ∈ M.supp (VDivR.scalar _) from h.supp_scalar ▸ Set.mem_univ _

lemma stamp (h : M.Day m) {d : VDivR M.param} (eff : VDivR.Eff d) :
    ∃ (I : QIdeal M.space) (r : ℝ),
      I.FG ∧ I.vanishing ⊆ M.param.sec.zeroSet ∧ 0 < r ∧
      ∀ (V : ValEnv R.k) (x : M.space V.R) (hx),
        V.vIdeal (I.val x) = r * VDivR.eval V x hx d := by
  obtain ⟨n,hn,z,v,e⟩ := eff
  have sub := h.sees (show VDivR.Eff d from ⟨_,hn,_,v,e⟩)
  rw [h.sp_of_zeroSet,VDivR.supp_eq h.good.toRegular v hn e] at sub
  obtain ⟨L,rfl,s,hs⟩ := v
  let B := QIdeal.Stamp.ofSec L.line.val s
  refine ⟨B.ideal,n,B.fg,?_,by positivity,?_⟩
  · rw [hs.supp h.good.toRegular] at sub
    rw [← compl_compl B.ideal.vanishing]
    change B.ideal.goodᶜ ⊆ _
    rwa [show B.ideal.good = _ from QIdeal.Stamp.good_ofSec ..,
         ← s.zeroSet_eq]
  · intro V x hx
    rw [← nsmul_eq_mul, ← map_nsmul, e,VDivR.eval_of]
    exact congrFun (congrFun (VHeight.ofIdeal_stamp hs) V) ⟨x,hx⟩

/-- A closed condition on centers, tested through a closed set by
classical points, holds at special points. -/
lemma touch_test [AnchorAPI R.k] (h : M.Day m) (c : Charted M.space)
    {F} {C : Scene S F} {t} (act : A.Active C t)
    {U W : Set M.space.Pt} (hu : IsClosed U) (hw : IsClosed W)
    (test : ∀ x : M.space F.ring,
      M.param.val x = (t : F.ring) → F.naturalEnv.center x ∈ U → F.naturalEnv.center x ∈ W) :
    M.param.sec.zeroSet ∩ U ⊆ W := by
  rw [← h.sp_of_zeroSet]
  rintro _ ⟨⟨x,rfl⟩,g⟩
  obtain ⟨v,hv⟩ := h.center x
  by_contra n
  let K := F.naturalEnv
  have : IsAlgClosed K.K := IsAlgClosed.of_ringEquiv (k := F.K) _ (.refl _)
  have e : K.val (K.ι t) = A.depth := (div_one _).trans act.depth
  exact AnchorAPI.test (t := M.param) c K t act.nonzero (e.symm ▸ A.positive)
    (hu.isLocallyClosed.inter hw.isOpen_compl.isLocallyClosed)
    isClosed_empty (fun y _ eq p => (p.2 (test y eq p.1)).elim)
    v.A v.x v.hx (lt_of_lt_of_eq zero_lt_one v.norm.symm)
    (show v.center ∈ U ∩ Wᶜ by rw [hv]; exact ⟨g,n⟩)

end Farm.Day

namespace Watermark.Store

def locus (s : Store S) (b : Badge S R.home) : Set s.M.space.Pt :=
  ptMap s.M.map ⁻¹' ptMap (Layer.plain S s.l).base ⁻¹' b.shade s.l

variable {s : Store S} {b : Badge S R.home}

structure Stamp (s : Store S) (b : Badge S R.home)
    (I : QIdeal s.M.space) (r : ℝ) : Prop where
  fg : I.FG
  pos : 0 < r
  off : I.vanishing ⊆ s.M.farm.param.sec.zeroSet
  through : s.M.farm.param.sec.zeroSet ∩ s.locus b ⊆ I.vanishing
  eval (V : ValEnv R.k) (x : s.M.space V.R) (hx) :
    V.vIdeal (I.val x) = r * VDivR.eval V x hx s.e

lemma Keeps.stamp [AnchorAPI R.k] {r} (h : s.Keeps b r)
    (light : Bright b s.l)
    {F} {C : Scene S F} {t} (act : A.Active C t) :
    ∃ I r', s.Stamp b I r' := by
  obtain ⟨I,r',fg,off,pos,eva⟩ := h.day.stamp h.eff
  refine ⟨I,r',fg,pos,off,?_,eva⟩
  have lc : IsClosed (s.locus b) :=
    ((GD.isClosed_hull _ _).preimage (continuous_ptMap _)).preimage (continuous_ptMap _)
  refine h.day.touch_test h.charted act lc I.isClosed_vanishing ?_
  intro x e g
  by_contra n
  have hx : s.M.farm.param.val x ≠ 0 := e.symm ▸ act.nonzero
  have hz := (VHeight.ofIdeal_zero_iff fg off F.naturalEnv x hx).mpr
    (show F.naturalEnv.center x ∈ I.good from n)
  obtain ⟨_,_,br,hc⟩ := h.ready
  refine (mul_pos pos ?_).ne' ((eva F.naturalEnv x hx).symm.trans hz)
  refine lt_of_lt_of_eq (light br act (s.M.map.app x) hx e ?_)
    (congrFun (congrFun hc F.naturalEnv) ⟨x,hx⟩).symm
  erw [ValEnv.center,← ptMap_point]
  exact g

end Watermark.Store

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
