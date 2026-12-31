module

import OAI.NumberTheory.Langlands.AG.SheafBasic
import OAI.NumberTheory.Langlands.AG.FpqcTools
public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetOrientation
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.QC.QSum
import OAI.NumberTheory.Langlands.LatticeModifications.Effective
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetLevels
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPoints
import OAI.NumberTheory.Langlands.AG.KernelHomotopy
import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import OAI.NumberTheory.Langlands.AG.BundTensor
import OAI.NumberTheory.Langlands.AG.SpaceOpen
import OAI.NumberTheory.Langlands.HasRankExact

/-! # Elementary jet orientations -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open AG Space QC

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
  [PerfectRing k p] (n : ℕ) (E : Type) [Finite E]

abbrev Base := latSpace p k n E ×ₛ latSpace p k n E

variable {E}

abbrev Left (i : E) : Bund (Base p k n E) := Bund.pull prod.fst |>.obj (Qb p k n i)
abbrev Right (i : E) : QC (Base p k n E) := (pull prod.snd).obj (Q p k n i)
omit [Finite E] in
lemma left_rank (i : E) : (Left p k n i).obj.HasRank n := (rankQ ..).pull _
omit [Finite E] in
lemma right_rank (i : E) : (Right p k n i).HasRank n := (rankQ ..).pull _

abbrev HH (i : E) := homObj (Left p k n i) (Right p k n i)

variable (E) in
abbrev V := qsum fun i : E => HH p k n i


def ev (i : E) :
    (pull (V p k n E).totalProj).obj (Left p k n i).obj ⟶
    (pull (V p k n E).totalProj).obj (Right p k n i) :=
  QC.Hom.mk' (fun z => happL (show (HH p k n i).obj z.1 from z.2 i)) (by
    intro A B x y φ h m
    subst y
    exact happ_map (E := Left p k n i) (N := Right p k n i) φ rfl (x.2 i) m)

variable (E)
abbrev openSet : Set (V p k n E).total.Pt := ⋂ i : E, surjLocus (ev p k n i)
abbrev good := (V p k n E).total.onSet (openSet p k n E)

variable {p k n E} {A B : CommAlgCat.{0} k}

lemma ev_finite (i : E) :
    ((pull (V p k n E).totalProj).obj (Right p k n i)).IsFinite :=
  ((right_rank ..).pull _).isBundle.isFinite

lemma open_good : OpenImm (good p k n E).ι :=
  openImm_onSet (isOpen_iInter_of_finite fun i =>
    (ev_finite i).isOpen_surjLocus (ev p k n i))

lemma mem_good (z : (V p k n E).total A) :
    (good p k n E).mem z ↔ ∀ i : E, Function.Surjective ((ev p k n i).app z) := by
  refine Iff.trans ?_ (forall_congr' fun i => ((ev_finite i).surj_iff (ev p k n i) z).symm)
  change (∀ q, point z q ∈ ⋂ i : E, surjLocus (ev p k n i)) ↔ _
  simp only [Set.mem_iInter]
  exact forall_comm

def maps {x y : latSpace p k n E A} {a}
    (h : (gd p k n E 1).Edge a x y) : (good p k n E).space A :=
  ⟨⟨(x,y),fun i => (eqQ p k n i).act h⟩,
    (mem_good _).mpr fun i => ((eqQ p k n i).act_bij h).surjective⟩


lemma maps_eq {a} {x y x' y' : latSpace p k n E A}
    (h : (gd p k n E 1).Edge a x y) (h' : (gd p k n E 1).Edge a x' y') :
    maps h = maps h' := by rcases h with ⟨rfl,rfl⟩; rcases h' with ⟨rfl,rfl⟩; rfl

lemma maps_map {x y : latSpace p k n E A} {a} (h : (gd p k n E 1).Edge a x y)
    (φ : A ⟶ B) : (good p k n E).space.map φ (maps h) = maps (h.map φ) := by
  refine Subtype.ext (total_ext rfl (funext fun i => ?_))
  change (HH p k n i).map φ (x := (x,y)) rfl ((eqQ p k n i).act h) =
    (eqQ p k n i).act (h.map φ)
  refine ((Q p k n i).isBC φ (x := x) rfl).ext fun v => ?_
  exact (happ_map (E := Left p k n i) (N := Right p k n i) φ
    (x := (x,y)) rfl _ v).trans ((eqQ p k n i).map_act φ h (h.map φ) rfl rfl rfl v)

variable (p k n E) in
def toGood : isoJet p k n E 1 ⟶ (good p k n E).space where
  app x := maps (a := x) ⟨rfl,rfl⟩
  naturality φ x := by erw [maps_map]; exact maps_eq ..


lemma toGood_app {a} {x y : latSpace p k n E A} [PerfectRing A p]
    (h : (gd p k n E 1).Edge a x y) :
    ((toGood p k n E).app a).val = ⟨(x,y),fun i => (oneAct i h).toLinearMap⟩ :=
  (congrArg Subtype.val (maps_eq _ h)).trans
    (total_ext rfl (funext fun i => eqQ_act i h))

lemma toGood_perfect : PerfectEquiv p (toGood p k n E) := by
  intro A _
  constructor
  · intro a b e
    let x := (src ..).app a
    let y := (tgt ..).app a
    have ha : (gd p k n E 1).Edge a x y := ⟨rfl,rfl⟩
    have hb : (gd p k n E 1).Edge b x y := ⟨congrArg (fun z => z.val.1.1) e.symm,
      congrArg (fun z => z.val.1.2) e.symm⟩
    apply edge_eq_of_oneAct ha hb
    intro i
    have E := (toGood_app ha).symm.trans ((congrArg Subtype.val e).trans (toGood_app hb))
    exact LinearEquiv.toLinearMap_injective (congrFun (Sigma.mk.inj E).2.eq i)
  · rintro ⟨⟨⟨x,y⟩,f⟩,hf⟩
    let g (i : E) : (Q p k n i).obj x →ₗ[A] (Q p k n i).obj y := f i
    have hg (i) : Function.Bijective (g i) := by
      have surj : Function.Surjective (g i) := (mem_good _).mp hf i
      exact ⟨(rankQ p k n i x).injective_of_surjective (rankQ p k n i y) surj,surj⟩
    obtain ⟨a,h,e⟩ := exists_oneAct (fun i => LinearEquiv.ofBijective (g i) (hg i))
    refine ⟨a,Subtype.ext ((toGood_app h).trans (total_ext rfl (funext fun i => ?_)))⟩
    exact congrArg LinearEquiv.toLinearMap (e i)


variable [ChowBM k] [Biv (Space k)] [Orientation k]
  [AffineHomotopyAPI k] [ChowModelAPI k] [FlatAPI k]

variable (p k n E)

public lemma strong_one
    (h : ∀ {X : Space k} (M : E → QC X), (∀ i, (M i).HasRank (n*n)) →
      (qsum M).HasRank (gaugeDim n E)) :
    ∃ α : Op (ends p k n E 1), α.Strong (-gaugeDim n E : ℤ) := by
  have : Zariski (good p k n E).space := Zariski.of_openImm open_good
  have hv : (V p k n E).HasRank (gaugeDim n E) :=
    h _ fun i => (left_rank p k n i).homObj (E := Left p k n i) (right_rank ..)
  have a := (total_homotopy hv).toStrong
  have b := a.thenAs open_good.bsmooth.strong rfl
  have c := b.thenAs toGood_perfect.homotopy.toStrong (h := ends p k n E 1) rfl
  rw [Nat.cast_zero, neg_zero,add_zero,add_zero] at c
  exact ⟨_,c⟩


omit [FlatAPI k] in
public lemma homotopy_step
    (h : ∀ {X : Space k} (M : E → QC X), (∀ i, (M i).HasRank (n*n)) →
      (qsum M).HasRank (gaugeDim n E))
    {r : ℕ} (hr : 0 < r) :
    ∃ α : Op (lower le_self_add : isoJet p k n E (r+1) ⟶ isoJet p k n E r),
      α.Homotopy (-gaugeDim n E : ℤ) := by
  have ht : (tanBundle p k n E).HasRank (gaugeDim n E) :=
    h _ fun i => (rankQ p k n i).homObj (E := Qb p k n i) (rankQ ..)
  refine (kernel p k n E hr).homotopy (lower_zarSurj _) ?_ ht
  intro A _ x
  obtain ⟨L,g,rfl⟩ := exists_pt (by exact_mod_cast hr) x
  exact ⟨_, lower_pt ..⟩

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
