module

public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Meal
public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Lane
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.ChowDegree

/-!
# Slice extraction from a receipt
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Canteen
open _root_.CategoryTheory AG Space Wall Lintel

attribute [local instance_reducible] Roster.duo

section
variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {X : Farm O}

lemma range_bpt {k : Type} [Field k] {X : Space k} (x : pt k ⟶ X) :
    Set.range (ptMap x) = {bpt x} :=
  Set.ext fun y => ⟨by rintro ⟨p, rfl⟩; rw [eq_basePt p]; rfl,
    by rintro rfl; exact ⟨_, rfl⟩⟩

lemma earth_zero (G : Ground) (ι) {A} (y : pt G.k A) :
    (earth G ι).app y = fun _ => 0 :=
  funext fun _ => map_zero (core.map G.p (fromBase A)).hom

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [ChartChow R.k] [Good (pt R.k)]
    {b : Badge S (baseAlg R.k)} {f : Payload R.k}

structure Ride (c : Fork O b) (W : X.Skiff f) (y : O.space (baseAlg R.k)) where
  p : Pocket O c.comb
  B : Booth X p
  pocket : p.Fit y
  booth : B.Fit W.base
  short : B.Short (S.dim + f.dim)
  valid : W.Valid
  good : Good B.U

namespace Ride

open Langlands

variable {c : Fork O b} {W : X.Skiff f} {y : O.space (baseAlg R.k)} (r : Ride c W y)

def z : CH r.B.P :=
  have := r.good
  r.booth.slice W.current

def cursor : r.B.P ⟶ c.comb.X := r.B.proj ≫ r.p.cut ≫ r.p.localize

lemma wing : r.cursor ≫ c.comb.W = toPt _ ≫ earth _ _ := by
  have e := r.pocket.cuts.w
  rw [cursor, Category.assoc, Category.assoc]
  change _ ≫ _ ≫ r.p.W = _
  rw [← e]
  rfl

lemma raw : r.cursor ≫ c.comb.base = r.B.table ≫ W.base ≫ O.base := by
  rw [cursor, Comb.base, Category.assoc, Category.assoc, ← Category.assoc _ c.comb.inc,
    r.pocket.localizes, ← Category.assoc r.B.table, r.booth.pb.w]
  rfl

lemma position : r.cursor ≫ c.comb.z = r.B.aim ≫ prod.snd := rfl

lemma time : r.B.aim ≫ prod.fst = r.B.table ≫ X.t := by
  change r.B.proj ≫ r.p.cut ≫ (r.p.localize ≫ c.comb.inc) ≫ prod.fst = _
  rw [r.pocket.localizes, ← r.valid.param, ← Category.assoc r.B.table, r.booth.pb.w]
  rfl

lemma through {x} (e : ptMap r.B.aim x = bpt (spring _)) :
    ptMap W.base (ptMap r.B.table x) = bpt (here y) := by
  have t : ptMap r.B.proj x = bpt (here r.p.site) := by
    rw [← Set.mem_singleton_iff, ← range_bpt, r.pocket.unique.flip.range_ptMap, range_bpt,
      Set.mem_preimage, ← ptMap_comp]
    exact e
  rw [← ptMap_comp, r.booth.pb.w, ptMap_comp, t, ← bpt_comp]
  congr 1
  refine Eq.trans ?_ (congrArg here r.pocket.at_layer)
  exact hom_ext fun _ _ => r.p.base.naturality _ _

lemma proper [ChartedAPI R.k] : PQPProper r.B.proj :=
  (liesOver r.valid).proper.base r.booth.pb

lemma qp [ChartedAPI R.k] : PerfectQP r.B.P :=
  r.proper.rep.domain r.pocket.tChart.domain

variable [ChernAPI R.k]

structure Bearing (u : Fire X) (x : Fee X.space) (q : ℝ) : Prop where
  stay {p} : ptMap r.B.table p ∈ u.mark.zeros → ptMap r.B.aim p = bpt (spring _)
  charge : Charge (S.dim + f.dim) (u.mark.pull r.B.table) (send r.B.table x) r.z q

lemma exists_bearing [ChartedAPI R.k] [ChartChowAPI R.k] [CycleAPI R.k]
    [CarrierAPI R.k] [FlatAPI R.k] [TotalChowAPI R.k]
    (h : W.Valid) {u x q} (dr : Draft c W u x y q) {t}
    (e : RealCoeff.map (EPic.forget _) x = send X.spIncl t) :
    ∃ r : Ride c W y, r.Bearing u t q := by
  obtain ⟨p, B, hp, sh, loc, b, gu, gp, gf, rfl⟩ := dr
  rw [List.length_replicate, Nat.cast_add] at sh
  let r : Ride c W y := ⟨p, B, hp, b, sh, h, gu⟩
  refine ⟨r, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, rfl⟩ := loc hz
    change ptMap (B.proj ≫ p.aim) (ptMap B.site w) = _
    rw [ptMap_comp, ← ptMap_comp _ B.proj, ← b.at_site.w,
      ← ptMap_comp, Category.assoc, ← hp.unique.w]
    rw [← Set.mem_singleton_iff, ← range_bpt, ← Category.assoc, ptMap_comp]
    exact ⟨_, rfl⟩
  have eq : B.bill x = send B.site (send B.table t) := by
    rw [Booth.bill, LinearMap.comp_apply, e, ← send_comp, b.comm, send_comp]
  rw [Booth.charge, List.map_replicate, eq]
  have pr := r.proper.base b.at_site.flip
  have closed : ClosedImm (here p.site) := by
    have := hp.tChart.domain.qcSepScheme
    exact .of_comp (by exact ClosedImm.of_isIso (𝟙 _)) QcSepScheme.separated

  have point : PerfectQP (pt R.k) := PerfectQP.pt R.p
  exact toll_charge (D := u.mark.pull B.table) (pr.rep.domain point)
    (closed.base b.at_site) (pr.bproper_of_target point) (by rw [Mark.pull_zeros]; exact loc)

end Ride
end

section

variable {R : Roster} {S : Shape R} {f : Fan S}

lemma stop (j : f.Jib) (p : f.yachtOpen.space.Pt)
    (h : ∀ i, ptMap f.yachtOpen.ι p ∈ (j.V i).zeroSet) :
    ptMap j.delta p = bpt (earth _ _) := by
  induction p using Pt.inductionField with | point K z =>
  have van (i) : (j.v i).eval z = 0 := by
    have e := h i
    erw [← Set.mem_preimage, ← QC.Sec.zeroSet_pull, j.power i,
      QC.Sec.zeroSet_tensor, QC.Sec.zeroSet_pull] at e
    have v := e.resolve_right (show ptMap f.yachtOpen.ι (point z ⊥) ∉ f.yachtU.zeroSet from
      (range_ptMap_onSet f.yachtU.zeroSetᶜ).le ⟨_, rfl⟩)
    obtain ⟨a⟩ := QC.Line.Frame.nonempty ((f.yachtEll i).pull f.yachtOpen.ι) z
    rw [QC.Sec.zeroSet_eq, Set.mem_compl_iff,
      QC.Sec.point_mem_nonvanishing_frame _ (a.pow _),
      QC.Line.Frame.coeff_powSec] at v
    apply a.coeff_injective
    rw [QC.Line.Frame.coeff_zero]
    exact not_not.mp fun n => v (pow_ne_zero _ n)

  obtain ⟨B, _, φ, t⟩ := exists_perfect_homeomorph R.p (CommAlgCat.of R.k K)
  let w := f.yachtOpen.space.map φ z
  have δ : j.delta.app w = (earth _ _).app () := by
    erw [earth_zero]
    funext i
    obtain ⟨⟨a, b, c⟩, rfl⟩ := Shape.bijective_toRung.surjective i
    apply (ConcreteCategory.bijective_of_isIso (core.proj R.p B)).injective
    rw [j.coord w ⟨a, b⟩ c, ← (j.v _).naturality φ (show _ = w from rfl), van,
      map_zero]
    rw [QC.map_zero']
    rfl
  obtain ⟨q, hq⟩ := t.surjective ⊥
  erw [← hq, ← point_map, ptMap_point, δ, ← ptMap_point, eq_basePt (point _ q)]
  rfl

end
end OAI.NumberTheory.Langlands.LatticeModifications.Canteen
