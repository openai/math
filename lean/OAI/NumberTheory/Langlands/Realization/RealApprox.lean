module

public import OAI.NumberTheory.Langlands.LocalRealization
public import OAI.NumberTheory.Langlands.UFrame.RepeatExact
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Realizing points as forms: the kernel bound and generic isomorphisms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Realization

open Filter LForm Geometry.Langlands.Finish
open scoped Ac Topology ENNReal

universe u
variable [GenericSeed.{u}] [Serre.Available.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]

open MeasureTheory

variable {μ : Measure (Eval C)} [IsProbabilityMeasure μ]

set_option linter.unusedSectionVars false
variable {ι : Type} {U : UFrame ι} [U.CI]
local notation "R" => UFrame.repeating U μ
local notation "E" => UFrame.localExact_repeatMap U μ

variable (μ) in
/-- Lattices indexed by a meet semilattice and charted by original bundle models. -/
structure Desk (P : FG (R).cat) (J : Type*) [SemilatticeInf J] where
  model (x : J) : FB C
  view : J → LForm P
  inf (x y : J) : view (x ⊓ y) = view x ⊓ view y
  chart (x : J) : (view x).Chart ((E).fb (model x))
  move {x y : J} : x ≤ y → Mor (model x) (model y)
  square {x y : J} (h : x ≤ y) :
    (gen _).map ((E).fb.map (move h)) ≫ₐ (chart y).iso.hom = (chart x).iso.hom
  trans {x y z : J} (h : x ≤ y) (k : y ≤ z) : move h ≫ₐ move k = move (h.trans k)
  ok (l : ι → J) : (R).ZoomOK (fun i => model (l i))

namespace Desk

open Geometry.Langlands

variable {J : Type*} [SemilatticeInf J] {P : FG (UFrame.repeating U μ).cat}
variable (q : Desk μ P J) {B : J}

theorem leMap_eq {x y : J} (h : x ≤ y) (l : q.view x ≤ q.view y) :
    leMap (q.chart x) (q.chart y) l = (E).fb.map (q.move h) :=
  (Integral.lift_eq _ _ _ _).mpr ((q.square h).trans (Mor.seq_aid _).symm)

theorem monotone : Monotone q.view := by
  intro x y h
  have k := q.inf x y
  rw [inf_eq_left.mpr h] at k
  exact inf_eq_left.mp k.symm

variable (μ) in
private theorem mean_len (i : ι) (X : C) :
    (R).mean i X = len (R).cat ((U).repeatMap μ X) :=
  tendsto_nhds_unique tendsto_const_nhds ((R).transfers ((U).repeatMap μ X))

variable (μ) in
private theorem mean_rk (i : ι) {X Y : C} (f : Mor X Y) :
    ((R).mean i).rk f = (len (R).cat).rk (((U).repeatMap μ).map f) :=
  tendsto_nhds_unique tendsto_const_nhds
    ((R).transfers.rk ((U).repeatMap μ X) ((U).repeatMap μ Y) (fun _ => f))

/-- A convergent sequence in the component of `B`. -/
structure Approx (B : J) where
  L : ι → J
  x : CForm P
  limit : Tendsto (fun i => Finish.mk (q.view (L i))) (U).f (𝓝 x)
  small : edist x (Finish.mk (q.view B)) ≠ ∞

namespace Approx

instance : Preorder (q.Approx B) := Preorder.lift Approx.L

def const (M : J) (h : edist (Finish.mk (q.view M)) (Finish.mk (q.view B)) ≠ ∞) :
    q.Approx B :=
  ⟨fun _ => M, _, tendsto_const_nhds,h⟩

def origin (B : J) : q.Approx B := const q B (by simp)

variable {q}

def meet (a b : q.Approx B) : q.Approx B where
  L i := a.L i ⊓ b.L i
  x := a.x ⊓ b.x
  limit := by simpa [q.inf] using a.limit.inf_nhds b.limit
  small := by
    have h := EBT.edist_inf a.x b.x (Finish.mk (q.view B)) (Finish.mk (q.view B))
    simpa only [inf_idem] using ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨a.small,b.small⟩) h

variable (a b c : q.Approx B)

theorem meet_left : meet a b ≤ a := fun _ => inf_le_left
theorem meet_right : meet a b ≤ b := fun _ => inf_le_right

theorem finite : edist a.x b.x ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨a.small,by rw [edist_comm]; exact b.small⟩)
    (edist_triangle a.x _ b.x)

theorem ok : (R).ZoomOK (fun i => q.model (a.L i)) := q.ok _

@[instance_reducible] def obj := (R).zoom _ a.ok

@[instance_reducible] def objGen := gen (R).cat a.obj

theorem rank : len (FG (R).cat) a.objGen = len (FG (R).cat) P := by
  rw [objGen,len_gen]
  apply tendsto_nhds_unique ((R).transfers (win 1 a.obj))
  refine tendsto_const_nhds.congr fun i => ?_
  change _ = (R).mean i (win 1 (q.model _))
  rw [mean_len]
  change _ = len _ (win 1 ((E).fb _))
  rw [(q.chart _).win_len,max_eq_left (by norm_num),one_mul]

variable {a b c}

def go (h : a ≤ b) : Mor a.obj b.obj :=
  (R).zoomMap a.ok b.ok (fun i => q.move (h i))

theorem go_trans (h : a ≤ b) (k : b ≤ c) :
    go h ≫ₐ go k = go (h.trans k) := by
  rw [go,go,go,← LocalRecipe.zoomMap_seq]
  simp only [q.trans]

/-- Uniform codimension bound on all windows. -/
theorem bound (h : a ≤ b) (d : ℝ) :
    ENNReal.ofReal (max d 0 * len (FG (R).cat) P - (len (R).cat).rk ((win d).map (go h))) ≤
      edist b.x a.x := by
  let f i := (win d).map (q.move (h i))
  rw [go,LocalRecipe.win_zoomMap]
  apply le_of_tendsto_of_tendsto
    (ENNReal.tendsto_ofReal (tendsto_const_nhds.sub ((R).transfers.rk (win d a.obj) (win d b.obj) f)))
    (b.limit.edist a.limit)
  refine Eventually.of_forall fun i => ?_
  dsimp only
  rw [mean_rk]
  have l := q.monotone (h i)
  change ENNReal.ofReal (_ - (len _).rk ((win d).map ((E).fb.map (q.move (h i))))) ≤ _
  rw [← q.leMap_eq _ l,edist_mk,← defect_add_rk l (q.chart _) (q.chart _) d]
  rw [add_sub_cancel_right, ← wgap_defect]
  exact (wgap_le ..).trans (egap_le_edist ..)

def gmap (h : a ≤ b) : Mor a.objGen b.objGen := (gen (R).cat).map (go h)

theorem isIso (h : a ≤ b) : (gmap h).IsIso := by
  rw [(len_faithful _).isIso_iff,a.rank,b.rank,and_self]
  apply le_antisymm (((len _).rk_le_src _).trans_eq a.rank)
  have t : Tendsto (fun d : ℝ => (edist b.x a.x).toReal / d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [← add_zero ((len _).rk _)]
  refine ge_of_tendsto ((tendsto_gen_rank (go h)).add t) ?_
  filter_upwards [eventually_gt_atTop 0] with d hd
  rw [← add_div, le_div_iff₀ hd,mul_comm]
  have m := (ENNReal.ofReal_le_iff_le_toReal (finite b a)).mp (bound h d)
  rw [max_eq_left hd.le] at m
  exact sub_le_iff_le_add'.mp m

theorem gmap_trans (h : a ≤ b) (k : b ≤ c) :
    gmap h ≫ₐ gmap k = gmap (h.trans k) := by
  unfold gmap
  rw [← AF.map_seq,go_trans]

variable (q) in
def anchor (B : J) : IsoA (origin q B).objGen P :=
  (q.chart B).iso

def link (a : q.Approx B) : IsoA a.objGen P :=
  (isIso (meet_left a (origin q B))).iso.symm.trans
    ((isIso (meet_right a (origin q B))).iso.trans (anchor q B))

theorem link_lower (h : c ≤ a) (k : c ≤ origin q B) :
    gmap h ≫ₐ a.link.hom = gmap k ≫ₐ (anchor q B).hom := by
  have hc : c ≤ meet a (origin q B) := fun i => le_inf (h i) (k i)
  let l := (isIso (meet_left a (origin q B))).iso
  rw [← gmap_trans hc (meet_left a (origin q B)), ← gmap_trans hc (meet_right a (origin q B)),
    Mor.seq_assoc,Mor.seq_assoc]
  congr 1
  change l.hom ≫ₐ l.inv ≫ₐ _ = _
  rw [← Mor.seq_assoc,l.hom_inv,Mor.aid_seq]
  rfl

theorem link_nat (h : a ≤ b) :
    gmap h ≫ₐ b.link.hom = a.link.hom := by
  apply (isIso (meet_left a (origin q B))).cancel_left.mp
  rw [← Mor.seq_assoc,gmap_trans,link_lower _ (meet_right a (origin q B)),link_lower _ (meet_right a (origin q B))]

def stamp (a : q.Approx B) : LForm P :=
  ofIso a.obj a.link

def chart (a : q.Approx B) : a.stamp.Chart a.obj := ofIsoChart _ _

theorem square (h : a ≤ b) :
    (gen _).map (go h) ≫ₐ b.chart.iso.hom = a.chart.iso.hom ≫ₐ aid _ :=
  (link_nat h).trans (Mor.seq_aid _).symm

theorem stamp_le (h : a ≤ b) : a.stamp ≤ b.stamp := by
  rw [LForm.le_iff,a.chart.integral_iff b.chart]
  exact ⟨_,square h⟩

theorem stamp_close (h : a ≤ b) :
    edist b.stamp a.stamp ≤ edist b.x a.x := by
  have l := stamp_le h
  have m : leMap a.chart b.chart l = go h :=
    (Integral.lift_eq _ _ _ _).mpr (square h)
  rw [LForm.edist_of_le l]
  refine iSup_le fun d => ?_
  rw [wgap_defect l]
  have e := defect_add_rk l a.chart b.chart d
  rw [m] at e
  rw [← eq_sub_iff_add_eq] at e
  rw [e]
  exact bound h d

theorem stamp_lip (a b : q.Approx B) :
    edist a.stamp b.stamp ≤ edist a.x b.x := by
  apply (edist_triangle _ (meet a b).stamp _).trans
  rw [edist_comm _ b.stamp]
  apply (add_le_add (stamp_close (meet_left a b)) (stamp_close (meet_right a b))).trans
  change edist a.x (a.x ⊓ b.x) + edist b.x (a.x ⊓ b.x) ≤ _
  rw [EBT.edist_of_le inf_le_left, EBT.egap_inf, inf_comm,
    EBT.edist_of_le inf_le_left,EBT.egap_inf, ← EBT.edist_eq]


theorem stamp_const (x : J) (h : edist (Finish.mk (q.view x)) (Finish.mk (q.view B)) ≠ ∞) :
    (const q x h).stamp = q.view x := by
  -- Check both chart maps after a common meet.
  -- anchor naturality
  suffices k : (const q x h).link = (q.chart x).iso by
    unfold stamp
    rw [k]
    exact (q.chart x).ok
  let m := meet (const q x h) (origin q B)
  let l : m ≤ const q x h := meet_left _ _
  let k : m ≤ origin q B := meet_right _ _
  apply IsoA.ext
  apply (isIso l).cancel_left.mp
  rw [link_lower l k]
  exact (q.square (x := x ⊓ B) inf_le_right).trans (q.square inf_le_left).symm

end Approx

theorem realizes (x : CForm P) (hx : x ∈ closure (Set.range (fun l => Finish.mk (q.view l)))) :
    ∃ M, Finish.mk M = x := by
  obtain ⟨u,hu,hu'⟩ := mem_closure_iff_seq_limit.mp hx
  choose L e using hu
  have hL : Tendsto (fun i => Finish.mk (q.view (L i))) atTop (𝓝 x) :=
    hu'.congr fun i => (e i).symm
  have he : Tendsto (fun i => edist x (Finish.mk (q.view (L i)))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := x)).edist hL)
  obtain ⟨i,hi⟩ := (he.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  obtain ⟨k,hk⟩ := UFrame.CI.exists_tendsto U
  let a : q.Approx (L i) := ⟨L ∘ k,x,hL.comp hk,hi.ne⟩
  refine ⟨a.stamp,edist_eq_zero.mp <| nonpos_iff_eq_zero.mp ?_⟩
  refine le_of_tendsto_of_tendsto (tendsto_const_nhds.edist hL) he ?_
  filter_upwards [he.eventually (gt_mem_nhds ENNReal.zero_lt_top)] with j hj
  have k : edist (Finish.mk (q.view (L j))) (Finish.mk (q.view (L i))) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨(edist_comm ..).trans_lt hj |>.ne,hi.ne⟩)
      (edist_triangle _ x _)
  have h := a.stamp_lip (.const q (L j) k)
  rw [Approx.stamp_const] at h
  rw [edist_mk]
  exact h

end Desk
end OAI.NumberTheory.Langlands.Realization
