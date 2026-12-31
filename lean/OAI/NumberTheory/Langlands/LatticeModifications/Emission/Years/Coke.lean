module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Aglet
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Lane
public import OAI.NumberTheory.Langlands.LatticeModifications.DykeSpring
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Scenery.Stamp
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-! Swell stacks and singleton labels at a bare step packet -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
open PIT Supply Stamen Cuisine Cache.Freight Filter
open scoped Ac

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {x : Years K T}
    {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : T.Records}
    (g : x.Grown U p s F m) [Serre.Available.{0}]

include g in
lemma stack_swell {a} (h : ((x.stage U).hedge m F).Grown a)
    (q : ((x.stage U).bill F m).test.Packet) (w : F.White (a.width + q.val.tag.width)) :
    Swell (x.machine m) (m.station U F) (a.width + q.val.tag.width)
      (stack ((x.stage U).bill F m).stamp.batch a.box q.val.box) (a.year + q.val.tag.year) (m.mark F)
      (rank _ U a.box * ((x.stage U).bill F m).test.rank q) := by
  obtain ⟨_,k⟩ := g
  have z : ((x.stage U).bill F m).edict.loom.OK q.val := q.ok
  exact (k.scenery.final k.decks).stack_swell (h.parcel (0:Idle)) z.toParcel k.scenery.roles_disjoint w

variable {M : Machine I} (H : Hedge M)

omit [Serre.Available] in
lemma fuel_ready : H.Ready 0 := by
  refine ⟨Usage.empty, ?_⟩
  refine (Approaches.const (show H.st.F.supports (0:Qty) from fun _ _ => rfl)).congr
    (Eventually.of_forall fun _ => ?_)
  exact Tokens.width_empty.symm

omit [Serre.Available] in
lemma fuel_grown {b} (hb : H.Ready b) : H.Grown (b.root M) :=
  ⟨hb.usage,hb.width,1,Eventually.of_forall fun _ => (Bench.rank_unit _).le⟩

omit [Serre.Available] in
lemma fuel_rank (b : Aglet I) (U : UFrame I) :
    rank M U (b.root M).box = 1 := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr fun i => ?_)
  exact ((Grain.weight_box ..).trans (Bench.rank_unit _)).symm

omit [Serre.Available] in
private lemma steps (stock : WellStocked H.st.U H.st.K H.st.F)
    (r : ManyRoles H.st.U H.roles) {w} (hw : H.st.F.White w) :
    ∃ b : Aglet I, H.Ready b ∧ b.width = w ∧ ∀ i, (b.w i).Steps := by
  obtain ⟨_,h⟩ := stock.has_opening
  obtain ⟨_,d,-⟩ := h.fresh r Spare.empty.roleSpare
  obtain ⟨u,k⟩ := d.bar (Wallet.const h.1 (x := 0) (fun _ _ => rfl)) (Wallet.const h.1 hw.supports)
    (.of_forall fun _ => le_rfl) (.of_forall fun _ => hw.nonneg)
  exact ⟨⟨_,w⟩,⟨u,(Approaches.const hw.supports).congr
    (k.mono fun _ e => (sub_zero w).symm.trans e.2.symm)⟩,rfl,fun _ => Lane.bar_steps⟩

omit [Serre.Available] in
private lemma label (t : Stamp M) (b : Aglet I) (hb : ∀ i, (b.w i).Steps) :
    ∃ A, Nonempty (Labels M A (stack t.batch ((0:Aglet I).root M).box (b.root M).box)) ∧
      ∀ i, (A i).Plain := by
  refine ⟨fun i => ((t.mark i).word ∪ ∅) ∪ b.w i, ⟨fun i =>
    Label.join (Label.join ⟨(),fun _ => rfl,rfl⟩ ⟨(),fun _ => rfl,rfl⟩
      (Finset.disjoint_empty_right _)) ⟨(),fun _ => rfl,rfl⟩ ?_⟩,fun i => ?_⟩
  · rw [Finset.union_empty]
    exact (Marker.disjoint_unmarked (hb i).unmarked _).symm
  · simp only [Finset.union_empty]
    exact (Marker.plain _).union (hb i).plain

include g in
lemma coke {w} (hw : F.White w) :
    let B := (x.stage U).bill F m
    ∃ q : B.test.Packet, q.val.tag.width = w ∧ B.test.rank q = 1 ∧
      ∃ A, Nonempty (Labels (x.machine m) A
            (stack B.stamp.batch ((0:Aglet I).root _).box q.val.box)) ∧ ∀ i, (A i).Plain := by
  intro B
  let L := B.edict.loom
  let R : Hedge (x.machine m) := ⟨L.st,L.roles,L.region,L.guard⟩
  obtain ⟨_,a⟩ := g
  obtain ⟨b,hb,e,p⟩ := steps R a.decks.wellStocked a.scenery.rolesTest hw
  have z : L.OK ((b.root _).sheet 0) := ⟨(fuel_grown R hb).parcel _,trivial⟩
  exact ⟨⟨_,z⟩,e,fuel_rank b U,label _ b p⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years
