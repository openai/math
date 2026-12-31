module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Exchange
public import OAI.NumberTheory.Langlands.AG.TinyAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Bud

/-!
# Testing ideals on the special fibre
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Crewed

variable {R : Roster} {S : Shape R} {O P : Layer S}

namespace Crewed

open Langlands

variable {M : Farm O}

abbrev seed (M : Farm O) : QIdeal M.space := QIdeal.spanOne M.param.sec

lemma seed_vanishing (M : Farm O) : (seed M).vanishing = M.param.sec.zeroSet := by
  ext p
  induction p using Pt.inductionField with
  | point K x =>
    rw [QC.Sec.zeroSet_field]
    change (QIdeal.spanOne _).val x ≤ ⊥ ↔ _
    rw [QIdeal.val_spanOne, Ideal.span_singleton_le_iff_mem]
    rfl

lemma seed_weed (M : Farm O) : Weed M.job (seed M) :=
  ⟨QIdeal.fg_spanOne _, by
    change M.param.sec.zeroSetᶜ ⊆ (seed M).vanishingᶜ
    rw [seed_vanishing]⟩

lemma center (m : M.Climate) : Tiny.Center M.param.sec.zeroSet M.spIncl :=
  ⟨m.charted, m.sp, m.closed, m.range⟩

lemma seed_center (m : M.Climate) : Tiny.Center (seed M).vanishing M.spIncl := by
  rw [seed_vanishing]
  exact center m

lemma seed_test {L} (t : M.Test L) :
    (seed M).pull L.src = (seed M).pull L.dst := by
  have e : (M.param.sec.pull L.src : (QC.unit _).Sec) = M.param.sec.pull L.dst :=
    QC.Sec.ext fun _ x => (Job.t_val (X := L.job) (Y := M.job) t.t x).symm
  rw [seed, QIdeal.pull_spanOne, QIdeal.pull_spanOne]
  exact congrArg _ e

abbrev panel (M : Farm O) (L : Link M.job) := pb L.src M.spIncl

/-- Special arrows tracking the link. -/
structure Track (M : Farm O) (L : Link M.job) where
  test : M.Test L
  arr : panel M L ⟶ M.special.gd.arr
  start : arr ≫ M.special.gd.src = pb.snd L.src M.spIncl
  finish : arr ≫ M.special.gd.tgt ≫ M.spIncl = pb.fst _ _ ≫ L.dst

namespace Track
variable {L : Link M.job} (a : Track M L)

def src : panel M L ⟶ M.special.space := a.arr ≫ M.special.gd.src
def dst : panel M L ⟶ M.special.space := a.arr ≫ M.special.gd.tgt

lemma src_eq : a.src ≫ M.spIncl = pb.fst _ _ ≫ L.src := by
  rw [src, a.start]
  exact (pb.isPullback ..).w.symm

lemma dst_eq : a.dst ≫ M.spIncl = pb.fst _ _ ≫ L.dst :=
  a.finish

end Track

def Shine (a : Track M M.arrow) : Prop :=
  ∀ ⦃Z : Space R.k⦄ (v : Z ⟶ panel M M.arrow) (b),
    b ≫ M.gdSp.arr = v ≫ pb.fst _ _ → v ≫ a.arr = b

variable [ChartedAPI R.k]

lemma panel_center (m : M.Climate) {L} (t : M.Test L) :
    Tiny.Center ((seed M).pull L.src).vanishing (pb.fst L.src M.spIncl) := by
  have sq := pb.isPullback L.src M.spIncl
  refine ⟨t.charted, t.charted.pullback m.sp m.charted sq,
    ChartedAPI.closed_base m.closed sq.flip, ?_⟩
  rw [sq.range_ptMap, m.range, QIdeal.vanishing_pull, seed_vanishing]

lemma tracks (m : M.Climate) {L} (t : M.Test L) :
    Nonempty (Track M L) := by
  obtain ⟨a, h, k⟩ := t.projects (panel_center m t).special _ _ (pb.isPullback ..).w.symm
  exact ⟨⟨t, a, h, k⟩⟩

lemma shines [ClimateAPI S] (m : M.Climate) :
    ∃ a : Track M M.arrow, Shine a := by
  obtain ⟨a, h, k, s⟩ := m.mirrors (panel_center m m.arrow).special _ _
    (pb.isPullback ..).w.symm
  exact ⟨⟨m.arrow, a, h, k⟩, s⟩

lemma trace_test (m : M.Climate) {K} (k : M.Level K)
    {J} (h : Tiny.Lift (seed M) M.spIncl K J)
    {L} (t : M.Test L) :
    ∀ᶠ n in atTop, (J n).pull L.src = (J n).pull L.dst := by
  obtain ⟨a⟩ := tracks m t
  exact h.eq (seed_test t) (panel_center m t) a.src_eq a.dst_eq (k.2.pull _)

variable [TinyAPI R.k]

lemma trace_plot (m : M.Climate) {K} (k : M.Level K)
    {s : Set (Link M.job)} (hs : s.Finite) (ht : ∀ L ∈ s, M.Test L) :
    ∃ I, Weed M.job I ∧ I.pull M.spIncl = K ∧
      ∀ L ∈ s, I.pull L.src = I.pull L.dst := by
  obtain ⟨J, h⟩ := TinyAPI.lift (seed_weed M).fg (seed_center m) k.1
  obtain ⟨n, e⟩ := (hs.eventually_all.mpr fun L hl => trace_test m k h (ht L hl)).exists
  exact ⟨_, ⟨h.fg n, (seed_weed M).good.trans (QIdeal.good_mono (h.le n))⟩,
    h.pull n, e⟩

variable [ClimateAPI S] [StampAPI] [RakeAPI R.toGround]

lemma trace_win {B : Bunker S} (h : B.Harvest) (i : B.I)
    {K} (k : (B.M i).Level K) :
    ∃ j, ∃ f : (B.M j).Map (B.M i),
      f.transplant ∈ B.moves i j ∧ ∃ I D, Prize f I D ∧
        (D.pull (B.M j).gdSp).stamp.ideal = K.pull f.special.map := by
  obtain ⟨s, hs, ht, r⟩ := exchange h i
  obtain ⟨I, w, e, t⟩ := trace_plot (h.climate i) k hs ht
  obtain ⟨j, f, p, D, d⟩ := r w t
  refine ⟨j, f, p, I, D, d, ?_⟩
  change (D.stamp.ideal).pull (B.M j).spIncl = _
  rw [d.ideal, ← QIdeal.pull_comp, ← f.comm, QIdeal.pull_comp, e]

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
