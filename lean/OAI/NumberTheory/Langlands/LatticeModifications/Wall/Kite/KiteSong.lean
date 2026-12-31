module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.KiteCastle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite.KiteRig
import OAI.NumberTheory.Langlands.AG.ImageCover

/-! # Adorning the full and empty side -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space QC

namespace Kite
variable {R : Roster} {W : Shape R} {T : Trait W} {l : ℕ} {n : ℕ+}

open GD

private lemma empty_eq {X : Space R.k} [Zariski X] (e : IsEmpty X.Pt) {A} (x y : X A) : x = y := by
  simpa using congrArg (fun f : Spec A ⟶ X => f.app (𝟙 A))
    (hom_eq_of_empty ⟨fun p => e.false (ptMap (ofPoint x) p)⟩ (ofPoint x) (ofPoint y))

private lemma move_empty (tr : Moves R)
    {X Y : Space R.k} {G : GD X} {H : GD Y} {d}
    [Zariski X] [Zariski Y] [Zariski G.arr] [Zariski H.arr]
    (ex : IsEmpty X.Pt) (ey : IsEmpty Y.Pt)
    (a : Approximable R.p H) (b : SmoothModel R.p Y d) :
    Approximable R.p G ∧ ∃ d, SmoothModel R.p X d := by
  obtain ⟨f⟩ := nonempty_iso_of_empty ex ey
  have eg : IsEmpty G.arr.Pt := ⟨fun p => ex.false (ptMap G.src p)⟩
  have eh : IsEmpty H.arr.Pt := ⟨fun p => ey.false (ptMap H.src p)⟩
  obtain ⟨u⟩ := nonempty_iso_of_empty eg eh
  let g : G.Map H f.hom := ⟨u.hom, fun _ => empty_eq ey _ _, fun _ => empty_eq ey _ _,
    fun _ _ _ => empty_eq eh _ _⟩
  have : IsIso g.arr := inferInstanceAs (IsIso u.hom)
  exact ⟨(tr g).mpr a, d, (PerfectEquiv.of_isIso R.p f.hom).smoothModel_iff.mpr b⟩


lemma nil (X : Space R.k) : IsEmpty (X.onSet ∅).space.Pt := by
  refine ⟨fun p => ?_⟩
  induction p with | point A x q => exact x.2 q

variable [CourtyardAPI R.k] [ChartedAPI R.k] [Gr.StageAPI R.k]

lemma sings_empty (tr : Moves R) (h : 0 < l)
    (Z : Lug W l) (z : PerfectQP Z.space) (e : IsEmpty Z.space.Pt) :
    Sings Z := by
  let U := (AffSpace (pt R.k) Unit).onSet ∅
  obtain ⟨q, s, d⟩ := CourtyardAPI.layout (f := U.ι) (openImm_onSet isOpen_empty)
  let a := Gr.Ac.trivial (W.castle l) U.space
  have ha := Gr.StageAPI.stage_of_affine a q s ⟨_, d⟩ (.of_empty (nil _))
  have b := (s.smoothModel R.p d).perfection
  have := b.1
  have := (W.castle_geometry l).1
  have : Zariski (a.perfection R.p).gd.arr :=
    inferInstanceAs (Zariski ((W.castle l).perfection R.p ×ₛ U.space.perfection R.p))
  have := z.qcSepScheme
  have : PerfectQP Z.gd.arr := (Reframe.src_pqpRep _ _).domain z
  have := this.qcSepScheme
  exact move_empty tr e ⟨fun p => (nil _).false (ptMap (perfection.proj R.p U.space) p)⟩
    (ha.approx R.p (W.kite_actor h)) b


def blankStage {X : Space R.k} {j : ℕ∞} {x : X ⟶ W.inputs} (a : Reframe j x) : Stage a where
  space := (X.onSet ∅).space
  map := (X.onSet ∅).ι
  input := (X.onSet ∅).ι ≫ x
  act := {
    act := fun b x h => ⟨a.act b x.1 h, x.2⟩
    app_act := fun _ _ _ => a.app_act ..
    map_act := fun _ _ _ _ => Subtype.ext (a.map_act ..)
    act_one := fun _ => Subtype.ext (a.act_one ..)
    act_mul := fun _ _ _ ha hb => Subtype.ext (a.act_mul _ _ _ ha hb) }
  equivariant := Reframe.equivariant_mk (fun _ => rfl) (fun _ _ _ => rfl)

def blank (W : Shape R) (l : ℕ) : Lug W l := blankStage _

omit [CourtyardAPI R.k] [ChartedAPI R.k] [Gr.StageAPI R.k] in
lemma blank_empty : IsEmpty (blank W l).space.Pt := nil _

omit [Gr.StageAPI R.k] in
lemma blank_pqp : PerfectQP (blank W l).space :=
  (W.atlas_pqp l).openImm (openImm_onSet isOpen_empty)

lemma sings_blank (tr : Moves R) (h : 0 < l) {m} (b : l ≤ m) :
    Sings ((blank W l).rise b) :=
  sings_empty tr (h.trans_le b) _
    (blank_pqp.pullback (W.atlas_pqp m) (W.atlas_pqp l).charted ((blank W l).rise_pullback b))
    ⟨fun p => blank_empty.false (ptMap ((blank W l).riseMap b) p)⟩


def full (W : Shape R) (l : ℕ) : Lug W l :=
  Stage.trivial _

lemma sings (tr : Moves R) (h : 0 < l) : Sings (full W l) := by
  obtain ⟨q, s, d⟩ := W.table_geometry l
  have := (W.atlas_pqp l).qcSepScheme
  exact ⟨(tr (W.costumeMap l)).mpr ((W.kite_stage l).approx R.p (W.kite_actor h)), _,
    (PerfectEquiv.of_isIso R.p (W.script l)).smoothModel_iff.mpr
      (s.smoothModel R.p d).perfection⟩

lemma sings_full (tr : Moves R) (h : 0 < l) {m} (b : l ≤ m) :
    Sings ((full W l).rise b) :=
  Sings.rise tr (sings tr (h.trans_le b) (W := W)) b
    (.mk' rfl (fun _ _ _ _ v => v) (fun _ _ _ e => ⟨_, e.symm, rfl⟩))
    (W.equivariant_forget _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kite
