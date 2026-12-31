module
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Syntax

/-!
# Screen gate coordinates and windows
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

open AG Space Shape Scene MulOpposite

variable {R : Roster} {S : Shape R} {D : Setting R}


def gate (X : Screen D S) (b : Badge S R.home) (d : D.Stone) : X.space R.home :=
  X.spIncl.app (X.reading.pick b.inspector d)

section
variable (X : Screen D S) (b : Badge S R.home) (d : D.Stone)

lemma gate_t : X.t.app (gate X b d) = (0 : R.Coord _) :=
  (X.reading.pick b.inspector d).2

lemma gate_base : X.base.app (gate X b d) = b.low X.level :=
  X.reading.base ..

lemma gate_smul (j : R.JAll) : gate X (j • b) d = gate X b (op j • d) := by
  simp only [gate,Badge.smul_inspector,X.reading.shift]

lemma gate_act (c hc) :
    gate X (b.act c hc) d =
      X.lift 0 (Actor.lower le_top c) (gate X b d) (hc.lower _) (allowed_zero _) := by
  rw [gate, Badge.act_inspector, ← X.reading.reframe]
  rfl

lemma gate_act_still (c hc) (h : Actor.lower (m := X.level) le_top c = 1) :
    gate X (b.act c hc) d = gate X b d := by
  rw [gate_act]
  exact (X.lift_congr rfl h rfl).trans (X.lift_one _ _ (allowed_zero _))

end

variable {X Z : Screen D S} {b b' : Badge S R.home} {d d' : D.Stone}

lemma gate_map (le : X ≤ Z) (h : gate Z b d = gate Z b' d') :
    gate X b d = gate X b' d' := by
  obtain ⟨k⟩ := le
  rw [gate,gate,← k.reads, ← k.reads]
  congr 2
  exact Subtype.ext h

variable {a : Axle D S}

lemma window_gate (ex : X.Exhibits a.b a.U) (h : gate X a.b d = gate X a.b d') :
    d ∈ a.window ↔ d' ∈ a.window :=
  ex d d' (Subtype.ext h)

lemma sat_gate (ex : X.Exhibits a.b a.U) (h : gate X a.b d = gate X a.b d') (hd : d ∈ a.sat) :
    d' ∈ a.sat := by
  obtain ⟨j,hj,w⟩ := hd
  refine ⟨j,hj,(window_gate ex ?_).mp w⟩
  obtain ⟨c,hc,e⟩ := hj
  rw [← gate_smul,← gate_smul,e,gate_act,gate_act]
  exact X.lift_congr rfl rfl h

/-- Choose remarking at an exactly prescribed final badge. -/
lemma remark (h : b.data = b'.data) : ∃ j : R.JAll, j • b = b' := by
  let k (i : R.I) := b'.g i / b.g i
  have hk (i) : R.ratF R.home (k i) = k i := by
    unfold k
    rw [map_div]
    calc
      _ = (R.ratF R.home (b'.g i) * S.trip b'.data i) /
          (R.ratF R.home (b.g i) * S.trip b.data i) := by rw [h,mul_div_mul_right_eq_div]
      _ = _ := congrArg₂ _ (b'.mark i).symm (b.mark i).symm
  let j : R.JAll := fun i => J.mk (k i) (hk i)
  refine ⟨j, Badge.ext h (funext fun i => ?_)⟩
  rw [Badge.smul_g]
  have e : R.ratConst R.home (j i) = k i := by
    change R.ratMap (fromBase R.home) (k i) = _
    rw [show fromBase R.home = _ from fromBase_baseAlg]
    exact R.ratMap_id _
  rw [e]
  exact div_mul_cancel _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
