module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Center

/-!
# Rays related by a full actor have the same fee readings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape
variable {R : Roster} {D : Setting R} {b : Bar R}
  {S : Shape R} {O : Layer S} {T : Trait S} {M : Model O T}
  {p : Scan D O.reed} {r : Ray S b} {d : D.Stone}

lemma Bar.stop (b : Bar R) (T : Trait S) :
    S.inputs.map b.red (T.input.app b.t) = (0 : S.inputs b.k) := by
  erw [← T.input.naturality,b.zero,T.input_zero]

lemma Bar.landed {a : S.Actor ⊤ b.v.R} (ha : a.Fits (T.input.app b.t)) :
    (Actor.map b.red a).Fits 0 := by
  rw [← b.stop T]
  exact ha.map _

def Wake (T : Trait S) (r s : Ray S b) : Prop :=
  ∃ (a : S.Actor ⊤ b.v.R) (h : a.Fits (T.input.app b.t)),
    h.act r.x = s.x ∧ (Bar.landed h).actInspector r.i = s.i

lemma Wake.val [ChartedAPI R.k] (v : M.Valid) {s : Ray S b}
    (w : Wake T r s)
    {x y} (hx : Here M p r d x) (hy : Here M p s d y) :
    hx.val = hy.val := by
  obtain ⟨a,h,hr,hi⟩ := w
  let c : S.Actor O.level b.v.R := Actor.lower le_top a
  have hc : c.Fits (M.input.app x) := by
    rw [M.input_eq,hx.time]
    exact h.lower _
  refine VDivR.eval_edge b.v hx.nz (a := ⟨x,c,hc⟩) ⟨rfl,?_⟩ hy.nz
  refine Here.uniq v ?_ hy
  let z := M.act.act c x hc
  change Here M p s d z
  have ht : O.t.app (M.map.app x) = b.t := hx.time
  have hw : Allowed (O.t.app (M.map.app x)) (T.input.app b.t) := by
    rw [ht]; exact T.allowed _
  have g : M.map.app z = O.lift (T.input.app b.t) c (M.map.app x) (h.lower _) hw :=
    (M.equivariant.act c x hc).trans
      (O.lift_congr (congrArg T.input.app ht) rfl rfl)
  constructor
  · change O.t.app _ = _
    erw [g,O.t_lift,ht]
  · erw [g,O.base_lift,hx.data,← hr]
    exact (h.forget_act ..).symm
  · erw [g,O.map_lift,← hi,← p.reframe]
    exact O.lift_congr (b.stop T) (Actor.lower_map ..).symm hx.pick

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
