module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.SideGate
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.AddSlices
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Strike

/-!
# Filtering strike pieces at a noise flag
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Arith

variable {R : Arith} [R.Coherent] {A Z B : Row R.B}

/-- Side noise compatible at a marker: the marker can be moved to target by a gate
agreeing with the standard gate both on joint heat and on the noise alone. -/
def Catenary (g : (A * Z).Iso B) (n : R.generic Z) (m : R.generic A)
    (q : R.generic B) : Prop :=
  ∃ f : (A * Z).Iso B,
    R.generic.act f (R.generic.mul m 0) = q ∧
    R.generic.act f (R.generic.mul 0 n) = R.generic.act g (R.generic.mul 0 n) ∧
    R.generic.act f (R.generic.mul m n) = R.generic.act g (R.generic.mul m n)

variable {g : (A * Z).Iso B} {n : R.generic Z}

lemma Catenary.test {m : R.generic A} {q} (h : Catenary g n m q)
    {x a u b : ℝ} (hx : u + b < x + a) :
    g.bdlGen.sub ((A.axes Z).rect (A.test m x) (Z.test n a)) ≤
      B.test q u ⊔ g.bdlGen.sub ((A.axes Z).right (Z.test n b)) := by
  obtain ⟨f,hq,h₁,h₂⟩ := h
  refine (g.bdlGen.sub.monotone (rect_test ..)).trans ?_
  rw [← Row.test_right, ← hq, ← Row.test_act, ← Row.test_act, ← h₁, ← h₂]
  simp only [Row.test_act, Row.test_left, Row.test_right]
  rw [← map_sup]
  exact f.bdlGen.sub.monotone (test_cross _ _ hx)

variable {G : Type} [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {X : Row R.B} {b : ℝ} {I : FBand b}
    {P : Profile G → X.bdl.Cut} (hp : P 0 = ⊥)
    {m : G → R.generic A} {q : G → R.generic B} {c : G → ℝ}

abbrev panel (X A : Row R.B) (P : Profile G → X.bdl.Cut)
    (I : FBand b) (m : G → R.generic A) :=
  strike X.bdl A.bdl P I (fun i => A.toScore (m i))

variable {κ z : ℝ} {i : G}

lemma panel_eq :
    panel X A P I m c κ z i =
      ⨆ t, (X.axes A).rect (P (stamp I i (clip c κ z i t))) (A.test (m i) t) :=
  rfl

lemma gate_panel (f : (A * Z).Iso B)
    (h : R.generic.act f (R.generic.mul (m i) 0) = q i) :
    (sideGate X f).bdlGen.sub
      (((X*A).axes Z).left (panel X A P I m c κ z i)) =
      panel X B P I q c κ z i := by
  rw [panel_eq,panel_eq]
  let left := ((X*A).axes Z)
  have : ∀ u : ℝ → _, left.left (⨆ t, u t) = ⨆ t, left.left (u t) :=
    left.leftHom.map_iSup
  rw [this,map_iSup]
  refine iSup_congr fun x => ?_
  rw [sideGate_left_rect, ← h, Row.test_act, Row.test_left]

include hp

lemma panel_bot (h : c i = 0) : panel X A P I m c κ z i = ⊥ := by
  simp [panel_eq,clip,h,stamp_zero,hp]

lemma panel_slice (h : ∀ i, c i ≠ 0 → Catenary g n (m i) (q i))
    (δ : ℝ) (hδ : 0 < δ) :
    AddSlices.Slice (X := X*A) (Y := X*B)
      (panel X A P I m c κ (z+2*δ)) (panel X B P I q c κ z)
      (sideGate X g) (Z.toScore n) δ where
  cross i := by
    by_cases hi : c i = 0
    · exact ⟨sideGate X g, ⊥, by rw [panel_bot hp hi,map_bot,map_bot], fun _ => rfl⟩
    obtain ⟨f,hf,h₁,_⟩ := h i hi
    refine ⟨_,_, gate_panel (m := m) f hf, fun t => ?_⟩
    rw [sideGate_right, sideGate_right]
    change (X.axes B).right (f.bdlGen.sub ((A.axes Z).right (Z.test n t))) = _
    rw [← Row.test_right, ← Row.test_act, h₁, Row.test_act, Row.test_right]
    rfl
  lower i a b hab := by
    rw [sideGate_right]
    by_cases hi : c i = 0
    · rw [panel_bot hp hi,IndepPair.bot_rect,map_bot]
      exact bot_le
    rw [panel_eq,panel_eq,IndepPair.iSup_rect,map_iSup]
    refine iSup_le fun x => ?_
    rw [sideGate_rect]
    let u := x - 2 * δ
    have le := (h i hi).test (show u + b < x + a by unfold u; linarith)
    refine ((X.axes B).rect_mono le_rfl le).trans ?_
    rw [IndepPair.rect_sup, show clip c κ (z+2*δ) i x = clip c κ z i u from ?_]
    · exact sup_le_sup (le_iSup_of_le u le_rfl) inf_le_right
    · unfold clip sel u
      rw [show x-(z+2*δ) = x - 2*δ - z by ring]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
