module
public import OAI.NumberTheory.ShaAV.Metric.Group

/-!
# Invariances of metrics

Weights are determined by their functional equation with bounded distortion;
in particular they depend only on the restriction of the absolute value
to a field of definition containing the point.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

namespace SAV

variable {g : AutC} {K : Amb} {w w' : World}

namespace PV

variable {X : PV}

lemma Stable.size_act (hg : X.Stable g) (w : World) (x : X) :
    X.size w (X.act g x) = X.size (wact w g) x :=
  w.sup_congr fun i => by rw [hg.coord_act, v_wact]

lemma Stable.chord_act (hg : X.Stable g) (w : World) (x y : X) :
    X.chord w (X.act g x) (X.act g y) = X.chord (wact w g) x y := by
  unfold chord
  rw [hg.size_act, hg.size_act]
  congr 1
  apply w.sup_congr
  intro p
  simp only [hg.coord_act, v_wact, map_sub, map_mul]

lemma Stable.peak_act (hg : X.Stable g) (w : World) (x : X) (i : X.ι) :
    X.Peak w (X.act g x) i ↔ X.Peak (wact w g) x i := by
  simp only [Peak, hg.size_act, hg.coord_act, v_wact]

variable {x y : X}

lemma Rat.size_eq (hx : X.Rat K x) (h : ∀ z ∈ K, w.v z = w'.v z) :
    X.size w x = X.size w' x :=
  w.sup_congr fun i => h _ (hx i)

lemma Rat.chord_eq (hx : X.Rat K x) (hy : X.Rat K y) (h : ∀ z ∈ K, w.v z = w'.v z) :
    X.chord w x y = X.chord w' x y := by
  unfold chord
  rw [hx.size_eq h, hy.size_eq h]
  congr 1
  exact w.sup_congr fun _ => h _ (K.sub_mem (K.mul_mem (hx _) (hy _))
    (K.mul_mem (hx _) (hy _)))

lemma Rat.over_size (hx : X.Rat K x) : Over K (fun w => X.size w x) :=
  fun _ _ h => hx.size_eq fun _ hz => over_v hz h

lemma Rat.over_chord (hx : X.Rat K x) (hy : X.Rat K y) :
    Over K (fun w => X.chord w x y) :=
  fun _ _ h => hx.chord_eq hy fun _ hz => over_v hz h

end PV

namespace AV

lemma Stable.gap_act {X : AV} (hg : X.Stable g) (w : World) (x y : X) :
    X.gap w (X.act g x) (X.act g y) = X.gap (wact w g) x y := by
  unfold gap
  rw [← hg.surjective.iSup_comp]
  exact iSup_congr fun z => by rw [← hg.act_add, ← hg.act_add, hg.chord_act]

variable [MetricKit] (X : AV) [X.Standard] [X.Algebraic]

private lemma weight_le_of {x y : X}
    (h : ∀ n : ℕ,
      w.v (X.normer n x) * X.size w (n • x) =
      w'.v (X.normer n y) * X.size w' (n • y)) :
    X.weight w x ≤ X.weight w' y := by
  by_contra! hlt
  have hv : 1 < X.weight w x / X.weight w' y := by mist only [hlt]
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (X.slack w * X.slack w') hv
  have hn' := hn.trans_le (pow_le_pow_right₀ hv.le (Nat.le_self_pow (by decide : 2 ≠ 0) n))
  apply hn'.not_ge
  rw [div_pow]
  mist only [X.weight_upper w (n • x), X.weight_lower w' (n • y),
    h n, X.weight_normer_nat w n x, X.weight_normer_nat w' n y]

lemma weight_eq_of {x y : X}
    (h : ∀ n : ℕ,
      w.v (X.normer n x) * X.size w (n • x) =
      w'.v (X.normer n y) * X.size w' (n • y)) :
    X.weight w x = X.weight w' y :=
  le_antisymm (X.weight_le_of h) (X.weight_le_of fun n => (h n).symm)

lemma weight_eq_of_v_eq (h : w.v = w'.v) (x : X) :
    X.weight w x = X.weight w' x :=
  X.weight_eq_of fun _ => by simp [PV.size, World.sup, h]

variable {X}

lemma Stable.weight_act (hg : X.Stable g) (w : World) (x : X) :
    X.weight w (X.act g x) = X.weight (wact w g) x :=
  X.weight_eq_of fun n => by rw [hg.normer_act, ← hg.act_nsmul, hg.size_act, v_wact]

lemma Stable.weight_transport (hg : X.Stable g) (h : ∀ z, w.v (g z) = w'.v z) (x : X) :
    X.weight w (X.act g x) = X.weight w' x := by
  rw [hg.weight_act]
  exact X.weight_eq_of_v_eq (by ext; simp only [v_wact, h]) x

variable {x : X}

lemma Defined.weight_eq (hX : X.Defined K) (hx : X.Rat K x)
    (h : ∀ z ∈ K, w.v z = w'.v z) : X.weight w x = X.weight w' x :=
  X.weight_eq_of fun n => by rw [h _ (hX.normer_mem _ hx), (hX.rat_nsmul n hx).size_eq h]

lemma Defined.over_weight (hX : X.Defined K) (hx : X.Rat K x) :
    Over K (fun w => X.weight w x) :=
  fun _ _ h => hX.weight_eq hx fun _ hz => over_v hz h

lemma Defined.over_log_weight (hX : X.Defined K) (hx : X.Rat K x) :
    Over K (fun w => Real.log (X.weight w x)) :=
  fun _ _ h => congrArg _ (hX.over_weight hx h)

end AV
end SAV
