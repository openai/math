module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Reading
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic
import OAI.NumberTheory.Transcendence.Schanuel.CAT.Busemann

/-!
# Shear defects and entropy (§D3)
-/

@[expose] public section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

attribute [local instance] proveReading

section

variable {X Y Z W : Type}

/-- Synthesizes a gate in goals of the form `run ?gate s = t` with assignable
metavariable `?gate` and states `s,t` made of the same atomic states (matches
occurrences greedily in case of repeats; see `state_circuit`). -/
scoped macro "route_state" : tactic =>
  `(tactic| (state_circuit; first | exact self_seq_inv_cancel _ _ | rfl))

variable {A : StateSpace} {x : A X} {y : A Y}

lemma lineup_map {f : X → Z} {g : Y → W} (d : Z ≃ W)
    {e : X ≃ Y} (h : run e x = y) (k : ∀ p, g (e p) = d (f p)) :
    entropy x f = entropy y g := by
  rw [← h, entropy_run]
  apply entropy_congr
  · intro p q h
    dsimp only
    rw [k, k, h]
  · intro p q h
    dsimp only at h
    rw [k, k] at h
    exact d.injective h

lemma lineup {f : X → Z} {g : Y → Z} {e : X ≃ Y}
    (h : run e x = y) (k : ∀ p, g (e p) = f p) :
    entropy x f = entropy y g :=
  lineup_map (Equiv.refl Z) h k

lemma total_left (x : A X) (y : A Y) :
    entropy (x ⊠ y) Prod.fst = - A.length x :=
  (entropy_pack_left x y id).trans (entropy_id _)

lemma total_right (x : A X) (y : A Y) :
    entropy (x ⊠ y) Prod.snd = - A.length y :=
  (entropy_pack_right x y id).trans (entropy_id _)

lemma defect_run_expr [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
    defect f x y = entropy (run (shear f) (x ⊠ y)) Prod.snd + A.length y := by
  rw [entropy_run]
  rfl

end

lemma ok_D_sub {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :
    D x y - D y x = A.length x - A.length y := by
  have h : entropy (y ⊠ x) (fun p => p.2 - p.1) = entropy (x ⊠ y) (fun p => p.2 - p.1) := by
    apply lineup_map (Equiv.neg X)
    · route_state
    · simp
  simp [D, defect, h]

lemma ok_defect_nonneg {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) :
    0 ≤ defect f x y := by
  have h := entropy_axes (x ⊠ y) (shear f)
  simp only [shear_apply, length_pack, total_left] at h
  unfold defect
  linarith

lemma ok_defect_zero {A : StateSpace} {X Y : Type} [AddCommGroup Y] (x : A X) (y : A Y) :
    defect (fun _ => 0) x y = 0 := by
  simp [defect, total_right]

lemma ok_defect_eq_zero {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y)
    (h : run (shear f) (x ⊠ y) = x ⊠ y) :
    defect f x y = 0 := by
  rw [defect_run_expr, h, total_right, neg_add_cancel]

lemma ok_defect_shift {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X) (y : A Y) (s : ℝ) :
    defect f (A.shift x s) (A.shift y s) = defect f x y := by
  have := A.alphabet x
  have := A.alphabet y
  rw [defect_run_expr, defect_run_expr, ← shift_pack, run_shift, entropy_shift,
    length_shift, shannon_snd]
  ring

lemma ok_continuous_defect {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) :
    Continuous (fun p : A X × A Y => defect f p.1 p.2) :=
  ((continuous_entropy _).comp continuous_pack).add (A.continuous_length.comp continuous_snd)

lemma ok_defect_chord {A : StateSpace} {X Y : Type} [AddCommGroup Y]
    (f : X → Y) (x x' : A X) (y y' : A Y) (t : I) :
    defect f (chord x x' t) (chord y y' t) ≤
    (1 - t : ℝ) * defect f x y + t * defect f x' y' := by
  rw [defect, ← chord_pack, length_chord]
  unfold defect
  linear_combination entropy_chord (x ⊠ y) (x' ⊠ y') t (fun p => p.2 - f p.1)

open MeasureTheory in
lemma ok_defect_wCenter {A : StateSpace} {X Y : Type} [AddCommGroup Y]
    (f : X → Y) (x : C(Circle,A X)) (y : C(Circle,A Y)) :
    defect f (wCenter x) (wCenter y) ≤ ∫ z, defect f (x z) (y z) ∂circleMeasure := by
  have := A.alphabet (wCenter y)
  let z : C(Circle,A (X × Y)) :=
    ⟨fun p => x p ⊠ y p, continuous_pack.comp (x.continuous.prodMk y.continuous)⟩
  have hp := PreservesInterpolation.wMap_pack.map x y z (fun _ => rfl)
  unfold defect
  rw [hp, integral_add]
  · apply add_le_add (entropy_wCenter z _)
    simp_rw [length_neg]
    exact (A.anchorLine Y).neg.bus_wCenter y
  · exact loop_integrable ((continuous_entropy _).comp z.continuous)
  · exact loop_integrable (A.continuous_length.comp y.continuous)

lemma ok_defect_run {A : StateSpace} {X Y Z : Type} [AddCommGroup Y]
    (e : X ≃ Z) (x : A X) (y : A Y) (f : Z → Y) :
    defect f (run e x) y = defect (fun p => f (e p)) x y := by
  unfold defect
  apply congrArg (· + _)
  symm
  apply lineup
  · route_state
  · intro; rfl

lemma ok_defect_run_target {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (e : Y ≃+ Z) (x : A X) (y : A Y) (f : X → Z) :
    defect f x (run e.toEquiv y) = defect (fun p => e.symm (f p)) x y := by
  rw [defect, defect, length_run]
  apply congrArg (· + _)
  symm
  apply lineup_map e.toEquiv
  · route_state
  · simp

lemma ok_defect_pack {A : StateSpace} {X Y Z W : Type} [AddCommGroup Z] [AddCommGroup W]
    (f : X → Z) (g : Y → W) (x : A X) (y : A Y) (z : A Z) (w : A W) :
    defect (Prod.map f g) (x ⊠ y) (z ⊠ w) = defect f x z + defect g y w := by
  rw [defect, defect, defect, length_pack, add_add_add_comm _ (A.length z),
    ← entropy_pack]
  apply congrArg (· + _)
  apply lineup
  · route_state
  · intro; rfl

lemma ok_defect_pack_src {A : StateSpace} {X Y Z : Type} [AddCommGroup Z]
    (f : X → Z) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => f p.1) (x ⊠ y) z = defect f x z := by
  unfold defect
  apply congrArg (· + _)
  rw [← entropy_pack_left (x ⊠ z) y]
  apply lineup
  · route_state
  · intro; rfl

lemma defect_pack_src_right {A : StateSpace} {X Y Z : Type} [AddCommGroup Z]
    (f : Y → Z) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => f p.2) (x ⊠ y) z = defect f y z := by
  unfold defect
  apply congrArg (· + _)
  rw [← entropy_pack_right x (y ⊠ z)]
  apply lineup
  · route_state
  · intro; rfl

lemma ok_defect_pack_tgt {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (f : X → Y) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => (f p, 0)) x (y ⊠ z) = defect f x y := by
  have h : entropy (x ⊠ y ⊠ z) (fun p => p.2 - (f p.1, 0)) =
      entropy (x ⊠ y) (fun p => p.2 - f p.1) + entropy z id := by
    rw [← entropy_pack]
    apply lineup
    · route_state
    · intro p
      exact Prod.ext rfl (sub_zero _).symm
  rw [defect, h, entropy_id, length_pack, defect]
  ring

open Equiv
local infixr:70 " ≫ₑ " => Equiv.trans

lemma ok_entropy_key {A : StateSpace} {X Q K Y : Type} [AddCommGroup Y]
    (x : A X) (y : A Y) (e : X ≃ Q × K) (f : X → Y) (g : Y → Equiv.Perm Q) :
    entropy x (fun p => (e p).1) ≤
    entropy (x ⊠ y) (fun p => g (p.2 - f p.1) (e p.1).1) + defect f x y := by
  let q (a : X) := (e a).1
  let d := e.trans (Equiv.prodComm ..)
  let v (p : X × Y) := p.2 - f p.1
  let u p := g (v p) (q p.1)
  have h₁ :
      entropy (x ⊠ y) (fun p => q p.1) - A.length (x ⊠ y) ≤
        entropy (x ⊠ y) (fun p => (v p, q p.1)) +
        entropy (x ⊠ y) (fun p => d p.1) :=
    entropy_total_le (x ⊠ y)
      (shear f ≫ₑ prodComm .. ≫ₑ prodCongr (Equiv.refl _) d ≫ₑ (prodAssoc ..).symm)
  have h₂ :
      entropy (x ⊠ y) (fun p => (v p, u p)) ≤
      entropy (x ⊠ y) v + entropy (x ⊠ y) u :=
    entropy_pair_le (x ⊠ y)
      (shear f ≫ₑ prodComm .. ≫ₑ prodCongr (Equiv.refl _) e ≫ₑ (prodAssoc ..).symm ≫ₑ
        prodCongr (byKey g) (Equiv.refl _))
  have eq :
      entropy (x ⊠ y) (fun p => (v p, q p.1)) =
        entropy (x ⊠ y) (fun p => (v p, u p)) :=
    lineup_map (byKey g) (run_id _) (fun _ => rfl)
  rw [entropy_pack_left, entropy_pack_left, length_pack, eq, total_entropy] at h₁
  change entropy x q ≤ entropy (x ⊠ y) u + (entropy (x ⊠ y) v + A.length y)
  linarith

lemma ok_defect_triangle {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (f : X → Y) (g : Y → Z) (h : X → Z)
    (x : A X) (y : A Y) (z : A Z) :
    defect h x z ≤ defect f x y +
    defect (fun p => h p.1 + g (p.2 - f p.1)) (x ⊠ y) z := by
  have ht :
      entropy (x ⊠ z) (fun p => p.2 - h p.1) ≤
        entropy ((x ⊠ z) ⊠ y) (fun p => p.1.2 - h p.1.1 - g (p.2 - f p.1.1)) +
        defect (fun p => f p.1) (x ⊠ z) y :=
    ok_entropy_key (x ⊠ z) y (shear h ≫ₑ prodComm ..) (fun p => f p.1)
      (fun v => Equiv.subRight (g v))
  have hr : entropy ((x ⊠ z) ⊠ y) (fun p => p.1.2 - h p.1.1 - g (p.2 - f p.1.1)) =
      entropy ((x ⊠ y) ⊠ z) (fun p => p.2 - (h p.1.1 + g (p.1.2 - f p.1.1))) := by
    apply lineup
    · route_state
    · intro p
      exact (sub_sub p.1.2 _ _).symm
  rw [hr, ok_defect_pack_src] at ht
  unfold defect at ht ⊢
  linarith

lemma ok_defect_comp {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (f : X → Y) (g : Y →+ Z) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => g (f p)) x z ≤ defect f x y + defect g y z := by
  have h := ok_defect_triangle f g (fun p => g (f p)) x y z
  simpa [defect_pack_src_right] using h

lemma ok_defect_col {A : StateSpace} {X Y Z : Type} [AddCommGroup Y] [AddCommGroup Z]
    (f : X → Y) (g : X → Z) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => (f p,g p)) x (y ⊠ z) ≤ defect f x y + defect g x z := by
  have h :
      entropy (x ⊠ y ⊠ z) (fun p => p.2 - (f p.1,g p.1)) ≤
      entropy (x ⊠ y ⊠ z) (fun p => p.2.1 - f p.1) +
        entropy (x ⊠ y ⊠ z) (fun p => p.2.2 - g p.1) :=
    entropy_pair_le (x ⊠ y ⊠ z) (shear (fun p => (f p,g p)) ≫ₑ prodComm ..)
  have hl : entropy (x ⊠ y ⊠ z) (fun p => p.2.1 - f p.1) =
      entropy (x ⊠ y) (fun p => p.2 - f p.1) := by
    rw [← entropy_pack_left (x ⊠ y) z]
    apply lineup
    · route_state
    · intro; rfl
  have hr : entropy (x ⊠ y ⊠ z) (fun p => p.2.2 - g p.1) =
      entropy (x ⊠ z) (fun p => p.2 - g p.1) := by
    rw [← entropy_pack_left (x ⊠ z) y]
    apply lineup
    · route_state
    · intro; rfl
  rw [hl, hr] at h
  unfold defect
  rw [length_pack]
  linarith

lemma ok_defect_row {A : StateSpace} {X Y Z : Type} [AddCommGroup Z]
    (f : X → Z) (g : Y → Z) (x : A X) (y : A Y) (z : A Z) :
    defect (fun p => f p.1 + g p.2) (x ⊠ y) z ≤ defect f x z + defect g y z := by
  let s := (x ⊠ y) ⊠ z
  let u (p : (X × Y) × Z) := p.2 - (f p.1.1 + g p.1.2)
  have h : entropy s u - A.length s ≤
      entropy s (fun p => (p.1.1, u p)) + entropy s (fun p => (p.1.2, u p)) :=
    entropy_total_le s (shear (fun p => f p.1 + g p.2))
  have hl : entropy s (fun p => (p.1.1, u p)) =
      entropy x id + entropy (y ⊠ z) (fun p => p.2 - g p.1) := by
    rw [← entropy_pack]
    symm
    unfold s
    apply lineup_map (shear f)
    · route_state
    · intro p
      simp [u, sub_sub, add_comm]
  have hr : entropy s (fun p => (p.1.2, u p)) =
      entropy y id + entropy (x ⊠ z) (fun p => p.2 - f p.1) := by
    rw [← entropy_pack]
    symm
    unfold s
    apply lineup_map (shear g)
    · route_state
    · intro p
      simp [u, sub_sub]
  rw [hl, hr, entropy_id, entropy_id] at h
  unfold s u at h
  rw [length_pack, length_pack] at h
  unfold defect
  linarith

lemma ok_defect_add {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f g : X → Y) (x : A X) (y z : A Y) :
    defect (fun p => f p + g p) x y ≤ defect f x y + defect g x z + D y z := by
  have h := ok_defect_triangle g id (fun p => f p + g p) x z y
  simp only [id, add_assoc, add_sub_cancel] at h
  have k := ok_defect_row f id x z y
  simpa only [D, add_assoc, add_left_comm] using h.trans (add_le_add_right k _)

theorem proveDefectLaw : DefectLaw where
  defect_nonneg := @ok_defect_nonneg
  defect_zero := @ok_defect_zero
  defect_eq_zero := @ok_defect_eq_zero
  defect_shift := @ok_defect_shift
  D_sub := @ok_D_sub
  continuous_defect := @ok_continuous_defect
  defect_chord := @ok_defect_chord
  defect_wCenter := @ok_defect_wCenter
  defect_run := @ok_defect_run
  defect_run_target := @ok_defect_run_target
  defect_pack := @ok_defect_pack
  defect_pack_src := @ok_defect_pack_src
  defect_pack_tgt := @ok_defect_pack_tgt
  defect_row := @ok_defect_row
  defect_col := @ok_defect_col
  entropy_key := @ok_entropy_key
  defect_triangle := @ok_defect_triangle
  defect_comp := @ok_defect_comp
  defect_add := @ok_defect_add

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof
