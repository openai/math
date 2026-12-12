module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Interpolation

/-!
# Disk rotations

A rotation on each boundary arc is interpolated along geodesics with the
identity using a continuous cutoff. The center of the resulting disk
defines an operation on the space. Composition and pointwise chords
generate trees of such operations. We give criteria for the operations
to preserve relations.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open CAT Filter
open scoped unitInterval Topology

/-- W-disk operation data with finite-valued rotations, continuously cut off. -/
structure BoundaryRotation (Γ : Type*) where
  a : C(Circle, I)
  g : Circle → Γ
  finite : (Set.range g).Finite
  locally : ∀ z, a z ≠ 0 → ∀ᶠ w in 𝓝 z, g w = g z

variable {Γ : Type*} {X : Type*} [MetricSpace X] [Space X]
variable {Y : Type*} [MetricSpace Y] [Space Y]

namespace BoundaryRotation

def const (γ : Γ) : BoundaryRotation Γ where
  a := ContinuousMap.const _ 1
  g _ := γ
  finite := (Set.finite_singleton γ).subset (by rintro _ ⟨_, rfl⟩; rfl)
  locally _ _ := Eventually.of_forall fun _ => rfl

/-- Continuous boundary values on which the brush takes W center. -/
def boundary (b : BoundaryRotation Γ) (act : Γ → X → X) (x : X) : C(Circle, X) where
  toFun z := chord x (act (b.g z) x) (b.a z)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : b.a z = 0
    · rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
      simp only [hz, chord_zero, dist_chord_left]
      obtain ⟨C, hC⟩ := (b.finite.image fun g => dist x (act g x)).bddAbove
      have h := ((continuous_subtype_val.comp b.a.continuous).mul_const C).tendsto z
      simp only [Function.comp_apply, hz, show (↑(0:I) : ℝ) = 0 from rfl, zero_mul] at h
      exact squeeze_zero
        (fun w => mul_nonneg (b.a w).2.1 dist_nonneg)
        (fun w => mul_le_mul_of_nonneg_left
          (hC ⟨b.g w, ⟨w, rfl⟩, rfl⟩) (b.a w).2.1) h
    · have h : Continuous fun w => chord x (act (b.g z) x) (b.a w) :=
        continuous_chord continuous_const continuous_const b.a.continuous
      refine h.continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [b.locally z hz] with w hw
      simp only [hw]

@[simp]
lemma boundary_apply (b : BoundaryRotation Γ) (act : Γ → X → X) (x : X) (z : Circle) :
    boundary b act x z = chord x (act (b.g z) x) (b.a z) := rfl

variable [WSpace X]

def run (b : BoundaryRotation Γ) (act : Γ → X → X) (x : X) : X :=
  wCenter (boundary b act x)

@[simp] lemma const_run (γ : Γ) (act : Γ → X → X) (x : X) :
    (const γ).run act x = act γ x := by
  rw [run, show (const γ).boundary act x = ContinuousMap.const _ (act γ x) from ?_, wCenter_const]
  exact ContinuousMap.ext fun _ => chord_one x _

end BoundaryRotation

/-- A script of brush operations indexed by `ι`, of uniform finite
shape. Chords may be taken at varying times. -/
inductive RotationTree (ι Γ : Type*)
| brush (b : ι → BoundaryRotation Γ)
| comp (p q : RotationTree ι Γ)
| mix (p q : RotationTree ι Γ) (t : ι → I)

variable {ι : Type*}
variable [WSpace X] [WSpace Y]

namespace RotationTree

/-- Perform the script at a given index. -/
def run : RotationTree ι Γ → ι → (Γ → X → X) → X → X
  | .brush b, i, act, x => (b i).run act x
  | .comp p q, i, act, x => p.run i act (q.run i act x)
  | .mix p q t, i, act, x => chord (p.run i act x) (q.run i act x) (t i)

@[simp] lemma brush_run (b : ι → BoundaryRotation Γ) (i : ι) (act : Γ → X → X) (x : X) :
    (brush b).run i act x = (b i).run act x := by rw [run]

@[simp] lemma comp_run (p q : RotationTree ι Γ) (i : ι) (act : Γ → X → X) (x : X) :
    (p.comp q).run i act x = p.run i act (q.run i act x) := by rw [run]

@[simp] lemma mix_run (p q : RotationTree ι Γ) (t : ι → I) (i : ι) (act : Γ → X → X) (x : X) :
    (p.mix q t).run i act x = chord (p.run i act x) (q.run i act x) (t i) := by rw [run]

/-- A relation across two W-spaces, if compatible with the operations,
is preserved under a joint run. -/
lemma run_rel {actX : Γ → X → X} {actY : Γ → Y → Y} {R : X → Y → Prop}
    (hr : ∀ γ {x y}, R x y → R (actX γ x) (actY γ y))
    (hc : ∀ t {x y x' y'}, R x y → R x' y' → R (chord x x' t) (chord y y' t))
    (hw : ∀ {u v}, (∀ z, R (u z) (v z)) → R (wCenter u) (wCenter v))
    (p : RotationTree ι Γ) (i : ι) {x y} (h : R x y) :
    R (p.run i actX x) (p.run i actY y) := by
  induction p generalizing x y with
  | brush b =>
    rw [brush_run, brush_run, BoundaryRotation.run, BoundaryRotation.run]
    refine hw fun z => ?_
    rw [BoundaryRotation.boundary_apply, BoundaryRotation.boundary_apply]
    exact hc _ h (hr _ h)
  | comp p q hp hq =>
    rw [comp_run, comp_run]
    exact hp (hq h)
  | mix p q t hp hq =>
    rw [mix_run, mix_run]
    exact hc _ (hp h) (hq h)

lemma run_prop {actX : Γ → X → X} {P : X → Prop}
    (hr : ∀ γ {x}, P x → P (actX γ x))
    (hc : ∀ t {x x'}, P x → P x' → P (chord x x' t))
    (hw : ∀ {u}, (∀ z, P (u z)) → P (wCenter u))
    (p : RotationTree ι Γ) (i : ι) {x} (h : P x) :
    P (p.run i actX x) := by
  exact run_rel (actX := actX) (actY := actX) (R := fun x _ => P x)
    (fun γ => hr γ) (fun t => hc t) (fun h => hw h) p i (x := x) (y := x) h

variable {Z : Type*} [MetricSpace Z] [Space Z] [WSpace Z]

lemma run_rel₃ {actX : Γ → X → X} {actY : Γ → Y → Y} {actZ : Γ → Z → Z}
    {R : X → Y → Z → Prop}
    (hr : ∀ γ {x y z}, R x y z → R (actX γ x) (actY γ y) (actZ γ z))
    (hc : ∀ t {x y z x' y' z'}, R x y z → R x' y' z' →
      R (chord x x' t) (chord y y' t) (chord z z' t))
    (hw : ∀ {u v w}, (∀ z, R (u z) (v z) (w z)) → R (wCenter u) (wCenter v) (wCenter w))
    (p : RotationTree ι Γ) (i : ι) {x y z} (h : R x y z) :
    R (p.run i actX x) (p.run i actY y) (p.run i actZ z) := by
  induction p generalizing x y z with
  | brush b =>
    rw [brush_run, brush_run, brush_run, BoundaryRotation.run, BoundaryRotation.run, BoundaryRotation.run]
    refine hw fun w => ?_
    rw [BoundaryRotation.boundary_apply, BoundaryRotation.boundary_apply, BoundaryRotation.boundary_apply]
    exact hc _ h (hr _ h)
  | comp p q hp hq =>
    rw [comp_run, comp_run, comp_run]
    exact hp (hq h)
  | mix p q t hp hq =>
    rw [mix_run, mix_run, mix_run]
    exact hc _ (hp h) (hq h)

lemma dist_run_le (p : RotationTree ι Γ) (i : ι) {act : Γ → X → X}
    (h : ∀ γ, Isometry (act γ)) (x y : X) :
    dist (p.run i act x) (p.run i act y) ≤ dist x y := by
  refine run_rel (R := fun a b => dist a b ≤ dist x y) ?_ ?_ ?_ p i le_rfl
  · intro γ a b hab
    exact ((h γ).dist_eq a b).le.trans hab
  · intro t a b c d hab hcd
    refine (dist_chord_le _ _ _ _ _).trans ?_
    refine (add_le_add
      (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr t.2.2))
      (mul_le_mul_of_nonneg_left hcd t.2.1)).trans ?_
    rw [← add_mul, sub_add_cancel, one_mul]
  · intro u v huv
    have hh := lipschitz_wCenter.dist_le_mul u v
    simp only [NNReal.coe_one, one_mul] at hh
    exact hh.trans ((ContinuousMap.dist_le dist_nonneg).mpr huv)

/-- Every simultaneous choice of rotations occurring at a brush leaf
lies in the admissible growth class `ok`. -/
def Limited (ok : (ι → Γ) → Prop) : RotationTree ι Γ → Prop
  | .brush b => ∀ z : ι → Circle, ok (fun i => (b i).g (z i))
  | .comp p q => Limited ok p ∧ Limited ok q
  | .mix p q _ => Limited ok p ∧ Limited ok q

variable {ok : (ι → Γ) → Prop}

@[simp] lemma limited_brush {b} :
    Limited ok (brush b) ↔ ∀ z : ι → Circle, ok (fun i => (b i).g (z i)) := by
  rw [Limited]

@[simp] lemma limited_comp {p q} :
    Limited ok (comp p q) ↔ Limited ok p ∧ Limited ok q := by rw [Limited]

@[simp] lemma limited_mix {p q t} :
    Limited ok (mix p q t) ↔ Limited ok p ∧ Limited ok q := by rw [Limited]

variable {F G : ι → Type*}
  [∀ i, MetricSpace (F i)] [∀ i, Space (F i)] [∀ i, WSpace (F i)]
  [∀ i, MetricSpace (G i)] [∀ i, Space (G i)] [∀ i, WSpace (G i)]

def runs (p : RotationTree ι Γ) (act : ∀ i, Γ → F i → F i)
    (x : ∀ i, F i) (i : ι) : F i :=
  p.run i (act i) (x i)

lemma runs_rel {act : ∀ i, Γ → F i → F i} {act' : ∀ i, Γ → G i → G i}
    {R : (∀ i, F i) → (∀ i, G i) → Prop}
    (hr : ∀ γ, ok γ → ∀ {x y}, R x y →
      R (fun i => act i (γ i) (x i)) (fun i => act' i (γ i) (y i)))
    (hc : ∀ (t : ι → I) {x y x' y'}, R x y → R x' y' →
      R (fun i => chord (x i) (x' i) (t i)) (fun i => chord (y i) (y' i) (t i)))
    (hw : ∀ {u : ∀ i, C(Circle, F i)} {v : ∀ i, C(Circle, G i)},
      (∀ z : ι → Circle, R (fun i => u i (z i)) (fun i => v i (z i))) →
      R (fun i => wCenter (u i)) (fun i => wCenter (v i)))
    {p : RotationTree ι Γ} (hp : Limited ok p) {x y} (h : R x y) :
    R (p.runs act x) (p.runs act' y) := by
  induction p generalizing x y with
  | brush b =>
    rw [limited_brush] at hp
    unfold runs
    simp only [brush_run, BoundaryRotation.run]
    refine hw fun z => ?_
    simp only [BoundaryRotation.boundary_apply]
    exact hc _ h (hr _ (hp z) h)
  | comp p q ihp ihq =>
    rw [limited_comp] at hp
    unfold runs
    simp only [comp_run]
    exact ihp hp.1 (ihq hp.2 h)
  | mix p q t ihp ihq =>
    rw [limited_mix] at hp
    unfold runs
    simp only [mix_run]
    exact hc t (ihp hp.1 h) (ihq hp.2 h)

lemma runs_prop {act : ∀ i, Γ → F i → F i}
    {P : (∀ i, F i) → Prop}
    (hr : ∀ γ, ok γ → ∀ {x}, P x → P (fun i => act i (γ i) (x i)))
    (hc : ∀ (t : ι → I) {x x'}, P x → P x' → P (fun i => chord (x i) (x' i) (t i)))
    (hw : ∀ {u : ∀ i, C(Circle, F i)},
      (∀ z : ι → Circle, P (fun i => u i (z i))) →
      P (fun i => wCenter (u i)))
    {p : RotationTree ι Γ} (hp : Limited ok p) {x} (h : P x) :
    P (p.runs act x) := by
  exact runs_rel (act := act) (act' := act) (R := fun x _ => P x)
    (fun γ h _ _ => hr γ h)
    (fun t _ _ _ _ => hc t)
    (fun h => hw h)
    hp (x := x) (y := x) h

end RotationTree

end OAI.NumberTheory.Transcendence.Schanuel.Return
