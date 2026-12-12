module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.StateLaws

/-!
# Joint layout for calibration

Slotwise body and echo in the D arena.
For Cauchy steps the external labels are stationary, so mode-free
monodromy at block `i` is always of the form `jointAt`. While only one
block varies we can work in its field *inside* the joint system, via
`window`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArithmeticLayout
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Equiv Arena

variable {ι : Type} {Tag : ι → Type} {X Y C : Type}
  [∀ i, AddCommGroup (Tag i)] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C]
  (e : ArithmeticLayout Tag X Y C) [DecidableEq ι]

def jointAt (i : ι) : Perm (Tag i) →* Perm (X × Y) where
  toFun p := (e.permAt i p).prodCongr (.refl Y)
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl

lemma jointAt_add {i : ι} {p : Perm (Tag i)}
    (h : ∀ a b, p (a+b) = p a + p b)
    (x y : X × Y) :
    e.jointAt i p (x+y) = e.jointAt i p x + e.jointAt i p y := by
  refine Prod.ext (e.perm_add _ ?_ (by intros; rfl) _ _) rfl
  intro j
  by_cases hj : j = i
  · subst j
    simpa using h
  · simp [hj]

variable [Digit] [Finite ι] {A : Arena}

/-- The state in joint layout. -/
def band (x m : ∀ i, A (Tag i)) (c : A C) : A (X × Y) :=
  e.body x c ⊠ e.echo m

def window (x m : ∀ i, A (Tag i)) (c : A C) (i : ι) (a : A (Tag i)) :=
  e.band (Function.update x i a) m c

variable (x m : ∀ i, A (Tag i)) (c : A C) (i : ι)

lemma window_base :
    e.window x m c i (x i) = e.band x m c := by
  simp [window]

lemma isometry_window : Isometry (e.window x m c i) :=
  (isometry_pack_right _).comp (e.slot x c i).1

lemma wMap_window : WMap (e.window x m c i) :=
  (wMap_a_side _).comp (e.slot x c i).2

lemma window_place (p : Perm (Tag i)) (a : A (Tag i)) :
    run (e.jointAt i p) (e.window x m c i a) =
      e.window x m c i (run p a) := by
  unfold window band
  change run (GateSystem.par (R := Type) (e.permAt i p) (idG : Y ⇝ Y)) _ = _
  rw [run_par, run_id, run_permAt_body, Function.update_self, Function.update_idem]

lemma window_dist_shear (hot : Bool) (f : Tag i → Tag i) (a : A (Tag i)) :
    dist (run (e.shearAt hot i f) (e.window x m c i a)) (e.window x m c i a) =
      dist (run (duet hot f) (a ⊠ m i)) (a ⊠ m i) := by
  rw [window, band, dist_shearAt, Function.update_self]

variable [Facts] {l u : ℝ} {x m c}

omit [DecidableEq ι] in
lemma caps_band (h : l ≤ u) (hx : ∀ i, Caps l u (x i))
    (hm : ∀ i, Caps l u (m i)) (hc : Caps l u c) :
    Caps l u (e.band x m c) :=
  (e.caps_body hx hc).pack (e.caps_echo h hm)

lemma caps_window (h : l ≤ u) (hx : ∀ i, Caps l u (x i))
    (hm : ∀ i, Caps l u (m i)) (hc : Caps l u c)
    {a : A (Tag i)} (ha : Caps l u a) :
    Caps l u (e.window x m c i a) := by
  refine e.caps_band h (fun j => ?_) hm hc
  by_cases hj : j = i
  · subst j
    rw [Function.update_self]
    exact ha
  · rw [Function.update_of_ne hj]
    exact hx _

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArithmeticLayout
