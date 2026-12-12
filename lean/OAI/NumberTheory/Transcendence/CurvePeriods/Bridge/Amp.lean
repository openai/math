module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.MaskCost
public import OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Moment
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Amplification deck

Amplify fault suppression at high (paper 6 §i17). We use many
tracks (through-wires), but we share the same head (payload and
buffer) for all of them. A summand of the bridge protocol has one
active track; its exchange uses *only* the head and this track, besides
the clocks. Its postprocessing can use all the tracks.

Here we work without the clocks.

* Moment code on all tracks at once.
* Operators on the deck = head × all tracks.
* Given a faulty swap matrix and a desired deck operator, express
  this operator, up to a remainder of high order in the faults, by a
  sum, over active tracks, of
  (swap) × (postprocessing) × (faulty swap).
  If the desired operator acts by specified moves on the tracks,
  the postprocessing obeys those moves on the **position** for the
  active track (so here it is the payload that moves).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

open Pace Seed Moment
open scoped Matrix Matrix.Norms.Operator Kronecker

/-! ## The through-wires -/

def spare (L : ℕ) : ℕ := (2 ^ (L ^ 2)) ^ 30

def copies (L : ℕ) : ℕ := spare L + 1

abbrev Rep (L : ℕ) := Fin (copies L)

variable {L : ℕ}

namespace Tiles
variable (t : Tiles)

abbrev Tracks (L : ℕ) := Rep L → t.Track
abbrev Origins (L : ℕ) := Rep L → t.D × t.Start

abbrev wire (L : ℕ) := Fintype.card (t.Origins L)
abbrev Code (L : ℕ) := Fin (t.wire L)
abbrev Rest (L : ℕ) := Fin (spare L) → t.Track
abbrev Deck (p : Pace L) := t.Head p × t.Tracks L

abbrev bundle (p : Pace L) [NeZero (M p)] : Bundle where
  A := t.Head p
  W := t.Code L

def Ride (u : t.Start → t.P) (x' x : t.Pos) : Prop :=
  ∃ a d, x = (t.start a, d) ∧ x' = (u a, d)

def Scored (u : t.Start → t.P) : Prop :=
  ∃ c : ℂ, ∀ a, t.score (u a) = t.score (t.start a) + c

theorem scored_start : t.Scored t.start :=
  ⟨0, by simp⟩

def dest (u : t.Start → t.P) (x : t.Origins L) : t.Tracks L :=
  fun j ↦ ((x j).1, u (x j).2)

def motion (L : ℕ) (u : t.Start → t.P) : Matrix (t.Tracks L) (t.Tracks L) ℂ :=
  send ℂ (t.dest u) * read ℂ (t.dest t.start)

theorem route_motion (u : t.Start → t.P) (j : Rep L) :
    Routed (fun v' v ↦ t.Ride u (v' j).swap (v j).swap) (t.motion L u) := by
  intro v' v h
  rw [motion, Matrix.mul_apply] at h
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [send_apply, read_apply] at hx
  split_ifs at hx <;> simp at hx
  subst v' v
  exact ⟨(x j).2, (x j).1, rfl, rfl⟩

section
variable {t} {u : t.Start → t.P}

theorem Scored.injective (h : t.Scored u) : Function.Injective u := by
  obtain ⟨c, hc⟩ := h
  exact fun a b hab ↦ t.inj
    (add_right_cancel ((hc a).symm.trans ((congrArg _ hab).trans (hc b))))

theorem Scored.dest (h : t.Scored u) : Function.Injective (t.dest (L := L) u) := by
  intro x y hxy
  funext j
  have h1 := congrArg Prod.fst (congrFun hxy j)
  have h2 := congrArg Prod.snd (congrFun hxy j)
  exact Prod.ext h1 (h.injective h2)

theorem Scored.norm_motion (h : t.Scored u) : ‖t.motion L u‖ ≤ 1 :=
  (Matrix.linfty_opNorm_mul ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_send ℂ h.dest)).trans (norm_read ..))

end

private theorem project_inj {S V : Type} [Finite S] [AddCommGroup V] [Module ℂ V]
    {v : S → V} (hv : Function.Injective v) :
    ∃ f : Module.Dual ℂ V, Function.Injective (f ∘ v) := by
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ)
    (fun x : {x : S × S // x.1 ≠ x.2} ↦ v x.val.1 - v x.val.2)
    (fun x ↦ sub_ne_zero.mpr (hv.ne x.property))
  refine ⟨f, fun a b hab ↦ by_contra fun h ↦ hf ⟨(a,b), h⟩ ?_⟩
  rw [map_sub]
  exact sub_eq_zero.mpr hab

/-- Combining track scores, including the inert coarse labels in the score. -/
structure Score (L : ℕ) where
  value : t.Tracks L → ℂ
  inj : Function.Injective (value ∘ t.dest t.start)
  ride {u} : t.Scored u → ∃ c : ℂ, ∀ x, value (t.dest u x) = value (t.dest t.start x) + c

instance score_nonempty (L : ℕ) : Nonempty (t.Score L) := by
  let θ : t.D ↪ ℂ :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding ℂ))
  let v (w : t.Tracks L) (j : Rep L) := (θ (w j).1, t.score (w j).2)
  have hv : Function.Injective (v ∘ t.dest t.start) := by
    intro x y h
    funext j
    have h1 := congrArg Prod.fst (congrFun h j)
    have h2 := congrArg Prod.snd (congrFun h j)
    exact Prod.ext (θ.injective h1) (t.inj h2)
  obtain ⟨f, hf⟩ := project_inj hv
  refine ⟨f ∘ v, hf, ?_⟩
  rintro u ⟨c, hc⟩
  refine ⟨f (fun _ ↦ (0, c)), fun x ↦ ?_⟩
  rw [Function.comp_apply, Function.comp_apply, ← map_add]
  exact congrArg f (funext fun j ↦ Prod.ext (add_zero _).symm (hc (x j).2))

def meter (L : ℕ) : t.Score L := Classical.ofNonempty

def sendCode (L : ℕ) (ξ : ℂ) : Matrix (t.Tracks L) (t.Code L) ℂ :=
  deploy _ (t.dest t.start) (t.meter L).value ξ

def readCode (L : ℕ) (ξ : ℂ) : Matrix (t.Code L) (t.Tracks L) ℂ :=
  decoder _ (t.meter L).value ξ

theorem code_light (L : ℕ) :
    ∀ᶠ p in fast L, ∀ ξ : ℂ, ‖ξ‖ = 1 →
      ‖t.sendCode L ξ‖ ≤ Real.exp p.light ∧ ‖t.readCode L ξ‖ ≤ Real.exp p.light := by
  refine Filter.Eventually.mp (Filter.Eventually.and (Sublight.const _).bound_one
    (Sublight.const _).bound_one) (Filter.Eventually.of_forall fun p h ξ hξ ↦
      ⟨(norm_deploy _ t.scored_start.dest _ hξ).trans h.1, (norm_decoder _ _ hξ).trans h.2⟩)

def stepCode (L : ℕ) (u : t.Start → t.P) : ℂ :=
  let x : t.Origins L := Classical.ofNonempty
  (t.meter L).value (t.dest u x) - (t.meter L).value (t.dest t.start x)

theorem Scored.code {t : Tiles} {u : t.Start → t.P} (h : t.Scored u) (L : ℕ)
    {ξ : ℂ} (hξ : ξ ≠ 0) :
    t.readCode L ξ * t.motion L u * t.sendCode L ξ =
      (translateMat _ _ (ξ * t.stepCode L u))ᵀ := by
  classical
  apply via_move le_rfl (t.meter L).inj (dest := t.dest u) _ _ hξ
  · rw [motion, Matrix.mul_assoc, read_send t.scored_start.dest, Matrix.mul_one]
  · obtain ⟨c, hc⟩ := (t.meter L).ride h
    have : t.stepCode L u = c := sub_eq_iff_eq_add'.mpr (hc _)
    rw [this]; exact hc

/-! ## The active track -/

def expose (j : Rep L) : t.Tracks L ≃ t.Track × t.Rest L :=
  (Fin.insertNthEquiv (n := spare L) (fun _ ↦ t.Track) j).symm

theorem active (j : Rep L) (v : t.Tracks L) : (t.expose j v).1 = v j := rfl

variable (p : Pace L) (j : Rep L)

def layer : t.Deck p ≃ t.Slot p × t.Rest L :=
  ((Equiv.refl _).prodCongr (t.expose j)).trans (Equiv.prodAssoc ..).symm

variable {p}

def whereAt (x : t.Deck p) : t.Pos :=
  (x.1.1, (x.2 j).1)

def cargo (x : t.Deck p) : t.Pos :=
  (x.2 j).swap

/-- Operate on the head and active track; tensor identity on resting
tracks. -/
def put {R : Type} [Semiring R] (X : Matrix (t.Slot p) (t.Slot p) R) :
    Matrix (t.Deck p) (t.Deck p) R :=
  (X ⊗ₖ (1 : Matrix (t.Rest L) (t.Rest L) R)).submatrix (t.layer p j) (t.layer p j)

def spin (t : Tiles) (p : Pace L) (j : Rep L) (R : Type) [Semiring R] :
    Matrix (t.Deck p) (t.Deck p) R :=
  t.put j (t.swapMat p R)

section
variable {R S : Type} [CommSemiring R]

theorem put_apply (X : Matrix (t.Slot p) (t.Slot p) R) (x y) :
    t.put j X x y =
      if (t.layer p j x).2 = (t.layer p j y).2 then X (t.layer p j x).1 (t.layer p j y).1 else 0 := by
  simp [put, Matrix.one_apply]

theorem put_map [CommSemiring S] (X : Matrix (t.Slot p) (t.Slot p) R) (f : R →+* S) :
    (t.put j X).map f = t.put j (X.map f) :=
  Matrix.ext fun x y ↦ by simp [put_apply, apply_ite f]

theorem spin_map [CommSemiring S] (f : R →+* S) :
    (t.spin p j R).map f = t.spin p j S := by
  have h : (t.swapMat p R).map f = t.swapMat p S :=
    Matrix.ext fun x y ↦ by simp [swapMat_apply, apply_ite f]
  rw [spin, put_map, h, spin]

theorem spin_spin : t.spin p j R * t.spin p j R = 1 := by
  have h : t.swapMat p R * t.swapMat p R = 1 := by
    refine Matrix.ext fun x y ↦ ?_
    have he : t.swap p (t.swap p y) = y := rfl
    simp [Matrix.mul_apply, swapMat_apply, Matrix.one_apply, he]
  rw [spin, put, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, h, Matrix.one_mul,
      Matrix.one_kronecker_one]
  exact Matrix.submatrix_one _ (t.layer p j).injective

theorem still (X : Matrix (t.Slot p) (t.Slot p) R) {i : Rep L} (h : i ≠ j) :
    Routed (fun x y ↦ t.cargo i x = t.cargo i y) (t.put j X) := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (n := spare L) h
  intro x y hxy
  rw [put_apply] at hxy
  split at hxy
  · rename_i he
    exact congrArg Prod.swap (congrFun he k)
  contradiction

theorem turns :
    Routed (fun x y ↦ t.whereAt j x = t.cargo j y ∧ t.cargo j x = t.whereAt j y)
      (t.spin p j R) := by
  intro x y hxy
  rw [spin, put_apply, swapMat_apply] at hxy
  split_ifs at hxy <;> try contradiction
  rename_i he
  exact ⟨congrArg t.pos he, congrArg (fun z ↦ z.2.swap) he⟩

end

section
variable {R : Type} [SeminormedCommRing R] [NormOneClass R]

theorem norm_put (X : Matrix (t.Slot p) (t.Slot p) R) :
    ‖t.put j X‖ ≤ ‖X‖ := by
  rw [put, Matrix.opNorm_submatrix_equiv]
  exact (Matrix.opNorm_kronecker_le ..).trans
    (mul_le_of_le_one_right (norm_nonneg _) Matrix.opNorm_one_le)

theorem norm_spin : ‖t.spin p j R‖ ≤ 1 :=
  (t.norm_put ..).trans
    ((Matrix.opNorm_submatrix_le _ _ (t.swap p).injective).trans Matrix.opNorm_one_le)

end

/-! ## Telescope -/

variable (X : Matrix (t.Slot p) (t.Slot p) ℂ)

def loss : Matrix (t.Deck p) (t.Deck p) ℂ :=
  1 - t.spin p j ℂ * t.put j X

theorem loss_still {i : Rep L} (h : i ≠ j) :
    Routed (fun x y ↦ t.cargo i x = t.cargo i y) (t.loss j X) := by
  rw [loss, sub_eq_add_neg, ← neg_one_smul ℂ]
  exact Routed.add (Routed.one fun _ ↦ rfl)
    (((t.still j _ h).mul (t.still j _ h) (fun _ _ _ ↦ Eq.trans)).smul _)

theorem norm_loss :
    ‖t.loss j X‖ ≤ ‖X - t.swapMat p ℂ‖ := by
  have h : t.spin p j ℂ - t.put j X = t.put j (t.swapMat p ℂ - X) := by
    refine Matrix.ext fun x y ↦ ?_
    rw [Matrix.sub_apply, spin, put_apply, put_apply, put_apply]
    split <;> simp
  rw [loss, ← t.spin_spin (p := p) j, ← Matrix.mul_sub, h]
  exact (Matrix.linfty_opNorm_mul ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (t.norm_spin j)).trans
      ((t.norm_put ..).trans_eq (norm_sub_rev ..)))

variable (Q : Matrix (t.Deck p) (t.Deck p) ℂ)

/-- Remainder after paying for all active tracks below the index. -/
def remnant : Fin (copies L + 1) → Matrix (t.Deck p) (t.Deck p) ℂ :=
  Fin.induction Q (fun i F ↦ F * t.loss i X)

def post : Matrix (t.Deck p) (t.Deck p) ℂ :=
  t.spin p j ℂ * t.remnant X Q j.castSucc * t.spin p j ℂ

def earned : Matrix (t.Deck p) (t.Deck p) ℂ :=
  t.spin p j ℂ * (t.post j X Q * t.put j X)

theorem remnant_zero : t.remnant X Q 0 = Q := Fin.induction_zero ..

theorem remnant_succ :
    t.remnant X Q j.succ = t.remnant X Q j.castSucc * t.loss j X :=
  Fin.induction_succ ..

theorem earned_eq :
    t.earned j X Q = t.remnant X Q j.castSucc - t.remnant X Q j.succ := by
  rw [remnant_succ, loss, Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel,
    earned, post]
  simp only [← Matrix.mul_assoc, spin_spin, Matrix.one_mul]

theorem telescope :
    ∑ j, t.earned j X Q = Q - t.remnant X Q (Fin.last _) := by
  have e := (Fin.sum_univ_castSucc (t.remnant X Q)).symm.trans (Fin.sum_univ_succ _)
  rw [remnant_zero] at e
  simp only [earned_eq, Finset.sum_sub_distrib]
  rw [sub_eq_sub_iff_add_eq_add]
  exact e

/-- Routed postprocessing. -/
theorem post_route (r : t.Pos → t.Pos → Prop)
    (h : Routed (fun x y ↦ r (t.cargo j x) (t.cargo j y)) Q) :
    Routed (fun x y ↦ r (t.whereAt j x) (t.whereAt j y)) (t.post j X Q) := by
  have hr (k) (hk : k ≤ j.castSucc) :
      Routed (fun x y ↦ r (t.cargo j x) (t.cargo j y)) (t.remnant X Q k) := by
    induction k using Fin.induction with
    | zero => rw [remnant_zero]; exact h
    | succ i ih =>
      have hij : i < j := hk
      rw [remnant_succ]
      exact (ih hij.le).mul (t.loss_still _ X hij.ne') (fun _ _ _ h₁ h₂ ↦ h₂ ▸ h₁)
  have hl : Routed (fun x y ↦ r (t.whereAt j x) (t.cargo j y))
      (t.spin p j ℂ * t.remnant X Q j.castSucc) :=
    (t.turns j).mul (hr _ le_rfl) (fun _ _ _ h₁ h₂ ↦ h₁.1 ▸ h₂)
  exact hl.mul (t.turns j) (fun _ _ _ h₁ h₂ ↦ h₂.2 ▸ h₁)

section
variable {X Q}

theorem norm_remnant {ε : ℝ} (hX : ‖X - t.swapMat p ℂ‖ ≤ ε) (hQ : ‖Q‖ ≤ 1)
    (k : Fin (copies L + 1)) :
    ‖t.remnant X Q k‖ ≤ ε ^ k.val := by
  induction k using Fin.induction with
  | zero => rw [remnant_zero, Fin.val_zero, pow_zero]; exact hQ
  | succ i ih =>
    rw [remnant_succ, Fin.val_succ, pow_succ]
    exact (Matrix.linfty_opNorm_mul ..).trans
      (mul_le_mul ih ((t.norm_loss ..).trans hX) (norm_nonneg _) ((norm_nonneg _).trans ih))

theorem norm_post (hX : ‖X - t.swapMat p ℂ‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) :
    ‖t.post j X Q‖ ≤ 1 :=
  (Matrix.linfty_opNorm_mul ..).trans ((mul_le_of_le_one_left (norm_nonneg _) ((Matrix.linfty_opNorm_mul ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (t.norm_spin j)).trans ((t.norm_remnant hX hQ _).trans_eq (one_pow _))))).trans (t.norm_spin j))

end

/-! ## Targeting a matrix unit while moving all tracks -/

variable (u : t.Start → t.P) (f : t.Head p × t.Head p)

def unitMat : Matrix (t.Head p) (t.Head p) ℂ := Matrix.single f.2 f.1 1

def order : Matrix (t.Deck p) (t.Deck p) ℂ := t.unitMat f ⊗ₖ t.motion L u

theorem norm_unitMat : ‖t.unitMat f‖ ≤ 1 := by
  rw [Matrix.opNorm_le_iff zero_le_one]
  intro i
  by_cases h : f.2 = i
  · simp [unitMat, Matrix.single, h, apply_ite (‖·‖)]
  · simp [unitMat, Matrix.single, h]

variable {u} in
theorem norm_order (h : t.Scored u) : ‖t.order u f‖ ≤ 1 :=
  (Matrix.opNorm_kronecker_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (t.norm_unitMat _)).trans h.norm_motion)

theorem post_ride :
    Routed (fun x y ↦ t.Ride u (t.whereAt j x) (t.whereAt j y))
      (t.post j X (t.order u f)) := by
  apply post_route
  intro x y h
  exact t.route_motion u j (right_ne_zero_of_mul h)

end Tiles
end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
