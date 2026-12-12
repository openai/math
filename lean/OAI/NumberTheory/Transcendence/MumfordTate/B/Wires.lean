module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.Transfer

import OAI.NumberTheory.Transcendence.MumfordTate.B.Epsilon
import OAI.NumberTheory.Transcendence.MumfordTate.L.TapeMore

/-!
# Wires: reconciling two interpolation widths

Pure linear algebra for packet interpolation. At either of the two
grids, a middle packet projects (or injects) both to the grid gate and
to the fixed packet. Extraction splits one leg on the input and the
other on the output.

All comparison matrices here act trivially on sheets and on jets,
so cost no extra on passage to physical coordinates, however poorly
conditioned the raw frame is.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open Compiler MatrixApprox
open scoped Kronecker

abbrev Wire (m : ℕ) (Sh P : Type) := Fin m × Sh × P

variable {m : ℕ} {Sh P Q P' Q' X B W : Type}

variable (m Sh) in
/-- Extension along sheeted jets. -/
def wire [DecidableEq Sh] (M : Matrix P Q ℂ) :
    Matrix (Wire m Sh P) (Wire m Sh Q) ℂ :=
  1 ⊗ₖ (1 ⊗ₖ M)

/-- Gauge on sheeted jets, extended trivially. -/
def jacket (G : Matrix (Fin m × Sh) (Fin m × Sh) ℂ)
    (P : Type) [DecidableEq P] : Matrix (Wire m Sh P) (Wire m Sh P) ℂ :=
  (G ⊗ₖ (1 : Matrix P P ℂ)).submatrix (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm

section

variable [DecidableEq Sh]

lemma wire_eq (M : Matrix P Q ℂ) :
    wire m Sh M = ((1 : Matrix (Fin m × Sh) _ ℂ) ⊗ₖ M).submatrix
      (Equiv.prodAssoc ..).symm (Equiv.prodAssoc ..).symm := by
  rw [wire, ← Matrix.kronecker_assoc, Matrix.one_kronecker_one]
  rfl

lemma wire_small {M : Matrix P Q ℂ} {H : ℝ} (h : MatSmall H M) :
    MatSmall H (wire m Sh M) := by
  intro i j
  rw [wire_eq, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split
  · rw [one_mul]; exact h _ _
  · rw [zero_mul, norm_zero]; exact (Real.exp_pos _).le

lemma wire_one [DecidableEq P] : wire m Sh (1 : Matrix P P ℂ) = 1 := by
  simp only [wire, Matrix.one_kronecker_one]

variable [Fintype Sh]

lemma wire_mul [Fintype Q] (M : Matrix P Q ℂ) (N : Matrix Q X ℂ) :
    wire m Sh (M * N) = wire m Sh M * wire m Sh N := by
  simp only [wire, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

lemma jacket_wire [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (G : Matrix (Fin m × Sh) (Fin m × Sh) ℂ) (M : Matrix P Q ℂ) :
    jacket G P * wire m Sh M = wire m Sh M * jacket G Q := by
  simp only [jacket, wire_eq, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

end

abbrev Cable (m : ℕ) (Sh Pout B Pin W : Type) :=
  Matrix (Wire m Sh Pout × B) (Wire m Sh Pin × W) ℂ

section

variable [DecidableEq Sh] [Fintype Sh]

/-- Rectangular wires intertwine two gates. -/
def Flow [Fintype P'] [Fintype Q]
    (out : Matrix Q' P' ℂ) (inp : Matrix Q P ℂ)
    (t : Cable m Sh P' B P W) (u : Cable m Sh Q' B Q W) : Prop :=
  ∀ b w, wire m Sh out * cut b w t = cut b w u * wire m Sh inp

variable {Z Z' : Type}
  [Fintype Z] [Fintype Z'] [Fintype Q] [Fintype P] [Fintype P']

/-- Two maps from a common source, with the left leg split
injective at output, the right split surjective at input.
The left target gate thus yields the right one. -/
lemma Flow.extract [DecidableEq Z'] [DecidableEq Q]
    {s : Cable m Sh Z' B Z W} {t : Cable m Sh P' B P W} {u : Cable m Sh Q' B Q W}
    {L₁ : Matrix P' Z' ℂ} {L₀ : Matrix P Z ℂ} {R₁ : Matrix Q' Z' ℂ} {R₀ : Matrix Q Z ℂ}
    {A : Matrix Z' P' ℂ} {E : Matrix Z Q ℂ}
    (left : Flow L₁ L₀ s t) (right : Flow R₁ R₀ s u)
    (ha : A * L₁ = 1) (he : R₀ * E = 1) :
    u = warp (wire m Sh (R₁ * A)) (wire m Sh (L₀ * E)) t := by
  refine eq_of_cut_eq fun b w => ?_
  rw [cut_warp, wire_mul, wire_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (cut b w t), ← left, Matrix.mul_assoc (wire m Sh L₁),
    ← Matrix.mul_assoc (wire m Sh A), ← wire_mul, ha, wire_one, Matrix.one_mul,
    ← Matrix.mul_assoc, right, Matrix.mul_assoc, ← wire_mul, he, wire_one, Matrix.mul_one]

end

/-! ## Flow through the tape -/

section

open L

variable [DecidableEq Sh] [Fintype Sh] {I J M : ℕ → Type}
    [∀ i, Fintype (I i)] [∀ i, Fintype (J i)] [∀ i, Fintype (M i)]
    [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)] [∀ i, DecidableEq (M i)]

theorem Flow.gate (t : Tape ℂ) (n : ℕ)
    (U : ∀ i, Matrix (J i) (I i) ℂ)
    (s : Steps (fun i => Sh × I i) M (PowerSeries ℂ))
    (u : Steps (fun i => Sh × J i) M (PowerSeries ℂ))
    (h : ∀ i < n, ∀ b w,
      (1 ⊗ₖ (U (i+1)).map PowerSeries.C) * cut b w (s i) =
        cut b w (u i) * (1 ⊗ₖ (U i).map PowerSeries.C)) :
    Flow (U n) (U 0) (t.gate m n s) (t.gate m n u) := by
  have hg := t.gate_intertwine m n (fun i => 1 ⊗ₖ U i) s u
  intro b w
  change _ * bR _ b w = bR _ b w * _
  rw [← bR_out, ← bR_in]
  apply congrArg (fun A => bR A b w)
  apply hg
  intro i hi
  refine extR fun b w => ?_
  rw [bR_out, bR_in, map_tensor, map_tensor]
  simp
  exact h i hi b w

end

/-! ## Many parallel readings -/

def fleet (m : ℕ) (Sh X P : Type) : Wire m Sh (X × P) ≃ X × Wire m Sh P where
  toFun i := (i.2.2.1, i.1, i.2.1, i.2.2.2)
  invFun i := (i.2.1, i.2.2.1, i.1, i.2.2.2)

variable [DecidableEq X]

/-- Stack inside the wires. -/
def convoy (u : X → Cable m Sh P' B P W) : Cable m Sh (X × P') B (X × P) W :=
  (stack u).submatrix (Prod.map (fleet ..) id) (Prod.map (fleet ..) id)

def gang (M : X → Matrix (Wire m Sh P) (Wire m Sh Q) ℂ) :
    Matrix (Wire m Sh (X × P)) (Wire m Sh (X × Q)) ℂ :=
  (stackWire M).submatrix (fleet ..) (fleet ..)

lemma cut_convoy (u : X → Cable m Sh P' B P W) (b w) :
    cut b w (convoy u) = gang fun x => cut b w (u x) := by
  rw [gang, ← cut_stack]
  rfl

lemma gang_mul [Fintype X] [Fintype Sh] [Fintype Q]
    (M : X → Matrix (Wire m Sh P) (Wire m Sh Q) ℂ)
    (N : X → Matrix (Wire m Sh Q) (Wire m Sh Q') ℂ) :
    gang M * gang N = gang fun x => M x * N x := by
  simp only [gang, Matrix.submatrix_mul_equiv, stackWire_mul]

lemma gang_jacket [DecidableEq P] (G : Matrix (Fin m × Sh) (Fin m × Sh) ℂ) :
    gang (fun _ : X => jacket G P) = jacket G (X × P) := by
  ext ⟨_,_,_,_⟩ ⟨_,_,_,_⟩
  simp [gang, jacket, stackWire_apply, Matrix.one_apply, fleet, ite_and]

lemma gang_wire [Fintype X] [DecidableEq Sh] [Fintype Sh] [Fintype Q]
    (M : X → Matrix (Wire m Sh P) (Wire m Sh Q) ℂ)
    (L : Matrix (X × Q) Q' ℂ)
    (x : X) (i : Wire m Sh P) (j : Wire m Sh Q') :
    (gang M * wire m Sh L) ((fleet ..).symm (x,i)) j =
      (M x * wire m Sh (L.submatrix (Prod.mk x) id)) i j := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp (fleet ..).symm, Fintype.sum_prod_type]
  simp only [gang, Matrix.submatrix_apply, Equiv.apply_symm_apply, stackWire_apply, ite_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Fintype.sum_ite_eq]
  rfl

/-- Bundle a family of flows with common source. -/
lemma flow_convoy [Fintype X] [DecidableEq Sh] [Fintype Sh] [Fintype P'] [Fintype Q]
    {t : Cable m Sh P' B P W} {u : X → Cable m Sh Q' B Q W}
    {out : Matrix (X × Q') P' ℂ} {inp : Matrix (X × Q) P ℂ}
    (h : ∀ x, Flow (out.submatrix (Prod.mk x) id) (inp.submatrix (Prod.mk x) id) t (u x)) :
    Flow out inp t (convoy u) := by
  intro b w
  rw [cut_convoy]
  ext i j
  obtain ⟨⟨x,i⟩,rfl⟩ := (fleet ..).symm.surjective i
  rw [gang_wire, ← h x]
  rfl

variable [Fintype Sh] [Fintype X] [Fintype P] [Fintype P']

lemma convoy_jacket [DecidableEq P] [DecidableEq P']
    {u f : X → Cable m Sh P' B P W}
    {G : Matrix (Fin m × Sh) (Fin m × Sh) ℂ}
    (h : ∀ x b w, jacket G P' * cut b w (u x) = cut b w (f x) * jacket G P)
    (b w) :
    jacket G (X × P') * cut b w (convoy u) =
      cut b w (convoy f) * jacket G (X × P) := by
  rw [← gang_jacket, ← gang_jacket, cut_convoy, cut_convoy, gang_mul, gang_mul]
  simp only [h]

open Tensor.Sensor

variable [Fintype B] [Fintype W] {n : ℕ} {l c r K : ℝ} {g : Game l c}
    {u : (ℕ → ℂ) → X → Cable m Sh P' B P W}

def gather (m n : ℕ) (Sh X P : Type) :
    Fin n × Wire m Sh (X × P) ≃ (Fin n × X) × Wire m Sh P :=
  (Equiv.prodCongr (Equiv.refl _) (fleet ..)).trans (Equiv.prodAssoc ..).symm

omit [Fintype Sh] [Fintype X] [Fintype P] [Fintype P'] [Fintype B] [Fintype W] in
lemma stack_convoy (v : Fin n → X → Cable m Sh P' B P W) :
    (stack fun i => convoy (v i)) =
      (stack (Function.uncurry v)).submatrix
        (Prod.map (gather ..) id) (Prod.map (gather ..) id) := by
  ext
  simp [stack_apply, convoy, Prod.map, gather, ite_and]

lemma hot_convoy
    (h : ∃ a : Fin n → ℕ → ℂ,
      ¬ g.lost 0 r (stack fun i : Fin n × X => u (a i.1) i.2)) :
    Hot g n r (fun a => convoy (u a)) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a, fun h => ha ?_⟩
  rw [stack_convoy] at h
  exact h.submatrix (gather ..).symm id (gather ..).symm id

lemma cold_convoy
    (h : ∀ a : Fin n → ℕ → ℂ, (∀ i j, ‖a i j‖ ≤ 1) →
      Slots.Falters g 1 r K (stack fun i : Fin n × X => u (a i.1) i.2)) :
    Cold g n r K (fun a => convoy (u a)) := by
  intro a ha
  rw [stack_convoy]
  exact (h a ha).submatrix ..

end OAI.NumberTheory.Transcendence.MumfordTate.B
