/- Includes modifications of code in Schanuel.Presentation.ColumnCost.
See further credits there and in previous TensorArrays files. -/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.TagTransfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Ops

/-!
# Building literals in rows and columns

block by block, vertically or horizontally: general target sigma
or general source sigma. In particular subarrays, mixed partial
assignments.

Compare VolumeComparison.ArithmeticTests.Rearrangement for assignments from variables, including
permutations. Will use that for weave, separately.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Tablet

open OAI.NumberTheory.Transcendence.Schanuel.Presentation Matrix

variable {X Y I : Type} {u : Tablet X}

lemma sol_zero (p : Tablet X) : p.Sol 0 0 := by
  rw [Sol, mulVec_zero]
  ext (_|_) <;> rfl

lemma Sol.smul {v x} (h : u.Sol v x) (c : ℂ) : u.Sol (c • v) (c • x) := by
  rw [Sol, mulVec_smul, h]
  ext (_|_) <;> simp [PP.pad]

lemma Sol.sigma_add [Fintype I] {v : I → _} {x : I → _} (h : ∀ i : I, u.Sol (v i) (x i)) :
    u.Sol (∑ i, v i) (∑ i, x i) := by
  rw [Sol, mulVec_sum]
  unfold Sol at h
  simp_rw [h]
  ext (_|_) <;> simp [PP.pad]

variable [Fintype X] {f : ValuationType} {L : ℝ}

structure Witness (p : Tablet X) (q : Tablet Y) (A : Matrix Y X ℂ)
    (W : Matrix q.clay.Var p.clay.Var ℂ) (f : ValuationType) (L : ℝ) : Prop where
  tint : p.clay.Tinted q.clay W f L
  pass : p.Pass q A W

lemma Witness.literal {q : Tablet Y} {A W} (h : u.Witness q A W f L) :
    u.Literal q A f L := ⟨_,h.tint,h.pass⟩

lemma Literal.zero (p : Tablet X) (q : Tablet Y) : p.Literal q 0 f L :=
  ⟨0, fun _ _ => Tint.zero .., fun _ _ _ => by
    rw [zero_mulVec, zero_mulVec]
    exact q.sol_zero⟩

lemma Literal.one (p : Tablet X) [DecidableEq X] (h : 1 ≤ L) : p.Literal p 1 f L := by
  classical
  exact ⟨_, p.clay.tinted_one h, fun _ _ g => by rwa [one_mulVec, one_mulVec]⟩

lemma Witness.scalar [DecidableEq X] (p : Tablet X) [DecidableEq p.clay.Var]
    (c) (h : f.v c ≤ L) :
    p.Witness p (c • 1) (c • 1) f L :=
  ⟨p.clay.tinted_scalar h, fun _ _ g => by
    rw [smul_mulVec, smul_mulVec, one_mulVec, one_mulVec]
    exact g.smul _⟩

variable [Fintype I] {T : I → Type} {p : ∀ i, Tablet (T i)}

lemma Witness.rows {A W} (h : ∀ i, u.Witness (p i)
    (A.submatrix (Sigma.mk i) id) (W.submatrix (slot p i) id) f L) :
    u.Witness (sigma p) A W f L :=
  ⟨fun j y => (h y.1).tint j y.2,
    fun _ _ g => (sol_sigma ..).mpr fun i => (h i).pass g⟩

lemma Literal.rows {A : Matrix (Sigma T) X ℂ} (h : ∀ i, u.Literal (p i)
    (A.submatrix (Sigma.mk i) id) f L) :
    u.Literal (sigma p) A f L := by
  choose W hw g using h
  let M : Matrix (sigma p).clay.Var u.clay.Var ℂ :=
    .of fun y => W y.1.1 ⟨y.1.2,y.2⟩
  exact (Witness.rows (W := M) fun i => ⟨hw i,g i⟩).literal

lemma slot_mulVec (p : ∀ i, Tablet (T i)) (W : Matrix Y (sigma p).clay.Var ℂ) (v) :
    W *ᵥ v = ∑ i, W.submatrix id (slot p i) *ᵥ (v ∘ slot p i) := by
  let E : (sigma p).clay.Var ≃ _ := Clay.sigmaE (bricks p)
  ext
  rw [Finset.sum_apply, mulVec, dotProduct, ← E.symm.sum_comp,
    Fintype.sum_sigma]
  rfl

variable [∀ i, Fintype (T i)] {q : Tablet Y}

lemma Witness.cols {A W} (h : ∀ i, (p i).Witness q
    (A.submatrix id (Sigma.mk i)) (W.submatrix id (slot p i)) f L) :
    (sigma p).Witness q A W f L :=
  ⟨fun x j => (h x.1).tint x.2 j, fun v x g => by
    have e : A *ᵥ x = ∑ i, A.submatrix id (Sigma.mk i) *ᵥ (x ∘ Sigma.mk i) := by
      ext; rw [Finset.sum_apply, mulVec, dotProduct, Fintype.sum_sigma]; rfl
    rw [slot_mulVec, e]
    exact Sol.sigma_add (fun i => (h i).pass ((sol_sigma ..).mp g i))⟩

lemma Literal.cols {A : Matrix Y (Sigma T) ℂ} (h : ∀ i, (p i).Literal q
    (A.submatrix id (Sigma.mk i)) f L) :
    (sigma p).Literal q A f L := by
  choose W hw g using h
  let M : Matrix q.clay.Var (sigma p).clay.Var ℂ :=
    .of fun y x => W x.1.1 y ⟨x.1.2,x.2⟩
  exact (Witness.cols (W := M) fun i => ⟨hw i,g i⟩).literal

variable {Z : Type}

lemma Literal.target (e : Y ≃ Z) {A : Matrix Z X ℂ} (h : u.Literal q (A.submatrix e id) f L) :
    u.Literal (q.reindex e) A f L := by
  obtain ⟨_,t,k⟩ := h
  exact ⟨_,t,fun _ _ s => (sol_reindex ..).mpr (k s)⟩

lemma Literal.source [Fintype Z] (e : X ≃ Z) {A : Matrix Y Z ℂ}
    (h : u.Literal q (A.submatrix id e) f L) :
    (u.reindex e).Literal q A f L := by
  obtain ⟨_,t,k⟩ := h
  refine ⟨_,t,fun v z s => ?_⟩
  have eq : A.submatrix id e *ᵥ (z ∘ e) = A *ᵥ z := by
    ext i; exact e.sum_comp (fun j => A i j * z j)
  exact eq ▸ k ((sol_reindex ..).mp s)

variable {w : Tablet Z}

lemma Literal.sumRows {A : Matrix Y X ℂ} {B : Matrix Z X ℂ}
    (h : u.Literal q A f L) (g : u.Literal w B f L) :
    u.Literal (q.sum w) (fromRows A B) f L := by
  apply Literal.target
  apply Literal.rows
  rintro (_|_)
  · exact h
  · exact g

lemma Literal.sumCols [Fintype Y] {A : Matrix Z X ℂ} {B : Matrix Z Y ℂ}
    (h : u.Literal w A f L) (g : q.Literal w B f L) :
    (u.sum q).Literal w (fromCols A B) f L := by
  -- As for Schanuel.Presentation.TotalVolume.
  let : ∀ i : Bool, Fintype (bif i then Y else X) :=
    Bool.rec (inferInstanceAs (Fintype X)) (inferInstanceAs (Fintype Y))
  apply Literal.source
  apply Literal.cols
  rintro (_|_)
  · exact h
  · exact g

lemma Literal.post [Fintype Y] {A : Matrix Y X ℂ} (h : u.Literal q A f L)
    (P : Matrix Z Y ℂ) (hp) :
    u.Literal (q.push P hp) (P * A) f L := by
  obtain ⟨_,t,k⟩ := h
  exact ⟨_,t,fun _ _ s => (sol_push ..).mpr ⟨_,k s,mulVec_mulVec ..⟩⟩

lemma Literal.pre [Fintype Z] {P : Matrix Z X ℂ} {hp} {A : Matrix Y Z ℂ}
    (h : u.Literal q (A * P) f L) :
    (u.push P hp).Literal q A f L := by
  obtain ⟨_,t,k⟩ := h
  refine ⟨_,t,fun _ _ s => ?_⟩
  obtain ⟨_,s0,rfl⟩ := (sol_push ..).mp s
  rw [mulVec_mulVec]
  exact k s0

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Tablet
