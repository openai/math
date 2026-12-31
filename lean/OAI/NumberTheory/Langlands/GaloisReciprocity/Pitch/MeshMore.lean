module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mesh
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-! Basic lemmas on boxes and pixel fees. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections

open Filter _root_.MeasureTheory

variable (K : Sky) (d : Side) (b : Box)

@[simp] theorem box_side : (box K d b).side = d := rfl

theorem box_thick : (box K d b).thick = b.profile := rfl

@[simp] theorem box_low_mass : (box K .low b).mass = b.mass :=
  b.mass_profile

@[simp] theorem box_high_mass : (box K .high b).mass = b.moment :=
  b.moment_profile

@[simp] theorem box_low_otherMass : (box K .low b).otherMass = b.moment :=
  b.moment_profile

@[simp] theorem box_high_otherMass : (box K .high b).otherMass = b.mass :=
  b.mass_profile

theorem box_mass_pos : 0 < (box K d b).mass := by
  cases d
  · rw [box_low_mass]; exact b.mass_pos
  · rw [box_high_mass]; exact b.moment_pos

theorem mem_box {z : K.Z} : (box K d b).thick z ≠ 0 ↔ z.1.toAdd ∈ b.band.region := by
  simp [box_thick, Box.profile_apply, b.pos.ne']

theorem box_short : (box K d b).Short := by
  have t := b.band.short
  unfold bandwidth at t
  refine ⟨b.band.lo, Eventually.of_forall fun z hz => ?_⟩
  have h := (mem_box _ _ _).mp hz
  exact ⟨h.1.le, h.2.trans (by linarith)⟩


namespace Pixel
variable {K} (C : Pixel K) {s : Finset ℝ}

open scoped Classical in
lemma cell_apply (X : Shape K) (i) (z : K.Z) :
    (C.cell X i).thick z = if C.tag z = i then X.thick z else 0 := by
  simp [cell, Set.indicator]

lemma mem_cell (X : Shape K) (i) (z : K.Z) :
    (C.cell X i).thick z ≠ 0 ↔ C.tag z = i ∧ X.thick z ≠ 0 := by
  simp [cell_apply]

lemma cells_apart (X : Shape K) :
    Pairwise fun i j => ∀ z, (C.cell X i).thick z = 0 ∨ (C.cell X j).thick z = 0 := by
  intro i j h z
  by_cases hzi : C.tag z = i <;> simp [cell_apply, hzi, h]

theorem piece_box : C.Piece b s (box K d b) where
  inside _ := le_rfl
  same h h' _ _ := by simp [box_thick, Box.profile_apply, h, h']

variable {b C} {X : Shape K}

theorem Piece.cell (h : C.Piece b s X) (i : C.Addr) : C.Piece b s (C.cell X i) where
  inside z := by
    rw [cell_apply]
    split
    · exact h.inside z
    · exact b.profile.nonneg_apply z
  same hx hy e f := by rw [cell_apply, cell_apply, e, h.same hx hy e f]

theorem Piece.refine (h : C.Piece b s X) {t} (ht : s ⊆ t) : C.Piece b t X where
  inside := h.inside
  same hx hy e f := h.same hx hy e (f.weaken ht)


namespace Budget
variable {d} {S : Scale} {R : ℝ} (h : C.Budget S R)

include h
theorem one (hb : S.d ≤ b.band.len) (hs : (s.card : ℝ) ≤ Real.exp (S.M ^ 250))
    (hx : C.Piece b s X) :
    X.Regular ∧ X.energy ≤ R * b.mass * b.age * b.band.lower := by
  obtain ⟨h₁, h₂⟩ := h b hb s hs (fun _ : Unit => X) (fun _ => hx)
    (fun _ _ n => (n (Subsingleton.elim _ _)).elim)
  exact ⟨h₁ (), by simpa using h₂⟩

theorem atBox (d) (hb : S.d ≤ b.band.len) :
    (box K d b).Regular ∧ (box K d b).energy ≤ R * b.mass * b.age * b.band.lower :=
  h.one (s := ∅) hb (by simpa using (Real.exp_pos _).le) (piece_box d b C)

theorem cellsAt (d) (hb : S.d ≤ b.band.len) :
    (∀ i, (C.cell (box K d b) i).Regular) ∧
    ∑ i, (C.cell (box K d b) i).energy ≤ R * b.mass * b.age * b.band.lower :=
  h b hb ∅ (by simpa using (Real.exp_pos _).le) _
    ((C.piece_box d b).cell) (C.cells_apart _)

theorem mono {R' : ℝ} (hr : R ≤ R') : C.Budget S R' := by
  intro b hb s hs i _ X hx hx'
  obtain ⟨h₁, h₂⟩ := h b hb s hs X hx hx'
  refine ⟨h₁, h₂.trans ?_⟩
  gcongr <;> first | exact b.pos.le | exact b.mass_pos.le | exact b.band.lower_pos.le

end Budget
end Pixel
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

