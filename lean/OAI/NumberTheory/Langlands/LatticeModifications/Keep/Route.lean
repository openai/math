module

public import OAI.NumberTheory.Langlands.LatticeModifications.Struck
public import OAI.NumberTheory.Langlands.LatticeModifications.Keep.Column

/-!
# Routing one factor onto a shelf

Gets the form I+a w e_h⁎ after routing an upper cell motion,
using `aim_upper` and zero padding (the sign on down-arrow goes on a).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Keep

open Matrix Fr
variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

variable {Λ : Type} [CommRing Λ]

variable {n : ℕ} {E : Type} {P : Profile n E} (j : P.Panel)
local notation "s" => P.step j
variable (r : (P.shot j).shelf ι)

def row : (j : P.Panel) → (P.shot j).shelf ι → (Fin (P.size j) ↪ ι)
  | .inl i, r => r.strip (P.step (.inl i)).down (P.step (.inl i)).factor
  | .inr _, r => r.strip () ()

abbrev mark := row j r (s).headFin

def port : Gauge (P.size j) (P.Factors j) Λ →* GL ι Λ :=
  r.fill.comp (P.nock j)

variable (g : Gauge (P.size j) (P.Factors j) Λ)

lemma map_port {Γ : Type} [CommRing Γ] (f : Λ →+* Γ) :
    GeneralLinearGroup.map f (port j r g) = port j r (Gauge.map f g) := by
  change GeneralLinearGroup.map f (r.fill _) = r.fill _
  rw [r.map_fill]; exact congrArg r.fill (P.map_nock ..)

lemma port_diag (i k) :
    (port j r g).val (row j r i) (row j r k) = (g (s).factor).val i k := by
  cases j
  · simp [port, row, Shelf.fill_diag, Profile.nock]
  · exact r.fill_diag ..

lemma port_out {i} (hi : i ∉ Set.range (row j r)) (k) :
    (port j r g).val i (row j r k) = 0 := by
  cases j <;> exact r.fill_other' _ hi k

private lemma fill_col {σ : BankSpec} (r : σ.shelf ι) (x : σ.Bank Λ)
    (b : σ.Lane) (e : σ.Wire)
    (one : ∀ b' e', ¬ (b' = b ∧ e' = e) → x b' e' = 1)
    (i : ι) {k} (hk : k ∉ Set.range (r.strip b e)) :
    (r.fill x).val i k = if i = k then 1 else 0 := by
  induction i, k using r.entry_induction
  case diag b' e' i k =>
    rw [r.fill_diag, one b' e' (by rintro ⟨rfl, rfl⟩; exact hk ⟨_, rfl⟩)]
    simp [one_apply]
  case other hk' =>
    rw [r.fill_other _ hk', ite_eq_right (fun h => hk' ⟨_, h⟩)]
  case row h => exact r.fill_row _ h _

lemma port_else (one : ∀ e, e ≠ (s).factor → g e = 1)
    (i : ι) {k} (hk : k ∉ Set.range (row j r)) :
    (port j r g).val i k = if i = k then 1 else 0 := by
  cases j
  · apply fill_col _ _ _ _ _ _ hk
    intro b e ne; dsimp [Profile.nock]
    split
    · rename_i h
      exact one e (fun t => ne ⟨h.symm, t⟩)
    · rfl
  · apply fill_col _ _ _ _ _ _ hk
    intro _ _ ne; exact (ne ⟨rfl, rfl⟩).elim

lemma port_diag_p (rank : (s).rank = 1) :
    port j r ((s).asc.diag (piUnit p)) = D p (mark j r) := by
  classical
  let del := (s).asc.diag (piUnit p)
  have one (e) (ne : e ≠ (s).factor) : del e = 1 := by
    apply Units.ext
    change Gauge.matrix ((s).asc.diag _) e = 1
    rw [Step.matrix_diag]
    simp [Step.asc, ne]
  apply Units.ext; ext i k : 1
  rw [D_val, diagonal_apply]
  by_cases hk : k ∈ Set.range (row j r)
  · obtain ⟨k, rfl⟩ := hk
    by_cases hi : i ∈ Set.range (row j r)
    · obtain ⟨i, rfl⟩ := hi
      rw [port_diag]
      change Gauge.matrix ((s).asc.diag _) _ _ _ = _
      rw [Step.matrix_diag, diagonal_apply]
      have head : i.val < 1 ↔ i = (s).headFin := by simp [Fin.ext_iff, Step.headFin]
      simp [Step.asc, rank, mark, head]
    rw [port_out _ _ _ hi, ite_eq_right (fun h => hi ⟨_, h.symm⟩)]
  rw [port_else _ _ _ one _ hk]
  split
  · subst i; rw [ite_eq_right (fun h => hk ⟨_, h.symm⟩)]
  rfl

def sail (w : (s).UpperIdx → Λ) : ι → Λ :=
  Function.extend (row j r) ((s).wing *ᵥ w) 0

omit [Fintype ι] [DecidableEq ι] in
lemma sail_row (w : (s).UpperIdx → Λ) (i) :
    sail j r w (row j r i) = ((s).wing *ᵥ w) i :=
  (row j r).injective.extend_apply ..

omit [Fintype ι] [DecidableEq ι] in
lemma sail_out (w : (s).UpperIdx → Λ) {i} (hi : i ∉ Set.range (row j r)) :
    sail j r w i = 0 :=
  Function.extend_apply' _ _ _ hi

lemma arrow (rank : (s).rank = 1) (w : (s).UpperIdx → Λ) (a : Λ) (i k) :
    (port j r ((s).aimer ((s).upper (a • w)))).val i k =
      (1 : Matrix ι ι Λ) i k +
        if k = mark j r then (if (s).down then -a else a) * sail j r w i else 0 := by
  by_cases hk : k ∈ Set.range (row j r)
  · obtain ⟨k, rfl⟩ := hk
    by_cases hi : i ∈ Set.range (row j r)
    · obtain ⟨i, rfl⟩ := hi
      rw [port_diag]
      change (s).aimMat ((s).upper _) i k = _
      rw [Step.aim_upper rank, sail_row]
      cases (s).down <;> simp [mark, one_apply, mulVec_neg, mulVec_smul]
    rw [port_out _ _ _ hi, sail_out _ _ _ hi, one_apply,
      ite_eq_right (fun h => hi ⟨_, h.symm⟩), mul_zero, ite_self, add_zero]
  rw [ite_eq_right (fun h => hk ⟨_, h.symm⟩), add_zero, one_apply]
  refine port_else j r _ (fun e ne => ?_) i hk
  have off : (s).off (a • w) e = 0 := by
    ext
    rw [Step.off, of_apply, dite_eq_right (fun h => ne ((s).factor_of_mixed h.1 h.2))]
    rfl
  have one : (s).upper (a • w) e = 1 := by
    apply Units.ext
    change Gauge.matrix ((s).upper _) e = 1
    rw [Step.matrix_upper, Pi.add_apply, off, add_zero]
    rfl
  simp [Step.aimer, one]

end OAI.NumberTheory.Langlands.LatticeModifications.Keep
