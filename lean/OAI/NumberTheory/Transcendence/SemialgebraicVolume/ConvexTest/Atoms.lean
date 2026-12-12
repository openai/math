module

public import OAI.NumberTheory.Transcendence.SemialgebraicVolume.NormalForm

/-!
# Volume atoms for the convex normal form

A family formula yields an atom expressing the volume of each fiber.
We identify the product and tuple coordinates and translate the volume
conditions on a height function into conditions on these atoms.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.SemialgebraicVolume.ConvexTest

open MeasureTheory

variable {p k d n : ℕ}

lemma volume_snoc (s : Set (Vec (d + 1))) :
    volume s = volume {w : Vec d × ℝ | Fin.snoc w.1 w.2 ∈ s} := by
  let e : (Vec d × ℝ) ≃ᵐ Vec (d + 1) := MeasurableEquiv.prodComm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last d)).symm
  have mp : MeasurePreserving e volume volume :=
    ((volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last d)).symm _).comp
      Measure.measurePreserving_swap
  have eq (w : Vec d × ℝ) : e w = Fin.snoc w.1 w.2 := Fin.insertNth_last (α := fun _ => ℝ) w.2 w.1
  rw [← mp.measure_preimage_equiv s]
  exact congrArg volume (Set.ext fun _ => by simp [eq])

/-- Volume-language atom for the fiber indexed by `x`. -/
def atom (fam : Fml FLang (n+(d+1))) (x : Vec n) (y : ℝ) : Prop :=
  volInterp _ (.of n (d+1) fam) (Fin.snoc x y)

/-- The family condition in `Correct`. -/
def IsFamily (h : Vec p × Vec k × Vec d → ℝ) (fam : Fml FLang (p+k+(d+1))) : Prop :=
  ∀ a u t s,
    fam.feval (Fin.append (Fin.append a u) (Fin.snoc t s)) ↔
      u ∈ witnesses k ∧ (t,s) ∈ body h a u

/-- The volume clauses in `GoodHeight`. -/
def VolumeSpec (φ : Fml VLang p) (h : Vec p × Vec k × Vec d → ℝ) : Prop :=
  (∀ a u, u ∈ witnesses k → volume (body h a u) ≤ 1/2) ∧
  ∀ a, φ.veval a ↔ ∃ u ∈ witnesses k, volume (body h a u) = 1/2

variable {h : Vec p × Vec k × Vec d → ℝ} {fam : Fml FLang (p+k+(d+1))}

lemma atom_iff (hf : IsFamily h fam) (a : Vec p) (u : Vec k) (y : ℝ) :
    atom fam (Fin.append a u) y ↔
      0 ≤ y ∧ volume {w | u ∈ witnesses k ∧ w ∈ body h a u} = ENNReal.ofReal y := by
  simp only [atom, volInterp, Fin.snoc_last, Fin.snoc_castSucc]
  rw [volume_snoc]
  simp only [Set.mem_ofPred_eq, hf _ _ _ _]

lemma ofReal_half : ENNReal.ofReal (1/2) = 1/2 := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- Exactly half volume in product coordinates corresponds to the
single volume test in tuple coordinates, given the family formula.
(This applies to any output as in `Correct`.) -/
lemma atom_half (hf : IsFamily h fam) (a : Vec p) (u : Vec k) :
    atom fam (Fin.append a u) (1/2) ↔ u ∈ witnesses k ∧ volume (body h a u) = 1/2 := by
  rw [atom_iff hf, ofReal_half, and_iff_right (by norm_num)]
  have hn : (0 : ENNReal) ≠ 1/2 := by
    rw [← ofReal_half]
    exact ne_of_lt (ENNReal.ofReal_pos.mpr (by norm_num))
  by_cases hu : u ∈ witnesses k <;> simp [hu]
  simpa using hn

lemma atom_half' (hf : IsFamily h fam) (a : Vec p) (u : Vec k) :
    (∃ y, atom fam (Fin.append a u) y ∧ y + y = 1) ↔
      u ∈ witnesses k ∧ volume (body h a u) = 1/2 := by
  rw [← atom_half hf]
  constructor
  · rintro ⟨y, hy, e⟩; exact (show y = 1/2 by linarith) ▸ hy
  · exact fun h => ⟨_, h, by norm_num⟩

private lemma le_half_aux (v : ENNReal) :
    (∃ y : ℝ, (0 ≤ y ∧ v = ENNReal.ofReal y) ∧ y + y ≤ 1) ↔ v ≤ 1/2 := by
  constructor
  · rintro ⟨y, ⟨-, rfl⟩, e⟩
    rw [← ofReal_half]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · intro h
    have hf : (1:ENNReal)/2 < ⊤ := ENNReal.div_lt_top (by simp) (by norm_num)
    have hn := (h.trans_lt hf).ne
    have ht := (ENNReal.toReal_le_toReal hn hf.ne).mpr h
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at ht
    exact ⟨_, ⟨ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hn).symm⟩, by linarith⟩

lemma atom_le_half (hf : IsFamily h fam) (a : Vec p) (u : Vec k) :
    (∃ y, atom fam (Fin.append a u) y ∧ y + y ≤ 1) ↔
      (u ∈ witnesses k → volume (body h a u) ≤ 1/2) := by
  simp only [atom_iff hf, le_half_aux]
  by_cases hu : u ∈ witnesses k <;> simp [hu]

/-- Condition to check in the volume language. -/
lemma volumeSpec_iff (hf : IsFamily h fam) (φ : Fml VLang p) :
    VolumeSpec φ h ↔
      (∀ (a : Vec p) (u : Vec k), ∃ y, atom fam (Fin.append a u) y ∧ y + y ≤ 1) ∧
      ∀ (a : Vec p), φ.veval a ↔ ∃ u : Vec k,
        ∃ y, atom fam (Fin.append a u) y ∧ y + y = 1 := by
  simp only [VolumeSpec, atom_half' hf, atom_le_half hf]

end OAI.NumberTheory.Transcendence.SemialgebraicVolume.ConvexTest
