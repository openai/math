module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SystemMaps

/-!
# Exactness after any scalar extension in de Rham

We use pseudo-inverses as in `Groups.RSys.Rect` variants for monos/epis.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Groups Matrix

variable {n m k : Type} [Fintype n] [Fintype m] [Fintype k]
  {R S : Type} [CommRing R] [CommRing S]

lemma ker_pseudo [DecidableEq n] {f : Matrix m n R} {F : Matrix n m R} (e : f * F * f = f) :
    f.mulVecLin.ker = (1 - F * f).mulVecLin.range := by
  apply le_antisymm
  · intro x hx
    change f *ᵥ x = 0 at hx
    refine ⟨x, ?_⟩
    rw [mulVecLin_apply, sub_mulVec, one_mulVec, ← mulVec_mulVec, hx, mulVec_zero, sub_zero]
  · rw [mat_range_le_ker, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, e, sub_self]

lemma range_pseudo [DecidableEq m] {f : Matrix m n R} {F : Matrix n m R}
    (e : f * F * f = f) :
    f.mulVecLin.range = (1 - f * F).mulVecLin.ker := by
  apply le_antisymm
  · rw [mat_range_le_ker, Matrix.sub_mul, Matrix.one_mul, e, sub_self]
  · intro x hx
    rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at hx
    exact ⟨F *ᵥ x, (mulVec_mulVec ..).trans hx.symm⟩

lemma pseudo_map {f : Matrix m n R} {F : Matrix n m R}
    (e : f * F * f = f) (x : R →+* S) :
    f.map x * F.map x * f.map x = f.map x := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, e]

lemma exact_map_pseudo [DecidableEq m] {f : Matrix m n R} {g : Matrix k m R}
    {F : Matrix n m R} {G : Matrix m k R}
    (e : f * F * f = f) (e' : g * G * g = g) (x : R →+* S) :
    Function.Exact (f.map x).mulVec (g.map x).mulVec ↔
      ((1 - f * F) * (1 - G * g)).map x = 0 ∧ (g * f).map x = 0 := by
  rw [mat_exact_iff, le_antisymm_iff, mat_range_le_ker,
    ker_pseudo (pseudo_map e' x), range_pseudo (pseudo_map e x), mat_range_le_ker]
  simp only [Matrix.map_mul, Matrix.map_sub x x.map_sub, Matrix.map_one x x.map_zero x.map_one]

namespace Panel.Map

variable {p : ℕ} [Fact p.Prime] {H : Hall}
  [DecidableEq n] [DecidableEq m] [DecidableEq k]
  [Clarity] {X : Panel p H n} {Y : Panel p H m} {Z : Panel p H k}
  (x : H.A →+* R) (f : X.Map Y)

lemma inj_after (h : f.Mono) : Function.Injective (f.dR.map x).mulVec := by
  obtain ⟨F, e⟩ := f.rankFacts.left h
  exact minj_of_leftInverse (C := F.map x)
    (by rw [← Matrix.map_mul, e]; simp)

lemma surj_after (h : f.Epi) : Function.Surjective (f.dR.map x).mulVec := by
  obtain ⟨F, e⟩ := f.rankFacts.right h
  exact msurj_of_rightInverse (C := F.map x)
    (by rw [← Matrix.map_mul, e]; simp)

theorem exact_after (g : Y.Map Z) (h : Function.Exact f.β.mulVec g.β.mulVec) :
    Function.Exact (f.dR.map x).mulVec (g.dR.map x).mulVec := by
  obtain ⟨F,e⟩ := f.rankFacts.splits
  obtain ⟨G,e'⟩ := g.rankFacts.splits
  let j := algebraMap H.A (FractionRing H.A)
  rw [← exact_dR j, exact_map_pseudo e e'] at h
  rw [exact_map_pseudo e e']
  have lift {a b : Type} {M : Matrix a b H.A} (h : M.map j = 0) :
      M.map x = 0 := by
    rw [← Matrix.map_zero j (map_zero _)] at h
    rw [Matrix.map_injective (IsFractionRing.injective ..) h, Matrix.map_zero x (map_zero _)]
  exact ⟨lift h.1,lift h.2⟩

end Panel.Map

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
