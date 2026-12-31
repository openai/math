module

public import OAI.NumberTheory.Langlands.LMS.HeightAPI
public import OAI.NumberTheory.Langlands.RecognitionLevel
public import OAI.NumberTheory.Langlands.FlagDegree

/-!
# Height as a flag degree

Recognition in a generic cone LMS lets us view the degree of a height (base,
or with reference adjustments) as a degree on square-integrable flags,
in probability units.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Height

open Geometry.Langlands

variable {C : Ac} [Tensor C] [Rows C] {I : Type*} {n : I → ℝ}
  {G : LMS C} [G.Cone] {L : I → LMS C} {R : ∀ i, G.Solar (L i)}

section

variable (H : G.Height n L R) (A : Row C) [LampOK (G A)] [Recognized (G A)]

/-- Flag degree (base references). -/
def flag : FlagDegree (Lamp (G A)) where
  toFun x := H.d ((recognition _).symm x)
  total := H.top A
  zero := by rw [recognition_symm_zero, H.d_zero]
  ne_top _ := H.ne_top _
  usc := (H.usc A).comp isometry_recognition_symm.continuous
  supermod x y := by
    dsimp only
    rw [map_sup, map_inf]
    exact H.supermod A _ _
  addConst x u := by rw [recognition_symm_addConst, H.d_shift]
  scale x u hu := by rw [recognition_symm_scale, H.d_dilate _ hu]

theorem flag_apply (x : Score2 (Lamp (G A))) :
    H.flag A x = H.d ((recognition _).symm x) := rfl

@[simp] theorem flag_total : (H.flag A).total = H.top A := rfl

variable {A}

@[simp] theorem flag_recognition (x : G A) :
    H.flag A (recognition _ x) = H.d x := by
  rw [flag_apply, OrderIso.symm_apply_apply]

@[simp] theorem flag_ind (a : Lamp (G A)) : H.flag A (.ind a) = H.d a.val := by
  rw [flag_apply, recognition_symm_ind]

end

namespace Laws

variable {H : G.Height n L R} (hl : H.Laws) {A : Row C} [LampOK (G A)] [Recognized (G A)]
  (s : Finset I) (z : ∀ i, L i A)

/-- Flag degree (reference adjustments). -/
def adjFlag : FlagDegree (Lamp (G A)) where
  toFun x := H.adj s z ((recognition _).symm x)
  total := H.adjTop s z
  zero := by rw [recognition_symm_zero, hl.adj_zero]
  ne_top _ := hl.adj_ne_top _ _ _
  usc := (hl.adj_usc s z).comp isometry_recognition_symm.continuous
  supermod x y := by
    dsimp only
    rw [map_sup, map_inf]
    exact H.adj_supermod s z _ _
  addConst x u := by rw [recognition_symm_addConst, hl.adj_shift]
  scale x u hu := by rw [recognition_symm_scale, hl.adj_dilate _ _ _ hu]

theorem adjFlag_apply (x : Score2 (Lamp (G A))) :
    hl.adjFlag s z x = H.adj s z ((recognition _).symm x) := rfl

@[simp] theorem adjFlag_total : (hl.adjFlag s z).total = H.adjTop s z := rfl

@[simp] theorem adjFlag_recognition (x : G A) :
    hl.adjFlag s z (recognition _ x) = H.adj s z x := by
  rw [adjFlag_apply, OrderIso.symm_apply_apply]

@[simp] theorem adjFlag_ind (a : Lamp (G A)) :
    hl.adjFlag s z (.ind a) = H.adj s z a.val := by
  rw [adjFlag_apply, recognition_symm_ind]

end Laws
end OAI.NumberTheory.Langlands.LMS.Height
