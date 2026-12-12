module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Generation
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.GenerationCriterion
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CommonSpread
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic

/-!
# Binary intersections and sums

*Arithmetic estimates* §8 L19586–88. Also wrappers around the generation rules.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open FormalFlags Groups Matrix
open scoped PowerSeries LaurentSeries

open Function

section

variable {K : IntermediateField ℚ ℂ}
  {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  {X : Slot 2 K m} {Y : Slot 2 K n}
variable [FlagMinimality] [IsAlgClosed K] {l : Bool}

namespace Slot

lemma IsSeed.genL {F} (h : X.IsSeed l F) : X.GenL l F :=
  (FlagMinimality.least K l).rulesL.seed h

lemma GenL.sp {F} (h : X.GenL l F) : X.GenK l F.sp :=
  (FlagMinimality.least K l).rulesK.sp h

section
variable {F : ModuleFlag K⸨X⸩ m} {G : ModuleFlag K⸨X⸩ n}

lemma GenL.plus {Z} (h : X.GenL l F) (g : Y.GenL l G) (s : X.IsSum Y Z) :
    Z.GenL l (F.plus G) :=
  (FlagMinimality.least K l).rulesL.plus s h g

lemma GenL.map (h : X.GenL l F) {M} (f : X.Map Y M) (e : Surjective M.mulVec) :
    Y.GenL l (F.map (castL M)) :=
  (FlagMinimality.least K l).rulesL.map f e h

lemma GenL.comap (g : Y.GenL l G) {M} (f : X.Map Y M) (i : Injective M.mulVec) :
    X.GenL l (G.comap (castL M)) :=
  (FlagMinimality.least K l).rulesL.comap f i g

end

section
variable {F : ModuleFlag K m} {G : ModuleFlag K n}

lemma GenK.plus {Z} (h : X.GenK l F) (g : Y.GenK l G) (s : X.IsSum Y Z) :
    Z.GenK l (F.plus G) :=
  (FlagMinimality.least K l).rulesK.plus s h g

lemma GenK.map (h : X.GenK l F) {M} (f : X.Map Y M) (e : Surjective M.mulVec) :
    Y.GenK l (F.map M) :=
  (FlagMinimality.least K l).rulesK.map f e h

lemma GenK.comap (g : Y.GenK l G) {M} (f : X.Map Y M) (i : Injective M.mulVec) :
    X.GenK l (G.comap M) :=
  (FlagMinimality.least K l).rulesK.comap f i g

end

end Slot
end

namespace FormalFlags

section
variable {R : Type} [CommRing R] {n : Type} [DecidableEq n] [Fintype n]

private lemma sum_steps (F G : ModuleFlag R n) :
    (F.plus G).map (fromCols 1 1) = F ⊔ G := by
  ext i z
  change _ ↔ _ ∈ _ ⊔ _
  rw [ModuleFlag.mem_map, Submodule.mem_sup]
  simp only [ModuleFlag.mem_plus, fromCols_mulVec, one_mulVec]
  constructor
  · rintro ⟨u,⟨hx,hy⟩,e⟩
    exact ⟨_,hx,_,hy,e⟩
  · rintro ⟨x,hx,y,hy,e⟩
    exact ⟨Sum.elim x y,⟨hx,hy⟩,e⟩

private lemma inter_steps (F G : ModuleFlag R n) :
    (F.plus G).comap (fromRows 1 1) = F ⊓ G := by
  ext i z
  rw [ModuleFlag.mem_comap, ModuleFlag.mem_plus, fromRows_mulVec, one_mulVec]
  rfl

end

variable {K : IntermediateField ℚ ℂ} [IsAlgClosed K]
variable {n : Type} [DecidableEq n] [Fintype n]
variable [FlagMinimality] [MarkedBaseChange] [Calendar]

lemma meets (l : Bool) (X : Slot 2 K n) : Meets l X := by
  refine ⟨X.exists_sum X, ?_⟩
  intro S s i p
  have f : X.Map S i := by
    have : i = matInl n n K + matInr n n K := by
      ext (j|j) k <;> simp [i, matInl, matInr]
    rw [this]
    exact s.inl.add s.inr
  have g : S.Map X p := by
    have : p = matFst n n K + matSnd n n K := by
      ext j (k|k) <;> simp [p, matFst, matSnd]
    rw [this]
    exact s.fst.add s.snd
  have inj : Injective i.mulVec := minj_of_leftInverse (matFst_mul_rows ..)
  have surj : Surjective p.mulVec := msurj_of_rightInverse (cols_mul_matInl ..)
  refine ⟨f, by simp [i, fromRows_mulVec], g,
    by simp [p, fromCols_mulVec], inj, surj, ?_, ?_⟩
  · intro F G h k
    have infEq : (F.plus G).comap (castL i) = F ⊓ G := by
      rw [castL, fromRows_map, Matrix.map_one _ (map_zero _) (map_one _), inter_steps]
    have supEq : (F.plus G).map (castL p) = F ⊔ G := by
      rw [castL, fromCols_map, Matrix.map_one _ (map_zero _) (map_one _), sum_steps]
    have q := h.plus k s
    rw [← infEq, ← supEq]
    exact ⟨q, rfl, q.comap f inj, rfl, q.map g surj⟩
  · intro F G h k
    have q := h.plus k s
    rw [← inter_steps, ← sum_steps]
    exact ⟨q, rfl, q.comap f inj, rfl, q.map g surj⟩

end FormalFlags

/-! ## Convenient projections -/

namespace Slot

variable {K : IntermediateField ℚ ℂ}
  {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  {X : Slot 2 K m} {Y : Slot 2 K n}

variable {l : Bool} [Laws] [IsAlgClosed K]

lemma GenL.tensor {F G} {Z} (h : X.GenL l F) (g : Y.GenL l G) (s : X.IsTensor Y Z) :
    Z.GenL l (F.tensor G) :=
  (Laws.tensor l X Y).2 Z s F G h g

namespace GenL

variable {F G : ModuleFlag K⸨X⸩ m}

lemma good (h : X.GenL l F) : F.Good :=
  ((Laws.transversality l K).generatedL h).1

lemma griff (h : X.GenL l F) (d) : F.Griff (covL X.matrix d) :=
  ((Laws.transversality l K).generatedL h).2 d

lemma inf_sup (h : X.GenL l F) (g : X.GenL l G) :
    X.GenL l (F ⊓ G) ∧ X.GenL l (F ⊔ G) := by
  obtain ⟨⟨S,s⟩,k⟩ := Laws.meets l X
  obtain ⟨_,_,_,_,_,_,a,_⟩ := k S s
  obtain ⟨_,_,p,_,q⟩ := a F G h g
  exact ⟨p,q⟩

lemma inf (h : X.GenL l F) (g : X.GenL l G) : X.GenL l (F ⊓ G) :=
  (h.inf_sup g).1

lemma sup (h : X.GenL l F) (g : X.GenL l G) : X.GenL l (F ⊔ G) :=
  (h.inf_sup g).2

end GenL

namespace GenK

variable {F G : ModuleFlag K m}

lemma good (h : X.GenK l F) : F.Good :=
  ((Laws.transversality l K).generatedK h).1

lemma griff (h : X.GenK l F) (d) : F.Griff (covK X.matrix d) :=
  ((Laws.transversality l K).generatedK h).2 d

lemma inf_sup (h : X.GenK l F) (g : X.GenK l G) :
    X.GenK l (F ⊓ G) ∧ X.GenK l (F ⊔ G) := by
  obtain ⟨⟨S,s⟩,k⟩ := Laws.meets l X
  obtain ⟨_,_,_,_,_,_,_,a⟩ := k S s
  obtain ⟨_,_,p,_,q⟩ := a F G h g
  exact ⟨p,q⟩

lemma inf (h : X.GenK l F) (g : X.GenK l G) : X.GenK l (F ⊓ G) :=
  (h.inf_sup g).1

lemma sup (h : X.GenK l F) (g : X.GenK l G) : X.GenK l (F ⊔ G) :=
  (h.inf_sup g).2

end GenK

end Slot
end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
