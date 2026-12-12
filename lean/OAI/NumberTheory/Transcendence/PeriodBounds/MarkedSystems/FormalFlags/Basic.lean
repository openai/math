module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.ModuleFlag

/-!
# Basic operations and specialization on flags

Adapting `PeriodBounds.FlagInterpolation.Tape` for the elementary compatibility
lemmas for map/comap and plus, here also over rings and without fixing the bound.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Matrix
open scoped PowerSeries LaurentSeries

variable {R : Type} [CommRing R] {K : Type} [Field K] {m n : Type}

namespace ModuleFlag

variable {F : ModuleFlag R m} {G : ModuleFlag R n} {i j : ℤ}

lemma mem_plus {v} :
    v ∈ F.plus G i ↔ v ∘ Sum.inl ∈ F i ∧ v ∘ Sum.inr ∈ G i :=
  Iff.rfl

lemma Good.top_of_le (hf : F.Good) (hi : F i = ⊤) (h : j ≤ i) : F j = ⊤ :=
  top_unique (hi.ge.trans (hf.anti h))

lemma Good.bot_of_le (hf : F.Good) (hi : F i = ⊥) (h : i ≤ j) : F j = ⊥ :=
  bot_unique ((hf.anti h).trans hi.le)

lemma Good.plus (hf : F.Good) (hg : G.Good) : (F.plus G).Good where
  anti := fun _ _ h _ hv => ⟨hf.anti h hv.1, hg.anti h hv.2⟩
  top := by
    obtain ⟨i,hi⟩ := hf.top
    obtain ⟨j,hj⟩ := hg.top
    exact ⟨min i j, by
      simp [ModuleFlag.plus, hf.top_of_le hi (min_le_left i j), hg.top_of_le hj (min_le_right i j)]⟩
  bot := by
    obtain ⟨i,hi⟩ := hf.bot
    obtain ⟨j,hj⟩ := hg.bot
    use max i j
    simp [ModuleFlag.plus, hf.bot_of_le hi (le_max_left i j), hg.bot_of_le hj (le_max_right i j)]

section
variable [Fintype m] {M : Matrix n m R}

lemma mem_comap {v} :
    v ∈ G.comap M i ↔ M *ᵥ v ∈ G i := Iff.rfl

lemma mem_map {v} :
    v ∈ F.map M i ↔ ∃ w ∈ F i, M *ᵥ w = v := Iff.rfl

lemma map_one_mat [DecidableEq m] (F : ModuleFlag R m) : F.map 1 = F := by
  funext i
  simp [map, mulVecLin_one]

lemma comap_one [DecidableEq m] (F : ModuleFlag R m) : F.comap 1 = F := by
  funext i
  simp [comap, mulVecLin_one]

lemma map_mul_mat {p : Type} [Fintype n] (A : Matrix p n R) (M : Matrix n m R) (F : ModuleFlag R m) :
    F.map (A * M) = (F.map M).map A := by
  funext i
  simp only [map, mulVecLin_mul, Submodule.map_comp]

lemma comap_mul {p : Type} [Fintype n] (A : Matrix p n R) (M : Matrix n m R) (H : ModuleFlag R p) :
    H.comap (A * M) = (H.comap A).comap M := by
  funext i
  simp only [comap, mulVecLin_mul, Submodule.comap_comp]

lemma Good.map (hf : F.Good) (hm : Function.Surjective M.mulVec) : (F.map M).Good where
  anti := fun _ _ h => Submodule.map_mono (hf.anti h)
  top := by
    obtain ⟨i,hi⟩ := hf.top
    refine ⟨i,?_⟩
    rw [ModuleFlag.map, hi, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr hm
  bot := by
    obtain ⟨i,hi⟩ := hf.bot
    exact ⟨i, by simp [ModuleFlag.map, hi]⟩

lemma Good.comap (hg : G.Good) (hm : Function.Injective M.mulVec) : (G.comap M).Good where
  anti := fun _ _ h => Submodule.comap_mono (hg.anti h)
  top := by
    obtain ⟨i,hi⟩ := hg.top
    exact ⟨i, by simp [ModuleFlag.comap, hi]⟩
  bot := by
    obtain ⟨i,hi⟩ := hg.bot
    refine ⟨i,?_⟩
    rw [ModuleFlag.comap, hi]
    exact LinearMap.ker_eq_bot.mpr hm
end

lemma mem_jump {v} :
    v ∈ (jump j : ModuleFlag R m) i ↔ (j < i → v = 0) := by
  by_cases h : j < i <;> simp [jump, ← not_lt, h]

lemma jump_good (j : ℤ) : (jump j : ModuleFlag R m).Good where
  anti := fun _ _ h _ hv =>
    mem_jump.mpr fun hi => mem_jump.mp hv (hi.trans_le h)
  top := ⟨j, by simp [jump]⟩
  bot := ⟨j+1, by simp [jump]⟩

lemma comap_jump [Fintype m] {M : Matrix n m R}
    (h : Function.Injective M.mulVec) (j : ℤ) :
    (jump j).comap M = jump j := by
  funext i
  rw [comap, jump, jump]
  split
  · rw [Submodule.comap_top]
  · exact LinearMap.ker_eq_bot.mpr h

lemma map_jump [Fintype m] {M : Matrix n m R}
    (h : Function.Surjective M.mulVec) (j : ℤ) :
    (jump j).map M = jump j := by
  funext i
  rw [map, jump, jump]
  split
  · rw [Submodule.map_top]; exact LinearMap.range_eq_top.mpr h
  · exact Submodule.map_bot _

lemma shift_jump (d j : ℤ) : (jump j : ModuleFlag R m).shift d = jump (j + d) := by
  funext i
  simp only [shift, jump, sub_le_iff_le_add]

lemma shift_zero (F : ModuleFlag R m) : F.shift 0 = F := by
  funext i
  rw [shift, sub_zero]

lemma shift_add (F : ModuleFlag R m) (d e : ℤ) :
    F.shift (d + e) = (F.shift e).shift d := by
  funext i
  rw [shift, shift, shift, sub_sub]

end ModuleFlag

lemma latticeCoord_apply (v : n → K⟦X⟧) (j : n) :
    latticeCoord v j = (v j : K⸨X⸩) := rfl

lemma latticeCoord_injective :
    Function.Injective (latticeCoord (n := n) (K := K)) := by
  intro v w h
  funext j
  exact FaithfulSMul.algebraMap_injective K⟦X⟧ K⸨X⸩ (congrFun h j)

lemma latticeCoord_mulVec [Fintype m] (M : Matrix n m K⟦X⟧) (v) :
    latticeCoord (M *ᵥ v) = M.map (algebraMap _ _) *ᵥ latticeCoord v :=
  funext ((algebraMap K⟦X⟧ K⸨X⸩).map_mulVec M v)

open PowerSeries

lemma centerCoord_apply (v : n → K⟦X⟧) (j : n) :
    centerCoord v j = constantCoeff (v j) := by
  change coeff 0 _ = _
  simp

lemma centerCoord_mulVec [Fintype m] (M : Matrix n m K⟦X⟧) (v) :
    centerCoord (M *ᵥ v) = M.map constantCoeff *ᵥ centerCoord v := by
  funext; simp [centerCoord_apply,mulVec,dotProduct]

lemma centerCoord_C (v : n → K) : centerCoord (C ∘ v) = v := by
  funext; simp [centerCoord_apply]

lemma centerCoord_surjective :
    Function.Surjective (centerCoord (n := n) (K := K)) :=
  fun _ => ⟨_,centerCoord_C _⟩

namespace ModuleFlag

variable {F : ModuleFlag K⸨X⸩ n} {i : ℤ}

lemma mem_integral {v} :
    v ∈ F.integral i ↔ latticeCoord v ∈ F i := Iff.rfl

lemma mem_sp {v} :
    v ∈ F.sp i ↔ ∃ w, latticeCoord w ∈ F i ∧ centerCoord w = v := Iff.rfl

lemma integral_top (hi : F i = ⊤) : F.integral i = ⊤ := by
  simp [integral, hi]

lemma integral_bot (hi : F i = ⊥) : F.integral i = ⊥ := by
  rw [integral, hi]
  exact LinearMap.ker_eq_bot.mpr latticeCoord_injective

lemma sp_top (hi : F i = ⊤) : F.sp i = ⊤ := by
  rw [sp, integral_top hi, Submodule.restrictScalars_top, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr centerCoord_surjective

lemma sp_bot (hi : F i = ⊥) : F.sp i = ⊥ := by
  simp [sp, integral_bot hi]

lemma Good.integral (hf : F.Good) : F.integral.Good where
  anti := fun _ _ h _ hv => hf.anti h hv
  top := hf.top.imp fun _ h => integral_top h
  bot := hf.bot.imp fun _ h => integral_bot h

lemma Good.sp (hf : F.Good) : F.sp.Good where
  anti := fun _ _ h _ ⟨w,hw,e⟩ => ⟨w,hf.integral.anti h hw,e⟩
  top := hf.top.imp fun _ h => sp_top h
  bot := hf.bot.imp fun _ h => sp_bot h

lemma integral_jump (j : ℤ) : (jump j : ModuleFlag K⸨X⸩ n).integral = jump j := by
  funext i
  by_cases h : i ≤ j
  · exact (integral_top (ite_eq_left h)).trans (ite_eq_left h).symm
  · exact (integral_bot (ite_eq_right h)).trans (ite_eq_right h).symm

lemma sp_jump (j : ℤ) : (jump j : ModuleFlag K⸨X⸩ n).sp = jump j := by
  funext i
  by_cases h : i ≤ j
  · exact (sp_top (ite_eq_left h)).trans (ite_eq_left h).symm
  · exact (sp_bot (ite_eq_right h)).trans (ite_eq_right h).symm

end ModuleFlag

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
