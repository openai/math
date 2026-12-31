module

public import OAI.NumberTheory.Langlands.PlacesFrobenius
public import OAI.NumberTheory.Langlands.GField.Restrict

/-!
# Unramified compositum of located Galois fields
-/

public section
namespace OAI.NumberTheory.Langlands
open _root_.NumberField

variable {F E : GField} {v : FinPlace ℚ}

lemma GField.res_mem_inertia (h : F ≤ E) {w : FinPlace E} {σ : E.G}
    (hs : σ ∈ w.inertia ℚ) :
    res h σ ∈ (w.restrict (incl h)).inertia ℚ := by
  intro x
  change res h σ • x - x ∈ (w.restrict (incl h)).asIdeal
  rw [w.mem_restrict, map_sub]
  have : RingOfIntegers.mapRingHom (incl h) (res h σ • x) =
      σ • RingOfIntegers.mapRingHom (incl h) x :=
    RingOfIntegers.ext (incl_res h σ x)
  rw [this]
  apply hs

lemma FinPlace.Unram.sup (h : v.Unram F) (h' : v.Unram E) :
    v.Unram ↥(F ⊔ E) := by
  let K := F ⊔ E
  intro w hw
  rw [← w.card_inertia ℚ, Subgroup.card_eq_one]
  refine le_bot_iff.mp fun σ hs => ?_
  obtain ⟨σ, rfl⟩ := K.surjective_proj σ
  have help (A : GField) (hle : A ≤ K) (hu : v.Unram A) : σ ∈ A.U := by
    have e := GField.res_mem_inertia hle hs
    have hr : (w.restrict (GField.incl hle)).restrict (algebraMap ℚ A) = v := by
      rw [← FinPlace.restrict_comp]
      exact (congrArg w.restrict (Subsingleton.elim _ _)).trans hw
    rwa [GField.res_proj, (FinPlace.unram_iff_inertia hr).mp hu, Subgroup.mem_bot,
      GField.proj_eq_one] at e
  rw [Subgroup.mem_bot, GField.proj_eq_one]
  unfold K
  rw [GField.toLField_sup, LField.U_sup]
  exact ⟨help F le_sup_left h, help E le_sup_right h'⟩

end OAI.NumberTheory.Langlands
