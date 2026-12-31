module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.River
public import OAI.NumberTheory.Langlands.LatticeModifications.ZPay.Join
import OAI.NumberTheory.Langlands.DepthCuts

/-!
# Supremum earnings at maximum prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ZPay

open scoped Ac

open Emolument Filter Supply PressureRoots

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {I : Type} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {Z : Finset ℕ} {b : Bank}

lemma bank_mono (t : Terrain l y) (w : Sigils) :
    Monotone (bank (Z := Z) b t w) := by
  intro n m le x hx
  refine ⟨hx.1.mono (by exact Finset.Subset.refl _) le, ?_⟩
  have hd : ((m:ℝ)+1)⁻¹ ≤ ((n:ℝ)+1)⁻¹ := by gcongr
  cases b with
  | double => exact fun z i => (hx.2 z i).mono hd le
  | facing _ => exact fun z => (hx.2 z).mono hd le
  | joint =>
    intro z
    obtain ⟨i,hi⟩ := hx.2 z
    exact ⟨i,hi.mono hd le⟩

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

variable {U : UFrame I} {D : Vox R p C} {T : I → Terrain l y}
  {q : Gears} {w : I → Sigils} {Ω : I → ℝ}
  {f g h : ∀ i, (T i).venue.Pose Z → ℝ}

lemma bank_consolidated : Consolidated (bankBids b U D T q w Ω f) := by
  change ∀ n m : ℕ, _
  intro n m
  exact ⟨(max n m : ℕ), Eventually.of_forall fun i => Set.union_subset
    (bank_mono _ _ (le_max_left ..)) (bank_mono _ _ (le_max_right ..))⟩

theorem envelope_max {A B}
    (ha : (bankBids b U D T q w Ω f).Envelope A)
    (hb : (bankBids b U D T q w Ω g).Envelope B)
    (hh : ∀ᶠ i in U.f, ∀ x, h i x = max (f i x) (g i x)) :
    (bankBids b U D T q w Ω h).Envelope (fun i => A i ⊔ B i) := by
  refine consolidated_join (bankBids b U D T q w Ω h) bank_consolidated
    (f := (bankBids b U D T q w Ω f).offer)
    (g := (bankBids b U D T q w Ω g).offer)
    (h := (bankBids b U D T q w Ω h).offer) ha hb ?_
  filter_upwards [hh] with i hi x
  have mono : Monotone (bid D (T i) (w i) (Ω i) x) :=
    fun _ _ le => inf_le_inf le_rfl (Depths.K_mono le _)
  change bid _ _ _ _ _ (h i x) = bid _ _ _ _ _ (f i x) ⊔ bid _ _ _ _ _ (g i x)
  erw [hi]
  rcases le_total (f i x) (g i x) with le|le
  · rw [max_eq_right le, sup_eq_right.mpr (mono le)]
  · rw [max_eq_left le, sup_eq_left.mpr (mono le)]

theorem envelope_sup {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (fees : ι → ∀ i, (T i).venue.Pose Z → ℝ)
    (A : ι → ∀ i, Sb (win (Ω i) (D.parcel S (w i))))
    (ha : ∀ j ∈ s, (bankBids b U D T q w Ω (fees j)).Envelope (A j)) :
    (bankBids b U D T q w Ω (fun i x => s.sup' hs (fun j => fees j i x))).Envelope
      (fun i => s.sup (fun j => A j i)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j =>
    simpa only [Finset.sup'_singleton, Finset.sup_singleton]
      using ha j (Finset.mem_singleton_self j)
  | cons j s _ hs ih =>
    simp_rw [Finset.sup_cons]
    refine envelope_max (ha j (Finset.mem_cons_self ..))
      (ih fun j hj => ha j (Finset.mem_cons.mpr (.inr hj))) ?_
    exact Eventually.of_forall fun i x => Finset.sup'_cons hs _

lemma envelope_zero :
    (bankBids (Z := Z) b U D T q w Ω (fun _ _ => 0)).Envelope (fun _ => ⊥) where
  covers s _ := by
    apply Emolument.Micro.Below.of_le
    refine Eventually.of_forall fun i => Finset.sup_le fun x _ => ?_
    change bid _ _ _ _ _ 0 ≤ ⊥
    simp [bid, Depths.K_zero]
  approaches ε hε := by
    refine ⟨fun _ => ∅,⟨(0 : ℕ),0,Eventually.of_forall fun i => by simp⟩, ?_⟩
    exact Emolument.Micro.Below.of_le (Eventually.of_forall fun _ => bot_le) _ hε

theorem envelope_ciSup {ι : Type*} [Fintype ι]
    (fees : ι → ∀ i, (T i).venue.Pose Z → ℝ)
    (A : ι → ∀ i, Sb (win (Ω i) (D.parcel S (w i))))
    (ha : ∀ j, (bankBids b U D T q w Ω (fees j)).Envelope (A j)) :
    (bankBids b U D T q w Ω (fun i x => ⨆ j, fees j i x)).Envelope
      (fun i => Finset.univ.sup (fun j => A j i)) := by
  rcases isEmpty_or_nonempty ι with he|he
  · simp only [Real.iSup_of_isEmpty, Finset.univ_eq_empty, Finset.sup_empty]
    exact envelope_zero
  · simpa only [Finset.sup'_univ_eq_ciSup] using
      envelope_sup Finset.univ_nonempty fees A (fun j _ => ha j)

end OAI.NumberTheory.Langlands.LatticeModifications.ZPay
