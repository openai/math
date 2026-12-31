module

public import OAI.NumberTheory.Langlands.SignFlip
public import OAI.NumberTheory.Langlands.IsoA.MapFlag
public import OAI.NumberTheory.Langlands.Normalized
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.Score.NormalizedLaw
import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.Concavity

/-!
# Splitting near a sign-invariant flag

For SP §7.1. Average over sign masks, using CAT midpoints.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace bipro

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {S : Type*} [Finite S] {X : S → C} (F : Score (Sb (bipro X)))

theorem score_signFlip_iff (h : S → Bool) :
    (signFlip X h).score F = F ↔
      ∀ t, (signFlip X h).hom.Sends (F.ge t) (F.ge t) := by
  simp_rw [Mor.sends_iff_push]
  change _ ↔ (signFlip X h).score F ≤ F
  refine ⟨Eq.le, fun hle => le_antisymm hle ?_⟩
  nth_rw 1 [← (signFlip X h).symm_score_score F, signFlip_symm]
  intro t
  exact (signFlip X h).sub.monotone (hle t)

private theorem score_xor (g h : S → Bool) :
    (signFlip X h).score ((signFlip X g).score F) =
      (signFlip X (fun s => xor (g s) (h s))).score F := by
  rw [signFlip_xor, IsoA.trans_score]


private theorem nd2_mid {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {A B D : Score L} (a : A.L2) (b : B.L2) (d : D.L2)
    {r : ℝ} (ha : D.nd2 A ≤ r) (hb : D.nd2 B ≤ r) :
    D.nd2 (A.scale 2⁻¹ + B.scale 2⁻¹) ≤ r := by
  rw [Score.nd2_comm] at ha hb ⊢
  have hr := (Score.nd2_nonneg _ _).trans ha
  refine le_of_sq_le_sq ?_ hr
  calc
    _ ≤ 2⁻¹ * A.nd2 D ^ 2 + 2⁻¹ * B.nd2 D ^ 2 := by
      have i := Score.d2_sq_combo_le a b d (a:=2⁻¹) (b:=2⁻¹) (by norm_num) (by norm_num)
        (by norm_num)
      rw [Score.nd2_sq_eq, Score.nd2_sq_eq, Score.nd2_sq_eq,
        ← mul_div_assoc, ← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right (i.trans (sub_le_self _ (by positivity))) (rk_nonneg _)
    _ ≤ _ := by
      linarith [pow_le_pow_left₀ (Score.nd2_nonneg _ _) ha 2,
        pow_le_pow_left₀ (Score.nd2_nonneg _ _) hb 2]

private theorem sl2 {G : Score (Sb (bipro X))} (a : G.L2) (g : S → Bool) :
    ((signFlip X g).score G).L2 :=
  a.mapScore _

private theorem score_mid (G : Score (Sb (bipro X))) (g : S → Bool) :
    (signFlip X g).score (F.scale 2⁻¹ + G.scale 2⁻¹) =
      ((signFlip X g).score F).scale 2⁻¹ + ((signFlip X g).score G).scale 2⁻¹ := by
  simp [IsoA.score]

variable {δ : ℝ} (H : Set (S → Bool)) (hd : 0 ≤ δ) (hf : F.L2)
  (hxor : ∀ g ∈ H, ∀ h ∈ H, (fun s => xor (g s) (h s)) ∈ H)
  (hnear : ∀ g ∈ H, F.nd2 ((signFlip X g).score F) ≤ δ)

include hd hf hxor hnear

private theorem avg (T : Finset (S → Bool)) (hT : (T : Set (S → Bool)) ⊆ H) :
    ∃ G : Score (Sb (bipro X)), G.L2 ∧ F.nd2 G ≤ δ ∧
      (∀ g ∈ T, (signFlip X g).score G = G) ∧
      ∀ g ∈ H, F.nd2 ((signFlip X g).score G) ≤ δ := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨F, hf, by rwa [Score.nd2_self], by simp, hnear⟩
  | @insert k T _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hT
    obtain ⟨G, l, d, i, n⟩ := ih hT.2
    refine ⟨G.scale 2⁻¹ + ((signFlip X k).score G).scale 2⁻¹,
      (l.scale' _).add' ((sl2 l _).scale' _), nd2_mid l (sl2 l _) hf d (n k hT.1), ?_, ?_⟩
    · intro g hg
      rw [score_mid]
      rcases Finset.mem_insert.mp hg with rfl | hg
      · have e := (signFlip X g).symm_score_score G
        rw [signFlip_symm] at e
        rw [e, add_comm]
      · have e : (fun s => xor (k s) (g s)) = (fun s => xor (g s) (k s)) :=
          funext fun _ => Bool.xor_comm ..
        rw [score_xor, e, ← score_xor, i g hg]
    · intro g hg
      rw [score_mid, score_xor]
      exact nd2_mid (sl2 l _) (sl2 l _) hf (n _ hg) (n _ (hxor k hT.1 _ hg))

variable [QLinear C]

/-- A small orbit under xor-generated masks gives a nearby flag
invariant under all signs determined by the masks. -/
theorem exists_split :
    ∃ G : Score (Sb (bipro X)), G.L2 ∧ F.nd2 G ≤ δ ∧
      ∀ h : S → Bool, (∀ s t, (∀ g ∈ H, g s = g t) → h s = h t) →
        (signFlip X h).score G = G := by
  let := Fintype.ofFinite H
  obtain ⟨G,l,d,i,_⟩ := avg F H hd hf hxor hnear H.toFinset (by simp)
  refine ⟨G,l,d, fun h hdet => (score_signFlip_iff _ _).mpr fun t => ?_⟩
  apply signFlip_sends H _ h hdet
  intro g hg
  exact (score_signFlip_iff _ _).mp (i g (Set.mem_toFinset.mpr hg)) t

end OAI.NumberTheory.Langlands.bipro
