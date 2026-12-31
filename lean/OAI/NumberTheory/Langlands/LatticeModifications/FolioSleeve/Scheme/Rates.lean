module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Currency
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Coverage
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Calendar

import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Pace

/-!
# Rates after inventory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme

open Finset Vacuum
open Easel (dials)

variable {S : Scheme} {A : Tokens}
open Filter

def share (A : Tokens) (ε : ℝ) : ℝ := ε / (A.card+1)

lemma share_pos {ε} (p : 0 < ε) (A : Tokens) : 0 < share A ε :=
  div_pos p (by positivity)

lemma sum_share {ε} (p : 0 < ε) {B : Tokens} (a : A ⊆ B) :
    ∑ _ ∈ A, share B ε ≤ ε := by
  rw [sum_const,nsmul_eq_mul,share,mul_div_assoc',div_le_iff₀ (by positivity),mul_comm ε]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card a)).trans
    (le_add_of_nonneg_right zero_le_one)) p.le

lemma coin_le (d) : coin d ≤ crumb d 1 := Easel.z_le d

lemma buffer_more (d : Draft) : float d.n + β d 1 ≤ scale d - 1 := by
  rw [le_sub_iff_add_le',scale,β]
  exact_mod_cast amp_lo (dials d)

lemma buffer (d) : β d 1 ≤ scale d - 1 :=
  le_trans (le_add_of_nonneg_left (Rat.cast_nonneg.mpr (float_pos d.n).le)) (buffer_more _)

namespace Choir

variable {I : Type} {U : UFrame I} {D : Deck U} {τ : Tempo U} (v : S.Choir D τ)
include v

private lemma stock (i) : (D.tray i).kit.tokens = Easel.lots D (τ.design.seq i).n := by
  simp only [Tray.kit,Deck.tray,image_biUnion]
  refine biUnion_congr rfl ?_
  intro p k
  rw [← v.tempo _ k]; rfl

lemma ae_beta (k) (f : ℕ → Tokens → ℝ) (p : ∀ n X, 0 < f n X) :
    ∀ᶠ i in U.f, β (τ.design.seq i) k ≤ f (τ.design.seq i).n (D.tray i).kit.tokens := by
  have h := diagonal v.valid_tempo.design k (fun n _ b _ => b ≤ f n (Easel.lots D n))
    (fun _ _ => ⟨_,p _ _,fun _ _ z => ⟨1,one_pos,fun _ _ => z⟩⟩)
  filter_upwards [h] with i e
  rwa [v.stock]

lemma ae_crumb (k) (f : ℕ → Tokens → ℝ → ℝ) (p : ∀ n X b, 0 < b → 0 < f n X b) :
    ∀ᶠ i in U.f, crumb (τ.design.seq i) k ≤
      f (τ.design.seq i).n (D.tray i).kit.tokens (β (τ.design.seq i) k) := by
  have h := diagonal v.valid_tempo.design k (fun n _ b g => g ≤ f n (Easel.lots D n) b)
    (fun _ _ => ⟨1,one_pos,fun _ z _ => ⟨_,p _ _ _ z,fun _ l => l⟩⟩)
  filter_upwards [h] with i e
  rwa [v.stock]

lemma ae_scale :
    ∀ᶠ i in U.f, scale (τ.design.seq i) - 1 ≤ 2 * float (τ.design.seq i).n := by
  have a (d) : scale d - 1 ≤ float d.n + β d 1 + denom d.n * coin d := by
    rw [sub_le_iff_le_add',← add_assoc,scale,β,coin]
    exact_mod_cast amp_hi (dials d)
  filter_upwards [v.ae_beta 1 (fun n _ => (float n : ℝ) / 2)
      (fun _ _ => half_pos (Rat.cast_pos.mpr (float_pos _))),
    v.ae_crumb 1 (fun n _ b => b / denom n)
      (fun n _ _ h => div_pos h (Nat.cast_pos.mpr (denom_pos n)))]
    with i x y
  have z := (coin_le _).trans y
  rw [le_div_iff₀' (Nat.cast_pos.mpr (denom_pos _))] at z
  exact (a _).trans (by linarith)

end Choir
end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
