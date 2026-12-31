module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Totals

/-!
# Dust-error rates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme

open Finset Vacuum Filter

abbrev budget (n : ℕ) : ℝ := (n:ℝ)^2 + 1

structure Fine (S : Scheme) (d : Draft) (T : Tray) (ε : ℝ) : Prop where
  piece : budget d.n * (coin d / 4) ≤ ε
  size : ∀ s ∈ S.shape.slots, budget d.n * ((S.tint s).card * (S.fan s * coin d)) ≤ ε
  risk : ∀ s ∈ S.shape.slots, 2 * (S.fan s : ℝ)^2 * coin d ≤
    share T.kit.tokens (ε * (β d 1)^2)

variable {S : Scheme}

namespace Choir

variable {I : Type} {U : UFrame I} {D : Deck U} {τ : Tempo U} (v : S.Choir D τ)
include v

private lemma size_small (q : ℝ) (h : 0 ≤ q) {ε} (e : 0 < ε) :
    ∀ᶠ i in U.f, let d := τ.design.seq i; budget d.n * (q * coin d) ≤ ε := by
  filter_upwards [v.ae_crumb 1 (fun n _ _ => ε / (budget n * (q+1)))
    (fun _ _ _ _ => div_pos e (by unfold budget; positivity))] with i z
  intro d
  rw [← mul_assoc]
  have b : 0 < budget d.n := by unfold budget; positivity
  refine le_trans ?_ ((le_div_iff₀' (by positivity)).mp ((coin_le d).trans z))
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) b.le) (coin_pos _).le

lemma fine {ε} (e : 0 < ε) :
    ∀ᶠ i in U.f, S.Fine (τ.design.seq i) (D.tray i) ε := by
  filter_upwards [v.size_small (1/4) (by norm_num) e,
    (eventually_all_finset S.shape.slots).mpr (fun s _ =>
      v.size_small ((S.tint s).card * (S.fan s : ℝ)) (by positivity) e),
    (eventually_all_finset S.shape.slots).mpr (fun s _ =>
      v.ae_crumb 1 (fun _ X b => share X (ε * b^2) / (2 * (S.fan s : ℝ)^2))
        (fun _ _ _ h => div_pos (share_pos (by positivity) _) (by positivity)))]
    with i x y z
  exact ⟨by simpa only [one_div, inv_mul_eq_div] using x,
    fun _ m => by rw [← mul_assoc _ (S.fan _ : ℝ)]; exact y _ m,
    fun _ m => (le_div_iff₀' (by positivity)).mp ((coin_le _).trans (z _ m))⟩

end Choir

variable {d : Draft} {T : Tray} {t : Token} {F : Face} {A : Tokens} {ε : ℝ}

lemma Parcel.slot (p : S.Parcel d T t F) : t.slot ∈ S.shape.slots := by
  obtain ⟨c,k⟩ := band_nonempty (S.stroke d t).token
  rw [p.face,p.shape] at k
  obtain ⟨m,e⟩ := Face.onSlots_singleton.mp k
  rw [← e]
  exact mem_image_of_mem _ m

lemma Clear.rms (g : S.Clear d T A) (e : 0 < ε) (f : S.Fine d T ε) (c) :
    S.variance d A c ≤ ε * (scale d - 1)^2 := by
  rw [variance_sum]
  have b := β_pos d 1
  have eb := mul_pos e (pow_pos b 2)
  calc
    _ ≤ ∑ _ ∈ A, share T.kit.tokens (ε * (β d 1)^2) := by
      refine sum_le_sum fun _ m => ?_
      rcases g.either m with h|⟨_,p,l⟩
      · rw [variance,dust_one,grains_dry _ _ h,sum_empty]
        exact (share_pos eb _).le
      · rw [p.variance l]
        split
        · exact f.risk _ p.slot
        · exact (share_pos eb _).le
    _ ≤ _ := (sum_share eb g.sub).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ b.le (buffer _) _) e.le)

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
