module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Packet
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Levy

/-!
# Fee-solvency per group
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme

open Finset Vacuum

variable {S : Scheme} {d : Draft} {T : Tray} {t : Token} {F : Face}

def cap (X : Tokens) : ℝ := 2 * X.card + 1

def room (R : ℝ) (X : Tokens) : ℝ := R + cap X

lemma room_pos {R} (p : 0 < R) (X) : 0 < room R X := by unfold room cap; positivity

structure Solvent (S : Scheme) (d : Draft) (T : Tray) (ε ξ P : ℝ) (M : Tune)
    (t : Token) : Prop where
  foot : (S.stroke d t).foot ≤ 1
  small : S.premium d t ≤ levy d T ξ t
  pays : ∃ δ, 0 < δ ∧ δ ≤ S.premium d t ∧ (S.stroke d t).bite ≤ min P (M.grain P ε δ)

lemma Solvent.pos {ε ξ P M} (h : S.Solvent d T ε ξ P M t) : 0 < S.premium d t := by
  obtain ⟨_,p,q,_⟩ := h.pays
  exact p.trans_le q

private def Limit (d : Draft) (f : ℕ+) (M : Tune) (P ε : ℝ) (k : ℕ) : Prop :=
  f * crumb d k ≤ min P (M.grain P ε (β d k / 2))

private lemma solvent {M P ε ξ} (p : t.kind = .dust F)
    (two : scale d ≤ 2)
    (x : Frugal d T ξ)
    (y : β d F.card ≤ share T.kit.tokens (ξ/2))
    (a : Limit d (S.fan t.slot) M P ε 1)
    (b : Limit d 1 M P ε F.card) :
    S.Solvent d T ε ξ P M t := by
  by_cases u : ¬ S.lights t
  · have h := S.shade d p u
    refine ⟨by rw [h.paid]; exact β_le ..,?_,
      β d F.card / 2,half_pos (β_pos ..),?_,by simpa [Limit,h.bite] using b⟩
    · refine le_trans ?_ share_le_levy
      simpa [premium,h.paid,h.debt] using y
    · simpa [premium,h.paid,h.debt] using half_le_self (β_pos d F.card).le
  · rw [not_not] at u
    have h := S.shine d p u
    have r := one_scale d
    have sp := scale_pos d
    have eq : scale d * S.premium d t = scale d - 1 := by
      rw [premium,add_sub_assoc,mul_add,h.net]
      ring
    refine ⟨?_,?_,β d 1 / 2,half_pos (β_pos ..),?_,?_⟩
    · rw [← mul_le_mul_iff_right₀ sp,h.paid,mul_one]
      exact r.le
    · refine le_trans ?_ (x.lit p u)
      rw [← mul_le_mul_iff_right₀ sp,eq]
      exact le_mul_of_one_le_left (by linarith) r.le
    · rw [← mul_le_mul_iff_right₀ sp,eq]
      linarith [mul_le_mul_of_nonneg_right two (β_pos d 1).le,buffer d]
    · refine le_trans ?_ a
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (coin_le d) (by positivity))
      rw [← h.bite]
      exact le_mul_of_one_le_left (Stroke.bite_pos (S.valid ..)).le r.le

def Solvency (S : Scheme) (d : Draft) (T : Tray) (R ε ξ : ℝ) (M : Tune) : Prop :=
  ∀ s ∈ S.shape.slots, ∀ t : Token, t.slot = s → t.kind = .dust (S.tint s) →
    S.Solvent d T ε ξ (room R T.kit.tokens) M t

namespace Choir
open Filter

variable {I : Type} {U : UFrame I} {D : Deck U} {τ : Tempo U} (v : S.Choir D τ)
include v

lemma solvency (M : Tune) {R ε ξ} (r : 0 < R) (e : 0 < ε) (x : 0 < ξ) :
    ∀ᶠ i in U.f, S.Solvency (τ.design.seq i) (D.tray i) R ε ξ M := by
  have lim (f : ℕ+) (k) : ∀ᶠ i in U.f,
      Limit (τ.design.seq i) f M (room R (D.tray i).kit.tokens) ε k := by
    filter_upwards [v.ae_crumb k
      (fun _ X b => min (room R X) (M.grain (room R X) ε (b/2)) / f)
      (fun _ _ _ p => div_pos (lt_min (room_pos r _)
        (M.pos _ _ _ (room_pos r _) e (half_pos p)).1) (by positivity))] with i z
    exact (le_div_iff₀' (by positivity)).mp z
  refine (eventually_all_finset _).mpr fun s _ => ?_
  filter_upwards [v.ae_two,v.ae_frugal x,
    v.ae_beta (S.tint s).card (fun _ X => share X (ξ/2))
      (fun _ => share_pos (half_pos x)),lim (S.fan s) 1,lim 1 (S.tint s).card]
    with i two x y a b _ eq p
  exact solvent p two x y (by rwa [eq]) b

end Choir
end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
