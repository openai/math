module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Parcel.Balance
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Levy

/-!
# Drift and upward surplus per token
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme

open Finset

variable {t : Token} {A : Tokens}

section

variable (S : Scheme) (d : Draft) (dry : t.Dry)
include dry

lemma net_dry (c) : S.net d {t} c = scale d * t.pay.width c := by
  simp [net,base_one,dust_one,paid_dry _ _ dry,grains_dry _ _ dry,breadth,Badges.width]

lemma tab_dry (gross) : S.cost d gross {t} = S.tab d gross t := by
  simp only [cost,base_one,dust_one,paid_dry _ _ dry,grains_dry _ _ dry,size,
    sum_singleton,Token.pay_q,sum_empty,add_zero,tab]
  split
  · exact (dry _ ‹_›).elim
  · rfl

omit dry in
lemma dry_cap : t.pay.q ≤ mesh t.addr.n + thin t.addr.n := by
  rw [Token.pay_q,Token.fee₀]
  split
  · exact le_add_of_nonneg_right (thin_pos _).le
  · exact le_add_of_nonneg_left (mesh_pos _).le

end

structure Clear (S : Scheme) (d : Draft) (T : Tray) (A : Tokens) : Prop where
  legible : S.Legible d T
  sub : A ⊆ T.kit.tokens
  bright : S.Bright A

namespace Clear

variable {S : Scheme} {d : Draft} {T : Tray} (g : S.Clear d T A)
include g

lemma either (m : t ∈ A) : t.Dry ∨
    ∃ F, S.Parcel d T t F ∧ S.lights t := by
  by_cases p : t.Dry
  · left; exact p
  right
  have l := (g.bright _ m).resolve_right p
  rw [Token.Dry] at p
  push Not at p
  obtain ⟨_,e⟩ := p
  exact ⟨_,⟨g.legible,g.sub m,e⟩,l⟩

lemma tabulate (gross) : S.cost d gross A = ∑ t ∈ A, S.tab d gross t := by
  rw [cost_sum]
  refine sum_congr rfl fun _ m => ?_
  rcases g.either m with h|⟨_,p,l⟩
  · exact tab_dry _ _ h _
  · exact p.tabulate l gross

lemma lower (m : t ∈ A) (c) {a : ℝ}
    (lo : 1 ≤ a) (hi : a ≤ scale d) :
    0 ≤ S.net d {t} c - a * t.width c := by
  rcases g.either m with h|⟨_,p,l⟩
  · rw [net_dry _ _ h]
    have w : 0 ≤ (t.width c : ℝ) := Rat.cast_nonneg.mpr (h.nonneg c)
    exact sub_nonneg.mpr (mul_le_mul hi (Rat.cast_le.mpr (h.lower c)) w (scale_pos _).le)
  · rw [p.net l,p.nominal]
    split <;> linarith

lemma upper (m : t ∈ A) (c) {ε} (f : Frugal d T ε) :
    S.net d {t} c - scale d * t.width c ≤ levy d T ε t + scale d * thin t.addr.n := by
  rcases g.either m with h|⟨_,p,l⟩
  · rw [net_dry _ _ h]
    refine le_add_of_nonneg_of_le (f.pos_levy).le ?_
    rw [← mul_sub]
    refine mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr ?_) (scale_pos _).le
    exact_mod_cast h.upper c
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (scale_pos _).le
      (Rat.cast_nonneg.mpr (thin_pos _).le))
    refine le_trans ?_ (f.lit p.kind l)
    rw [p.net l,p.nominal]
    split <;> linarith [one_scale d]

end Clear
end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
