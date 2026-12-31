module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Drift
public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Rates

/-!
# Cumulative drift
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme

open Finset

variable {t : Token} {A : Tokens}

structure Stable (d : Draft) (T : Tray) (ε : ℝ) : Prop where
  pos : 0 < ε
  frugal : Frugal d T (ε/2)
  high : scale d ≤ 2
  slack : (T.kit.tokens.slack : ℝ) ≤ ε/4

variable {S : Scheme}

open Filter

namespace Choir

variable {I : Type} {U : UFrame I} {D : Deck U} {τ : Tempo U} (v : S.Choir D τ)
include v

lemma stable {ε} (e : 0 < ε) :
    ∀ᶠ i in U.f, Stable (τ.design.seq i) (D.tray i) ε := by
  filter_upwards [v.ae_frugal (half_pos e), v.ae_two,
    v.valid.slack.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))]
    with i l h a
  exact ⟨e,l,h,a.le⟩

end Choir

variable {d : Draft} {T : Tray} {ε : ℝ}

lemma Stable.stretch (s : Stable d T ε) : 1 < scale d ∧ scale d ≤ 1 + min ε 1 :=
  ⟨one_scale _,by
    have p := s.pos
    have lo := s.frugal.low
    rw [← sub_le_iff_le_add']
    exact le_min (by linarith) (by linarith [s.high])⟩

lemma sum_differences (a : ℝ) (c) :
    S.net d A c - a * A.width c =
      ∑ t ∈ A, (S.net d {t} c - a * t.width c) := by
  rw [net_sum,Tokens.width,Rat.cast_sum,mul_sum,sum_sub_distrib]

namespace Clear

variable (g : S.Clear d T A)
include g

lemma floor (c) {a : ℝ}
    (lo : 1 ≤ a) (hi : a ≤ scale d) :
    a * A.width c ≤ S.net d A c := by
  rw [← sub_nonneg,sum_differences]
  exact sum_nonneg fun _ m => g.lower m c lo hi

lemma total (s : Stable d T ε) (c) :
    scale d * A.width c ≤ S.net d A c ∧ S.net d A c ≤ scale d * A.width c + ε := by
  refine ⟨g.floor c (one_scale _).le le_rfl, ?_⟩
  rw [← sub_le_iff_le_add',sum_differences]
  refine (sum_le_sum (fun _ m => g.upper m c s.frugal)).trans ?_
  rw [sum_add_distrib,← mul_sum,← Rat.cast_sum,← Tokens.slack]
  have z := s.frugal.total g.sub
  have a := (Rat.cast_le.mpr (Tokens.slack_mono g.sub)).trans s.slack
  linarith [mul_le_mul s.high a (Rat.cast_nonneg.mpr (Tokens.slack_nonneg _)) (by norm_num)]

lemma surplus (m : t ∈ A) {F} (e : t.kind = .dust F) {c} (k : c ∈ F) :
    scale d * A.width c + (scale d - 1) ≤ S.net d A c := by
  have p : S.Parcel d T t F := ⟨g.legible,g.sub m,e⟩
  have l := (g.bright t m).resolve_right (fun h => h _ e)
  rw [← le_sub_iff_add_le',sum_differences]
  refine le_trans ?_
    (single_le_sum (fun _ n => g.lower n c (one_scale d).le le_rfl) m)
  rw [p.net l,p.nominal,ite_eq_left k]
  linarith

end Clear
end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
