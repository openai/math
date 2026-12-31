module

public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.Film

/-!
# An extra margin makes film slopes automatically bounded
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Depths

section

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]

lemma rate_lower_raw {X : C} (x : Sb X) {t} (ht : 0 ≤ t) :
    rate ((tau t _).push x) ≤ (len C).profile x.obj t := by
  let a := (tau t x.obj).range
  have e : (tau t _).push x = x.incl.push a := by
    unfold a
    rw [← Mor.range_seq, tau_nat, Mor.range_seq, Sb.range_incl]
  rw [e]
  refine (rate_push ..).trans ?_
  rw [rate, show a = _ from tau_range t _, (len C).profile_D _ ht le_rfl, add_zero]

end

namespace Aerial

open Filter

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}]
  {L : I → Ac.{0}} [∀ i, Abel (L i)] [∀ i, TauDepth (L i)]
  [∀ i, Measured (L i)]
  {X : Aerial L} {v : Viewport U}
  {h r : ℝ} {a : X.Pic v}

lemma Gloss.kill (ha : X.Gloss v h r a) : Lowers.lower h a = ⊥ := by
  obtain ⟨x, e, hx⟩ := ha
  refine (e.lower h).eq (X.sound v).shows_bot ?_
  filter_upwards [hx] with i hi
  change (tau _ _).push (x i) = ⊥
  apply le_bot_iff.mp
  rw [Mor.push_le_iff, Mor.pull_bot, tau_ker]
  exact killed_cut_iff.mp hi.killed

lemma Film.kill (ha : X.Film v h a) : Lowers.lower h a = ⊥ := by
  obtain ⟨_, hh⟩ := ha
  exact hh.kill

variable [∀ i, LocalCore (L i)]

lemma Gloss.clip {s} (ha : X.Gloss v h r a) (hs : Lowers.lower s a = ⊥) :
    X.Gloss v s r a := by
  obtain ⟨_, e, hx⟩ := ha
  have f : a.film s = a := le_antisymm (Snapshot.le_film.mp le_rfl).1
    (Snapshot.le_film.mpr ⟨le_rfl, hs⟩)
  have e' := e.film s
  rw [f] at e'
  refine ⟨_, e', ?_⟩
  filter_upwards [hx] with i hi
  exact ⟨killed_cut_iff.mpr (inf_le_right.trans (tau_ker ..).le),
    (rate_le inf_le_left).trans hi.le⟩

lemma Film.clip {s} (ha : X.Film v h a) (hs : Lowers.lower s a = ⊥) :
    X.Film v s a := by
  obtain ⟨_, hh⟩ := ha
  exact (hh.clip hs).film

lemma gloss_margin {t} (ht : 0 < t) (hs : lower h (lower t a) = ⊥)
    (hr : rk a < r * t) :
    X.Gloss v h r (lower t a) := by
  obtain ⟨x, e⟩ := (X.sound v).exists_shows a
  have f : (lower t a).film h = lower t a := le_antisymm (Snapshot.le_film.mp le_rfl).1
    (Snapshot.le_film.mpr ⟨le_rfl, hs⟩)
  have e' := (e.lower t).film h
  rw [f] at e'
  refine ⟨_, e', ?_⟩
  filter_upwards [e.tendsto.eventually (ge_mem_nhds hr)] with i hi
  have τ := mul_pos (v.width_pos i) ht
  change rk (x i) / (v.width i * X.unit i) ≤ _ at hi
  rw [div_le_iff₀ (mul_pos (v.width_pos i) (X.unit_pos i))] at hi
  refine ⟨killed_cut_iff.mpr (inf_le_right.trans (tau_ker ..).le),
    (rate_le inf_le_left).trans ((rate_lower_raw _ τ.le).trans
      (le_of_mul_le_mul_right ?_ τ))⟩
  refine ((len (L i)).profile_mul_le_h _ τ.le).trans
    (((len (L i)).h_le ..).trans (hi.trans_eq ?_))
  ring

lemma film_margin {t} (ht : 0 < t) (hs : lower h (lower t a) = ⊥) :
    X.Film v h (lower t a) :=
  (gloss_margin (r := rk a / t + 1) ht hs ((div_lt_iff₀ ht).mp (lt_add_one _))).film

end Aerial

end OAI.NumberTheory.Langlands.LatticeModifications
