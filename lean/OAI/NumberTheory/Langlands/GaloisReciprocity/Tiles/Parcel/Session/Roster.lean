module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Harmony

/-!
# Roster of candidates and panel losses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Logic.Langlands.Pulse Real Stage

namespace Session

open Analysis.Langlands


variable [Scope] [Clock] [Scene] [Site] [Receiver]
open Scene Site Receiver

/-- A roster of stations, all clear for transmission. -/
class Roster where
  Q [Tick] : Fin count → Nat.Primes
  listed : Often (∀ j, Q j ∈ cohort ∧ Q j ∉ avoid)
  inj : Often (Function.Injective (ℓ ∘ Q))

lemma roster : Nonempty Roster := by
  obtain ⟨Q,g⟩ := many_stations avoid_null
    ((between.trans credit).subpower.moderate.trans c_mod)
  exact ⟨⟨Q,g.imp fun h => h.1,g.imp fun h => h.2⟩⟩

open Roster
variable [Roster]

/-- Panel of all candidates. -/
def P [Tick] := panel D (ℓ ∘ Q)

instance [Tick] : NeZero P.count := inferInstanceAs (NeZero count)

lemma q_station (j : ∀ [Tick], Fin P.count) : Station (Q j) :=
  listed.imp fun h => (h j).1
lemma q_clear (j : ∀ [Tick], Fin P.count) : Clear (Q j) :=
  listed.imp fun h => (h j).2

lemma lengths : Often (∀ i, ε*T ≤ log (P.ℓ i).val ∧ log (P.ℓ i).val ≤ H) :=
  (listed.and sounds).imp fun ⟨l,s⟩ i => (s _ (l i).1).letters

lemma mask_low : Often (count * (ε*T) ≤ bits P.Mask) :=
  lengths.imp fun g => P.min_bits (fun i => (g i).1)

lemma mask_high : Often (bits P.Mask ≤ count * H) :=
  lengths.imp fun g => P.max_bits (fun i => (g i).2)

omit [Site] [Receiver] [Roster] in
lemma total_H : Often (count * H ≤ log N) := by pace [hH,logJ,logN,rich_cash]

lemma sized_P : Often (P.Sized F) := by
  have r : Often (H ≤ exp F) := by pace [kt,hH]
  have l : Often (log 2 < ε*T) := by pace [pos,hT]
  pulse [r,l,inj,lengths,total_H] with r l g h e
  refine sized D _ H g (fun i => ?_) (fun i => (h i).2) e r
  by_contra! z
  exact (l.trans_le (h i).1).not_ge
    (log_le_log (by exact_mod_cast (P.ℓ i).property.pos) (by exact_mod_cast z))

lemma mask_energy : Often (temp N ^ 2 * bits P.Mask ≤ 1) := by
  pulse [mask_high,total_H,temp_ac] with g h e
  exact (mul_le_mul_of_nonneg_left (g.trans h) (sq_nonneg _)).trans_eq e

lemma prize_energy : Often (∀ i, temp N ^ 2 * bits (P.Letter i) ≤ 1) := by
  have h : Often (H ≤ log N) := by pace [rich_cash,hH,logJ,logN,c_big]
  pulse [lengths,h,temp_ac] with l h e
  intro i
  rw [Panel.Letter,bits_circle]
  exact (mul_le_mul_of_nonneg_left ((l i).2.trans h) (sq_nonneg _)).trans_eq e

lemma count_mod : Moderate base (glim ↑P.count) := c_mod

lemma losses [EN.ReadingComparisonResults] :
    Often (∀ j, (∑ i, (gain * P.loss (lo j) i)^2) ≤ 1) := by
  have low : Often (4 * (K * √(F / log J) + amp * (2 * √nineCost))^2 ≤ 1) := by
    pace [amp_small,chill]
  rw [often_forall]
  intro j
  have nn : Often (0 ≤ F) := by pace [horizon]
  pulse [nn,low,world.climate,sensor,(lo_ok j).fits,sized_P] with nn l c s b p
  exact (loss_sum P c s b p nn gain J gain_temp).trans l

open scoped BigOperators

/-- Letter budget selection. -/
class Packet where
  packet [Tick] : Selection P
  word : Often (bits packet.Word ∈ Set.Icc (cash / 2) cash)
  cheap : Often (gain * (𝔼 j, packet.loss (lo j) gain) ≤ 1)

lemma buy [EN.ReadingComparisonResults] : Nonempty Packet := by
  let [Tick] := selection_nonempty P
  have enough : Often (cash * (1 + gain) ≤ count * (ε*T)) := by
    unfold count gain
    pace [rough,kb,hk,hT,pos]
  have half : Often (H ≤ cash / 2) := by pace [rich_cash,hH]
  have m : Often (0 < cash) := by pace [rich_cash]
  have h : Often (∃ s : Selection P, bits s.Word ∈ Set.Icc (cash / 2) cash ∧
      gain * (𝔼 j, s.loss (lo j) gain) ≤ 1) := by
    pulse [enough,half,m,lengths,mask_low,losses] with g h m l b d
    exact P.selection lo gain cash gain m (by positivity) (fun i => (l i).2.trans h) (g.trans b) d
  obtain ⟨s,g⟩ := h.choose
  exact ⟨⟨s,g.imp fun h => h.1,g.imp fun h => h.2⟩⟩

end Session

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
