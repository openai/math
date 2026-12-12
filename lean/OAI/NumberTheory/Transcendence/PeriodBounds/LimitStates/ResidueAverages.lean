module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Averaging
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.IntervalPreservation

/-!
# Averaging commutes with residue on retained intervals
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

open Filter Set
open scoped Alphabet unitInterval

variable [Digit] {ι : Type*} {B : Batch ι}

open OAI.NumberTheory.Transcendence.Schanuel.Circuit

variable [Arena.Facts] {S : ι → Type*} {G : AverageRule B S}
variable {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable {Q : ι → Type} [∀ i, AddCommGroup (Q i)] [∀ i, Alphabet (Q i)]
variable {K : ι → Type} [∀ i, AddCommGroup (K i)] [∀ i, Alphabet (K i)]
variable {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

namespace AverageRule.Good

variable {a : (∀ i, S i) → Obj B X} {x : Family B S X}
variable {e : ∀ i, X i ≃ Q i × K i}

theorem gradeQ (hx : G.Good x a) (he : Tile e) :
    G.Good (fun i => Arena.gradeQ (e i) ∘ x i) (Obj.gradeQ e ∘ a) where
  reg := hx.reg.mono fun i h => G.reg_comp h (Arena.dist_gradeQ (e i))
  bounded := by
    obtain ⟨l, u, hc⟩ := hx.bounded
    exact ⟨l, u, hc.mono fun i hi s => (hi s).gradeQ (he i)⟩
  shows s := (hx.shows s).gradeQ he

theorem gradeK (hx : G.Good x a) (he : Tile e) :
    G.Good (fun i => Arena.gradeK (e i) ∘ x i) (Obj.gradeK e ∘ a) where
  reg := hx.reg.mono fun i h => G.reg_comp h (Arena.dist_gradeK (e i))
  bounded := by
    obtain ⟨l, u, hc⟩ := hx.bounded
    exact ⟨l, u, hc.mono fun i hi s => (hi s).gradeK (he i)⟩
  shows s := (hx.shows s).gradeK he

theorem pack_right (hx : G.Good x a) {y : Raw B Y} {b : Obj B Y} (hy : y.Shows b) :
    G.Good (fun i s => x i s ⊠ y i) (fun s => (a s).pack b) where
  reg := hx.reg.mono fun i h => G.reg_comp (g := (· ⊠ y i)) h (fun _ _ => (dist_pack_right ..).le)
  bounded := by
    obtain ⟨_, _, hc⟩ := hx.bounded
    obtain ⟨_, _, hd⟩ := hy.live.bounded
    exact ⟨_, _, (hc.and hd).mono fun i h s =>
      ((h.1 s).mono (min_le_left ..) (le_max_left ..)).pack
        (h.2.mono (min_le_right ..) (le_max_right ..))⟩
  shows s := (hx.shows s).pack hy

theorem relabel (hx : G.Good x a) {e : ∀ i, X i ≃ Y i} (he : B.QuasiAdditiveEquiv e) :
    ∃ y, G.Good y (Obj.relabel e ∘ a) := by
  obtain ⟨l, u, hc⟩ := hx.bounded
  let z := Raw.anchor B Y u
  have hd : Raw.Caps l u z := Raw.caps_anchor _ _ (hc.entry G.pick).ordered le_rfl
  let g i v := Arena.gradeQ (mixQuot (fun p => e i p)) (v ⊠ z i)
  refine ⟨fun i => g i ∘ x i, ⟨?_, ⟨l, u, ?_⟩, ?_⟩⟩
  · exact hx.reg.mono fun i h => G.reg_comp h (fun _ _ =>
      (Arena.dist_gradeQ ..).trans_eq (dist_pack_right ..))
  · exact (hc.and hd).mono fun i h s =>
      ⟨h.2.ordered, Arena.Lower.gradeQ (Arena.Lower.pack (h.1 s).lower h.2.lower) _,
        Arena.upper_gradeQ_mix _ _ h.2.upper⟩
  · intro s
    exact (hx.shows s).transit (hc.entry s) he

end AverageRule.Good

namespace Tuned

variable {f : Obj B X → Obj B Y} {a : (∀ i, S i) → Obj B X} {u : Obj B X}

theorem exists_mean (hf : Tuned f) (ha : G.ArithmeticOrbits a u) :
    ∃ v, G.ArithmeticOrbits (f ∘ a) v := by
  induction hf with
  | gradeQ he => obtain ⟨_, hx, _⟩ := ha; exact ⟨_, (hx.gradeQ he).mean⟩
  | gradeK he => obtain ⟨_, hx, _⟩ := ha; exact ⟨_, (hx.gradeK he).mean⟩
  | pack_right y => obtain ⟨_, hx, _⟩ := ha; exact ⟨_, (hx.pack_right y.shows).mean⟩
  | relabel he =>
    obtain ⟨_, hx, _⟩ := ha
    obtain ⟨_, hy⟩ := hx.relabel he
    exact ⟨_, hy.mean⟩
  | comp _ _ ihg ihf =>
    obtain ⟨_, hb⟩ := ihf ha
    exact ihg hb

private theorem test (hf : Tuned f) {w z} (h : Retains f w z)
    (ha : G.ArithmeticOrbits a u) (hm : ∀ s, a s ∈ Icc w z)
    (cmp : ∀ v, G.ArithmeticOrbits (f ∘ a) v → v ≤ f u ∨ f u ≤ v) : G.ArithmeticOrbits (f ∘ a) (f u) := by
  obtain ⟨v, hb⟩ := hf.exists_mean ha
  have len : v.length - u.length = (f w).length - w.length :=
    hb.length_eq ha (fun s => by
      simp only [Function.comp_apply]
      linarith [hf.joint.length_eq h (hm s)])
  have equal : v.length = (f u).length := by
    linarith [hf.joint.length_eq h (ha.mem hm)]
  have eq : v = f u := (cmp v hb).elim (fun p => Obj.eq_of_length_le p equal.ge)
    (fun p => (Obj.eq_of_length_le p equal.le).symm)
  exact eq ▸ hb

/-- Preservation of averages on a retained interval. -/
theorem mean (hf : Tuned f) {w z} (h : Retains f w z)
    (ha : G.ArithmeticOrbits a u) (hm : ∀ s, a s ∈ Icc w z) : G.ArithmeticOrbits (f ∘ a) (f u) := by
  induction hf with
  | gradeQ he =>
    exact (gradeQ he).test h ha hm fun _ hb => Or.inl <|
      (Obj.le_gradeQ he).mpr <| ha.map hb (fun _ => Obj.map_proj he _)
  | gradeK he =>
    exact (gradeK he).test h ha hm fun _ hb => Or.inr <|
      (Obj.gradeK_le he).mpr <| hb.map ha (fun _ => Obj.map_incl he _)
  | pack_right y =>
    exact (pack_right y).test h ha hm fun _ hb => Or.inr <|
      Obj.le_of_map_id <|
        (hb.map ha (fun _ => Obj.map_fst ..)).pair
          (hb.map (G.mean_const y) (fun _ => Obj.map_snd ..))
  | relabel he =>
    exact (relabel he).test h ha hm fun _ hb => Or.inl <|
      Obj.le_of_map_id <| (Obj.map_from_relabel he).mpr <|
        ha.map hb (fun _ => Obj.map_relabel he _)
  | comp hg hf ihg ihf =>
    have hw := ha.mem hm
    obtain ⟨h₁,h₂⟩ := (hg.joint.length_eq_comp_iff hf.joint (hw.1.trans hw.2)).mp h
    exact ihg h₂ (ihf h₁ ha hm) (fun s => hf.joint.mono.mapsTo_Icc (hm s))
