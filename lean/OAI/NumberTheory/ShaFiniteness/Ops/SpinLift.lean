module

public import OAI.NumberTheory.ShaFiniteness.Ops.SpinPack

/-!
# Lifting arrays of cuts through reconstruction

Both groups use the same input arrays. To show niceness of the lifted
cuts it suffices to control degrees from below on the *whole* array.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Model.Spin
open OAI.NumberTheory.HeckeWeil.AR Ops OAI.NumberTheory.RankCircuits Filter Topology Pack
variable {D : Script} [TapeTheory] [FlagTheory.{1}]
    {S : Model D} {e : ℕ ↪ ℕ} {p q : Nat.Primes}
variable [PriceTheory]
    {Q : VPlace D.K q → S.State} {H : S.states}
    (s : S.Spin e p Q H)

section
variable (i : Bool)

omit [PriceTheory] in
abbrev Family := ∀ n, (s.t n).P.Index → S.states

def restrict (X : s.Family) : (s.pack i).Cuts :=
  fun k => (X k.1 k.2.val).val

structure Inside (X : s.Family) : Prop where
  lo (n j) : (s.t n).lo j ≤ X n j
  hi (n j) : X n j ≤ (s.t n).hi j

lemma Inside.good {s : S.Spin e p Q H} {X} (h : s.Inside X) : (s.pack i).Good (s.restrict i X) :=
  fun _ => ⟨h.lo _ _, h.hi _ _, S.good _⟩

omit [PriceTheory]

lemma Inside.inf {s : S.Spin e p Q H} {X Y} (h : s.Inside X) (k : s.Inside Y) :
    s.Inside (X ⊓ Y) where
  lo _ _ := le_inf (h.lo ..) (k.lo ..)
  hi _ _ := inf_le_of_left_le (h.hi ..)

/-- Whole degree with no further histories. -/
def value (X : s.Family) (n) := ∑ j, (s.t n).score j [] (X n j)

structure Lower (X : s.Family) (b : ℝ) : Prop extends s.Inside X where
  nice (n j) : S.Nice (X n j)
  bound : ∃ A, Tendsto A atTop (𝓝 b) ∧ ∀ n, A n ≤ s.value X n

end

namespace Lower
variable {s} {X : s.Family} {b : ℝ} (h : s.Lower X b) (i : Bool)

include h

private lemma compare (n) :
    (s.pack i).score [] (s.restrict i X) n ∈ Set.Icc (s.value X n) 0 := by
  have np j := (s.t n).score_nonpos j (h.nice n j)
  have eqn : (s.pack i).score [] (s.restrict i X) n = _ :=
    s.sum_pack i n (fun j => (s.t n).score j [] (X n j))
  rw [eqn]
  refine ⟨?_, Finset.sum_nonpos (fun j _ => np j)⟩
  unfold value
  rw [← Finset.sum_add_sum_compl (s.sel i n)]
  exact add_le_of_nonpos_right (Finset.sum_nonpos fun j _ => np j)

lemma bounded : (s.pack i).Bounded (s.restrict i X) where
  fine _ := ⟨h.lo .., h.hi .., (h.nice ..).toFine⟩
  bound := by
    obtain ⟨A,t,le⟩ := h.bound
    obtain ⟨c,hc⟩ := exists_lt b
    exact ⟨c, ((t.mono_left ultra_le).eventually (le_mem_nhds hc)).mono
      fun n hn => (show c ≤ A n from hn).trans ((le n).trans (h.compare i n).1)⟩

end Lower

namespace Duo
variable {s} {M : Menu} (d : s.Duo M) (i : Bool)
variable {X Y : s.Family}

def lift (X : s.Family) := (d.r i).lift (s.restrict i X)

lemma lift_lo : d.lift i (fun n => (s.t n).lo) = ⊥ := (d.r i).lift_lo

lemma lift_hi : d.lift i (fun n => (s.t n).hi) = ⊤ := (d.r i).lift_hi

lemma lift_inf (h : s.Inside X) (k : s.Inside Y) :
    d.lift i (X ⊓ Y) = d.lift i X ⊓ d.lift i Y :=
  (d.r i).lift_inf (h.good i) (k.good i)

lemma lift_sup (h : s.Inside X) (k : s.Inside Y) :
    d.lift i (X ⊔ Y) = d.lift i X ⊔ d.lift i Y :=
  (d.r i).lift_sup (h.good i) (k.good i)

lemma lift_motion (h : s.Inside X) (g : Gate) :
    d.lift i (fun n j => S.motion (Gate.rename e g) (X n j)) =
      (d.out i).tape.motion g (d.lift i X) :=
  (d.r i).lift_motion (h.good i) g

lemma nice_lift {b} (h : s.Lower X b) : (d.out i).Nice (d.lift i X) :=
  (d.r i).nice_lift (h.bounded i) (fun _ => S.inv _)

lemma cheap_lift (h : s.Lower X 0) : (d.out i).tape.Cheap (d.lift i X) := by
  obtain ⟨A,t,le⟩ := h.bound
  exact (d.r i).cheap_lift (h.bounded i)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le (t.mono_left ultra_le)
      tendsto_const_nhds (fun n => (le n).trans (h.compare i n).1)
      (fun n => (h.compare i n).2))

lemma len_lift (h : s.Inside X) :
    Tendsto (fun n => ∑ j ∈ s.sel i n, (len (X n j) - len ((s.t n).lo j)))
      ultra (𝓝 (s.m i * len (d.lift i X))) :=
  ((d.r i).len_lift (h.good i)).congr fun n =>
    s.sum_pack i n (fun j => len (X n j) - len ((s.t n).lo j))

lemma gap_lift (h : s.Inside X) (k : s.Inside Y) :
    Tendsto (fun n => ∑ j ∈ s.sel i n, gap (X n j) (Y n j))
      ultra (𝓝 (s.m i * gap (d.lift i X) (d.lift i Y))) := by
  rw [gap_eq, ← d.lift_inf i h k, mul_sub]
  refine ((d.len_lift i h).sub (d.len_lift i (h.inf k))).congr fun n => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [sub_sub_sub_cancel_right, gap_eq]; rfl

end Duo
end OAI.NumberTheory.ShaFiniteness.Model.Spin
