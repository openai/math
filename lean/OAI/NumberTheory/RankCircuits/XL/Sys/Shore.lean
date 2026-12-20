module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Dress
public import OAI.NumberTheory.RankCircuits.XL.Patch.Standard

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Patch

variable {p : Primes}

/-- Minimal settings to build a `Spring`. -/
structure Shore (p : Primes) (S R : Finset Primes) (L : Level) : Prop where
  mem : p ∈ S
  sub : R ⊆ S
  away : p ∉ R
  stock : Stock L
  clear (q) : q ∈ R → L q = ⊤
  outside (q) : q ∉ S → L q = ⊤

namespace Shore

variable {S R : Finset Primes} {L : Level} (s : Shore p S R L)
include s

lemma far {U : Finset Primes} (u : U ⊆ R) : p ∉ U := fun h => s.away (u h)

lemma ne {q} (hq : q ∈ R) : q ≠ p := fun h => s.away (h ▸ hq)

/-- Basic levels on which every packet will be spectrally admissible (for main layers). -/
lemma tame_slots {U Q : Finset Primes} (u : U ⊆ R) (dq : Disjoint Q S)
    (d : ℕ) {q : Primes} (h : q ∉ S ∪ Q ∨ (q ∈ R ∧ q ∉ U)) :
    q ≠ p ∧ blank p (dress Q d (rim U L)) q = ⊤ := by
  rcases h with h | ⟨hr,hu⟩
  · obtain ⟨hs,hq⟩ := Finset.notMem_union.mp h
    have qp : q ≠ p := fun e => hs (e ▸ s.mem)
    have hu : q ∉ U := fun v => hs (s.sub (u v))
    exact ⟨qp,by simp [hq,hu,qp,s.outside q hs]⟩

  have qp := s.ne hr
  have hq := Finset.disjoint_right.mp dq (s.sub hr)
  exact ⟨qp,by simp [hq,hu,qp,s.clear q hr]⟩

lemma base_clear {U Q : Finset Primes} (u : U ⊆ R) (dq : Disjoint Q S)
    (q) (hq : q ∈ Q) :
    blank p (rim U L) q = ⊤ := by
  have hs := Finset.disjoint_left.mp dq hq
  have hu : q ∉ U := fun v => hs (s.sub (u v))
  have qp : q ≠ p := fun e => hs (e ▸ s.mem)
  simp [hu,qp,s.outside q hs]

lemma change {U Q : Finset Primes} (u : U ⊆ R) (dq : Disjoint Q S)
    (d : ℕ) {q} (hq : q ∈ U) :
    let B := blank p (dress Q d (rim (U.erase q) L))
    q ≠ p ∧ q ∉ Q ∧ B q = ⊤ ∧
      blank p (dress Q d (rim U L)) = B.set q (flag q 1) := by
  have hr := u hq
  have qp := s.ne hr
  have nq := Finset.disjoint_right.mp dq (s.sub hr)
  refine ⟨qp,nq,by simp [qp,nq,s.clear q hr],?_⟩
  rw [dressed_erase hq nq]
  funext k
  by_cases kq : k = q
  · subst k; simp [qp]
  by_cases kp : k = p
  · subst k; simp [kq]
  simp [kq,kp]
