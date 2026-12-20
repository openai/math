module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Navigate
public import OAI.NumberTheory.RankCircuits.XL.Sys.Pass

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology
open Patch Iw

namespace Bay

variable {p : Primes} [Chebot] [Cofree] [Current] [TyphoonLaw] (b : Bay p)
  {S R Q : Finset Primes} {n : ℕ} {L : Level}

lemma layer (s : Shore p S R L) (dq : Disjoint Q S) (d : Dry b n Q)
    {U} (u : U ⊆ R) {o : Option Primes} (thin : ∀ q, o = some q → q ∈ U) :
    Layer b.anchor S R b.wheel b.tr n (b.j Q) U o
      (b.slip (blank p (dress Q (p.val ^ n) (rim U L))) o) := by
  have t : Tidy p o (rim U L) := fun q e =>
    ⟨s.ne (u (thin q e)),rim_in (thin q e)⟩
  have ne q e := (t q e).1
  have far q e := Finset.disjoint_right.mp dq (s.sub (u (thin q e)))
  have st : Stock (rim U L) := dress_stock s.stock
  refine ⟨?_,b.slip_tr,?_,b.sail d.toGridOK st t far,?_⟩
  · intro g x m
    exact b.slip_here ne g (fun _ fx => blank_local fx _) x m
  · rw [← dress_blank d.np]
    intro i x m
    have n' : ∀ q, o = some q → q ≠ i.val :=
      fun q e h => far q e (h ▸ i.2)
    exact b.slip_here n' _ (fun _ fx => dressed_shift fx i.2) x m
  · intro x m
    obtain ⟨r,h,k⟩ := b.support_slip (dress_stock st) (t.dress far _) m
    refine ⟨r,fun V hv => ?_,k⟩
    obtain ⟨y,my,ny,e⟩ := h V hv
    obtain ⟨f,new⟩ := b.slip_over my

    have ur q hq : V.Ur q :=
      have ⟨qp,top⟩ := s.tame_slots u dq (p.val ^ n) (q := q) hq
      e.ur qp ny (f.sph top)
    exact ⟨fun q hq => ur q (.inl hq), fun q hq hu => ur q (.inr ⟨hq,hu⟩),
      fun q hq => e.st (ne q hq) ny (new q hq)⟩

lemma season (s : Shore p S R L) (dq : Disjoint Q S) (d : Dry b n Q)
    {loss} (pass : ∀ q, q ≠ p → Transits b q (loss q)) :
    Nonempty (Season b.anchor S R b.wheel b.tr (Harbor b.H L) loss n Q) := by
  refine ⟨{
    J := b.j Q
    diamonds := reel_diamonds d.np
    comm_tr := fun _ _ => b.roll_tr _ _
    W := fun U => b.pier (blank p (dress Q (p.val ^ n) (rim U L)))
    T := fun q U => b.slip (blank p (dress Q (p.val ^ n) (rim U L))) (some q)
    main := fun u => b.layer s dq d u (by simp)
    thin := fun u h => b.layer s dq d u (by simpa)
    sub := fun _ _ => b.slip_le
    control := ?_
    raise := ?_
    lower := ?_
  }⟩
  · intro U u
    rw [← dress_blank d.np]
    exact b.control d (s.base_clear u dq)
  · intro U q u hq
    obtain ⟨ne,far,top,e⟩ := s.change u dq (p.val ^ n) hq
    rw [e]
    exact (pass q ne).raise _ Q far top
  · intro U q u hq
    obtain ⟨ne,far,_,e⟩ := s.change u dq (p.val ^ n) hq
    rw [e]
    exact (pass q ne).lower _ Q far

variable [Sea] [Width] [Ihara]

lemma spring (s : Shore p S R L) :
    Spring b.anchor S R b.wheel b.tr (Harbor b.H L) where
  spin := b.spin
  wheel_tr _ _ := b.roll_tr _ _
  pair := b.tr_comm
  base _ := b.base (dress_stock s.stock)
  seasons :=
    have ⟨loss,pass⟩ := b.passage
    ⟨loss,fun _ hn _ aux => b.season s aux.1 (Dry.of_aux hn s.mem aux) pass⟩

theorem sounding : Sounding b b.tr b.Hears where
  centered := SymH.centered
  spring := b.spring
  visible c _ := (b.post_pier c.good).visible
  spectral c _ h := (b.post_pier c.good).support (b.spills c) h
  good _ _ h _ := h.ur
  typhoon := TyphoonLaw.typhoon
