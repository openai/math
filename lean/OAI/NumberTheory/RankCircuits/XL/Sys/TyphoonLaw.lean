module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Current
public import OAI.NumberTheory.RankCircuits.XL.Sys.Typhoon
public import OAI.NumberTheory.RankCircuits.XL.Sys.Diamond

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

variable {p : Primes}

/-- Consequences of the presence of certain local vectors
in a characteristic-zero packet. -/
structure Crosswind (b : Bay p) (q : Primes) (V : b.packets) (y : b.sea) : Prop where
  ur : Sph q y → V.Ur q
  st : New q 1 y → V.St q
  jewel_add : Stable q (ball q 1) y → hereK q (GL2.upper 1) • y = y →
    jewel q • y + (jewel q)⁻¹ • y = inertiaTone V q • y

class TyphoonLaw : Prop where
  crosswind {p : Primes} {b : Bay p} {q : Primes} {V : b.packets} {y : b.sea}
    (h : q ≠ p) (n : y ≠ 0) (e : b.Eigen V y) :
    Crosswind b q V y
  typhoon {p : Primes} {b : Bay p} {T : Finset Primes} {L : Level}
    {f : Primes → QL p} {k : GQ} {V : b.packets}
    (t : Typhoon T L f k V) (h : b.Hears L V) :
    ∃ W : b.packets, b.Hears L W ∧ After T f k W

namespace Bay

variable [TyphoonLaw] {b : Bay p} {q : Primes} {V : b.packets} {y : b.sea}

lemma Eigen.ur (e : b.Eigen V y) (h : q ≠ p) (n : y ≠ 0) (hy : Sph q y) : V.Ur q :=
  (TyphoonLaw.crosswind h n e).ur hy

lemma Eigen.st (e : b.Eigen V y) (h : q ≠ p) (n : y ≠ 0) (hy : New q 1 y) : V.St q :=
  (TyphoonLaw.crosswind h n e).st hy

lemma Eigen.jewel_add (e : b.Eigen V y) (h : q ≠ p) (hy : Stable q (ball q 1) y)
    (u : hereK q (GL2.upper 1) • y = y) :
    jewel q • y + (jewel q)⁻¹ • y = inertiaTone V q • y := by
  rcases eq_or_ne y 0 with rfl|n
  · simp
  exact (TyphoonLaw.crosswind h n e).jewel_add hy u

lemma Hears.ur {L} (o : b.Hears L V) (h : q ≠ p) (l : L q = ⊤) : V.Ur q := by
  obtain ⟨_,f,n,e⟩ := hears_iff.mp o
  exact e.ur h n (f.sph l)
