module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Locker
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Account

/-!
# Captioned account transport across variation of lockers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lander

open PIT Mirror Epic Custodian
open scoped Ac
open Filter

universe u

variable {B : Bench}

/-- Copy a cut between matching lockers (junk on mismatch). -/
def copyCut (k l : Locker B) {X : B.N} (p : k.c.Cut X) : l.c.Cut X := by
  classical exact if h : k = l then h ▸ p else ⊤

lemma copyCut_self (k : Locker B) {X : B.N} (p : k.c.Cut X) :
    copyCut k k p = p := by simp [copyCut]

structure Locator (B : Bench) (S : Type u) (X : B.N) where
  lock : Locker B
  acct : Account lock.gear S X

namespace Locator

variable {S : Type u} {X : B.N}

abbrev Out (x : Locator B S X) := x.lock.c.Cut X
abbrev In (x : Locator B S X) := x.lock.c.Cut x.acct.amb

def Flag (x : Locator B S X) (a : S → ℝ) (n : ℕ) (ε : ℝ) (p : x.In) :=
  ∀ z ∈ x.acct.stall.tier n,
    gap p (x.acct.stall.bill a z) ≤ ε * (x.acct.stall.width * x.acct.stall.mass)

def cost (x : Locator B S X) (p q : x.In) :=
  gap p q / x.acct.stall.cash

lemma flag {x y : Locator B S X} {p : x.In} {q : y.In} (e : x = y) (t : p ≍ q)
    {a n ε} : x.Flag a n ε p → y.Flag a n ε q := by
  cases e; cases eq_of_heq t; exact id

lemma cost_eq {x y : Locator B S X} {p p' : x.In} {q q' : y.In}
    (e : x = y) (t : p ≍ q) (t' : p' ≍ q') :
    x.cost p p' = y.cost q q' := by
  cases e; cases eq_of_heq t; cases eq_of_heq t'; rfl

lemma pre_heq {x y : Locator B S X} (e : x = y) (p : x.Out) :
    x.acct.pre p ≍ y.acct.pre (copyCut x.lock y.lock p) := by
  cases e; rw [copyCut_self]

variable {I : Type} {U : UFrame I} {Bs : I → Bench} {Xs : ∀ i, (Bs i).N}
    {x y : ∀ i, Locator (Bs i) S (Xs i)}
    {a : S → ℝ}

abbrev reg (U : UFrame I) (x : ∀ i, Locator (Bs i) S (Xs i)) :
    Register U (fun i => (x i).lock.gear) S Xs :=
  ⟨fun i => (x i).acct⟩

lemma pays (e : ∀ᶠ i in U.f, x i = y i)
    {p : ∀ i, (x i).In} {q : ∀ i, (y i).In} (t : ∀ᶠ i in U.f, p i ≍ q i)
    (h : (reg U x).crate.Pays a p) : (reg U y).crate.Pays a q := by
  intro n ε pos
  filter_upwards [h n ε pos, e, t] with i paid eq cp using flag eq cp paid

lemma back {x y : Locator B S X} (e : x = y) (q : y.In) :
    ∃ p : x.In, p ≍ q := by cases e; exact ⟨q,.refl _⟩

lemma full (e : ∀ᶠ i in U.f, x i = y i) {p : ∀ i, (x i).Out} (h : (reg U x).Full a p) :
    (reg U y).Full a (fun i => copyCut (x i).lock (y i).lock (p i)) := by
  have t := e.mono fun i ei => pre_heq ei (p i)
  refine ⟨pays e t h.pays,fun q paid => ?_⟩
  obtain ⟨r,tr⟩ : ∃ r : ∀ i, (x i).In, ∀ᶠ i in U.f, r i ≍ q i := by
    choose! r hr using fun i (eq : x i = y i) => back eq (q i)
    exact ⟨r,e.mono fun i eq => hr i eq⟩
  have hr := pays (e.mono fun _ t => t.symm) (tr.mono fun i hi => hi.symm) paid
  exact Tendsto.congr' ((e.and (tr.and t)).mono fun _ hi => cost_eq hi.1 hi.2.1 hi.2.2)
    (h.spans r hr)

end Locator

end OAI.NumberTheory.Langlands.LatticeModifications.Lander
