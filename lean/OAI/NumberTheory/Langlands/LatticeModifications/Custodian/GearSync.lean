module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Carry
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Booklet

/-!
# Synchronizing through gear operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Supply Mirror
open scoped Ac

namespace Sync
variable {g : Gear} {X X' Y Y' Z Z' F : g.N}
  {A : g.c.Cut X} {A' : g.c.Cut X'} {B : g.c.Cut Y} {B' : g.c.Cut Y'}
  {C : g.c.Cut Z} {C' : g.c.Cut Z'} {D : g.c.Cut X} {D' : g.c.Cut X'}
  {U : g.c.Cut (Y ⊗ₒ F)} {U' : g.c.Cut (Y' ⊗ₒ F)}
  {f : Mor (X ⊗ₒ Y) Z} {f' : Mor (X' ⊗ₒ Y') Z'} {x : Spigot Y} {x' : Spigot Y'}

lemma gap_eq (a : Sync g.c.Cut A A') (d : Sync g.c.Cut D D') : gap A D = gap A' D' := by
  cases a; rw [d.eq]

lemma le (a : Sync g.c.Cut A A') (d : Sync g.c.Cut D D') (l : A ≤ D) : A' ≤ D' := by
  cases a; rw [← d.eq]; exact l

lemma push (a : Sync g.c.Cut A A') {r r'} (e : r = r') :
    Sync g.c.Cut ((tau r _).push A) ((tau r' _).push A') := by
  cases a; subst r'; exact .refl

lemma pull (a : Sync g.c.Cut A A') {r r'} (e : r = r') :
    Sync g.c.Cut ((tau r _).pull A) ((tau r' _).pull A') := by
  cases a; subst r'; exact .refl

lemma infs {K : Type*} {A : K → g.c.Cut X} {A' : K → g.c.Cut X'}
    (e : X = X') (a : ∀ k, Sync g.c.Cut (A k) (A' k)) (t : Finset K) :
    Sync g.c.Cut (t.inf A) (t.inf A') := by
  subst X'
  rw [show A = A' from funext fun k => (a k).eq]; exact .refl

lemma wr (a : Sync g.c.Cut A A') (F : g.N) : Sync g.c.Cut (g.c.wr A F) (g.c.wr A' F) := by
  cases a; exact .refl

lemma product (a : Sync g.c.Cut A A') (b : Sync g.c.Cut B B') (e : ArrowEq f f') :
    Sync g.c.Cut (g.c.map f (g.g.rect A B)) (g.c.map f' (g.g.rect A' B')) := by
  cases a; cases b
  cases e.tgt; rw [e.eq]; exact .refl

lemma fee_eq (a : Sync g.c.Cut A A') (c : Sync g.c.Cut C C')
    (y : Sync Spigot x x') (e : ArrowEq f f') : g.c.fee x A f C = g.c.fee x' A' f' C' := by
  cases a; cases c; cases y; rw [e.eq]

lemma right_eq (a : Sync g.c.Cut A A') (c : Sync g.c.Cut C C')
    (u : Sync g.c.Cut U U') (y : Y = Y') (e : ArrowEq f f') :
    costR A U f C = costR A' U' f' C' := by
  cases a; cases c; cases y; rw [e.eq, u.eq]


lemma tenant (u : Sync g.c.Cut U U') (y : Sync Spigot x x') {L} (t : Tenant L F U x) :
    Tenant L F U' x' := by
  cases y; rw [← u.eq]; exact t

end Sync

open Filter in
lemma get_sync {J : Type*} {l : Filter J} {ι : J → Sort*} {x y : ∀ j, ι j}
    (P : ∀ j, ι j → Sort*) (d : ∀ j, P j (y j)) (v : ∀ j, P j (x j))
    (e : ∀ᶠ j in l, x j = y j) :
    ∃ w : ∀ j, P j (y j), ∀ᶠ j in l, Sync (P j) (v j) (w j) := by
  classical
  refine ⟨fun j => if h : x j = y j then h ▸ v j else d j, ?_⟩
  filter_upwards [e] with j h
  rw [dite_eq_left h]
  exact .transport h

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
