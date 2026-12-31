module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.HeroTwine

/-!
# Episode pricing of atomic twists

Trust an episode competed by an atomic offer menu: each year an
inventory of possibilities for each of the leaf moves. Take episode
sequences from these menus and require that each is a hero.

Then a horizontal twist taking its leaves from these menus is again
a hero, at the total price (assume the number of leaves frozen in
the episode).

The same holds for raisings with pointwise price dominance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian
open Filter Mirror Epic
open scoped Ac Topology
open Pillar (addC Cash Orchard)

variable {I : Type} {U : UFrame I} {g : I → Gear}
  {X Y Z : Wire g} {σ : Type}


local instance {N : Ac.{0}} [Tensor N] (Z : N) : Nonempty (Spigot Z) := ⟨⟨Z, 0⟩⟩

variable {M : Books g} {O : Orchard σ} {p : Wallet U g O.S M}
  {x : Badges → σ → ℝ} {ok : Badges → Prop} {lag : Badges → Badges → Prop}
  {L : Shelves g} {d : ℝ → ℝ}

lemma pickIn {α : Type*} (s : Finset α) {P : I → α → Prop}
    (h : ∀ᶠ i in U.f, ∃ a ∈ s, P i a) :
    ∃ a ∈ s, ∀ᶠ i in U.f, P i a := by
  by_contra! hn
  have k : ∀ᶠ i in U.f, ∀ a ∈ s, ¬P i a :=
    (eventually_all_finset s).mpr hn
  obtain ⟨i, ⟨a, ha, h⟩, k⟩ := (h.and k).exists
  exact k a ha h

abbrev Menu (M : Books g) := ∀ i, (M i).Authorization

variable {m : Menu M} {n : ℕ}

private lemma leaf {N : Ac.{0}} [Tensor N] {b : Book N Badge} {p : b.Authorization}
    {A x} (h : b.Twisted p n A x) (e : n = 1) : p A x := by
  cases h with
  | atom h => exact h
  | pair _ h k => have := h.pos; have := k.pos; omega

private lemma fork {N : Ac.{0}} [Tensor N] {b : Book N Badge} {p : b.Authorization}
    {A x} (h : b.Twisted p n A x) (e : n ≠ 1) :
    ∃ r ∈ Finset.range n, ∃ s ∈ Finset.range n,
      ∃ B ∈ A.powerset, ∃ C ∈ A.powerset, ∃ y z,
        r + s = n ∧ CatWords B C A ∧
        b.Twisted p r B y ∧ b.Twisted p s C z ∧ x = Spigot.twine (b.mul B C A) y z := by
  cases h with
  | atom => contradiction
  | pair w h k =>
    exact ⟨_, Finset.mem_range.mpr (Nat.lt_add_of_pos_right k.pos), _,
      Finset.mem_range.mpr (Nat.lt_add_of_pos_left h.pos), _, Finset.mem_powerset.mpr w.left, _,
      Finset.mem_powerset.mpr w.right, _, _, rfl, w, h, k, rfl⟩

lemma fold_menu {D : Badges} {w : Move (M.v D)}
    (P : ℕ → ∀ A, Move (M.v A) → Prop)
    (h : ∀ᶠ i in U.f, (M i).Twisted (m i) n D (w i))
    (ha : ∀ A ⊆ D, ∀ x, (∀ᶠ i in U.f, m i A (x i)) → P 1 A x)
    (hp : ∀ {A B C} {x y z r s}, CatWords B C A →
      (∀ᶠ i in U.f, x i = Spigot.twine ((M i).mul B C A) (y i) (z i)) →
      P r B y → P s C z → P (r + s) A x) :
    P n D w := by
  induction n using Nat.strong_induction_on generalizing D with
  | h n ih =>
    by_cases e : n = 1
    · subst n
      exact ha D (fun _ h => h) _ (h.mono fun _ hi => leaf hi rfl)
    obtain ⟨r, hr, h⟩ := pickIn _ (h.mono fun _ hi => fork hi e)
    obtain ⟨s, hs, h⟩ := pickIn _ h
    obtain ⟨B, -, h⟩ := pickIn _ h
    obtain ⟨C, -, h⟩ := pickIn _ h
    obtain ⟨y, h⟩ := U.eventually_exists.mp h
    obtain ⟨z, h⟩ := U.eventually_exists.mp h
    obtain ⟨_, rfl, w, -⟩ := h.exists
    exact hp w (h.mono fun _ hi => hi.2.2.2.2)
      (ih r (Finset.mem_range.mp hr) (h.mono fun _ hi => hi.2.2.1)
        (fun _ he => ha _ (he.trans w.left)))
      (ih s (Finset.mem_range.mp hs) (h.mono fun _ hi => hi.2.2.2.1)
        (fun _ he => ha _ (he.trans w.right)))

lemma twist_bound {N : Ac.{0}} [Tensor N] {α : Type} [DecidableEq α]
    {b : Book N α} {p : b.Authorization}
    {A x} (h : b.Twisted p n A x) (h' : ∀ B ⊆ A, ∀ y, p B y → B.Nonempty) :
    n ≤ A.card := by
  induction h with
  | atom h => exact Finset.card_pos.mpr (h' _ (fun _ h => h) _ h)
  | pair w _ _ ih kh =>
    rw [←w.eq, Finset.card_union_of_disjoint w.disj]
    exact Nat.add_le_add (ih fun _ s => h' _ (s.trans w.left))
      (kh fun _ s => h' _ (s.trans w.right))

namespace Wallet
variable {A : Badges} {w : Move (M.v A)} {b : O.Fee}

lemma Hero.congr (h : p.Hero O x ok lag A b w)
    {w' : Move (M.v A)} (e : ∀ᶠ i in U.f, w i = w' i) :
    p.Hero O x ok lag A b w' := by
  refine ⟨h.eligible, h.valid, ?_, ?_⟩
  · filter_upwards [h.rank, e] with i hr hi
    rw [←hi]; exact hr
  · intro _ _ ha hc hw hl
    have g := h.profit ha hc hw hl
    constructor
    · intro a E H v r he hh
      exact (g.carry v r he hh).congr' (e.mono fun i hi => by unfold Earn; rw [hi])
    · intro a t E H v pos r he hh ε hε
      filter_upwards [e, g.mono v pos r he hh ε hε] with i hi g
      unfold Earn at *
      rw [←hi]; exact g

abbrev Better (g : I → Gear) := ∀ i, ∀ X : (g i).N, Spigot X → Spigot X → Prop

def Stable (r : Better g) :=
  ∀ i X Y Z (f : Mor (X ⊗ₒ Y) Z) x y x' y',
    r i X x x' → r i Y y y' → r i Z (Spigot.twine f x y) (Spigot.twine f x' y')

def Outbids (O : Orchard σ) (p : Wallet U g O.S M)
    (x : Badges → σ → ℝ) (ok : Badges → Prop) (lag : Badges → Badges → Prop)
    (r : Better g) (A : Badges) (b : O.Fee) (w : Move (M.v A)) : Prop :=
  ∃ w', (∀ᶠ i in U.f, r i _ (w i) (w' i)) ∧ p.Hero O x ok lag A b w'

lemma Trusted.outbids (h : p.Trusted O L d x ok lag) (hp : Playground U M ok lag)
    {r : Better g} (hr : Stable r)
    (ht : ∀ᶠ i in U.f, (M i).Twisted (m i) n A (w i))
    (ha : ∀ B ⊆ A, ∀ v, (∀ᶠ i in U.f, m i B (v i)) →
      p.Outbids O x ok lag r B b v) :
    p.Outbids O x ok lag r A (n • b) w := by
  refine fold_menu (fun n A => p.Outbids O x ok lag r A (n • b)) ht ?_ ?_
  · simpa only [one_smul]
  · rintro _ _ _ _ _ _ _ _ cat e ⟨u, ru, hu⟩ ⟨v, rv, hv⟩
    rw [add_smul]
    refine ⟨_, ?_, hu.twine h hp hv cat⟩
    filter_upwards [e, ru, rv] with i hi ri si
    rw [hi]
    exact hr _ _ _ _ _ _ _ _ _ ri si

lemma Trusted.twist (h : p.Trusted O L d x ok lag) (hp : Playground U M ok lag)
    (ht : ∀ᶠ i in U.f, (M i).Twisted (m i) n A (w i))
    (ha : ∀ B ⊆ A, ∀ v, (∀ᶠ i in U.f, m i B (v i)) →
      p.Hero O x ok lag B b v) :
    p.Hero O x ok lag A (n • b) w := by
  refine fold_menu (fun n A => p.Hero O x ok lag A (n • b)) ht ?_ ?_
  · simpa only [one_smul]
  · intro _ _ _ _ _ _ _ _ cat e hu hv
    rw [add_smul]
    exact (hu.twine h hp hv cat).congr (e.mono fun _ => Eq.symm)

end Wallet
end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
