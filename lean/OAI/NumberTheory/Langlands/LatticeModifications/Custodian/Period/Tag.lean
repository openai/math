module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period.Claim
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Twist

/-! Paying a twist in badges and freezing its number of chips. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

open Filter PIT Supply
open scoped Ac
open Pillar (Orchard Annual Button)

variable {I : Type} {M : Machine I} {p : Lamps M} {σ : Type}
  {s : Station I} {h : Holders p} {O : Orchard σ}
  {q : Period s h O}

def redirect {N : Ac.{0}} [Tensor N] {X : N} (Y : N) (x : Spigot X) : Spigot Y :=
  open Classical in
  if e : X = Y then e ▸ x else ⟨Y,0⟩

lemma redirect_sync {N : Ac.{0}} [Tensor N] {X Y : N} (e : X = Y) (x : Spigot X) :
    Sync Spigot x (redirect Y x) := by
  cases e
  rw [redirect,dite_eq_left rfl]
  exact .refl

private lemma redirect_twine {N : Ac.{0}} [Tensor N] {X Y Z X' Y' Z' : N}
    {f : Mor (X ⊗ₒ Y) Z} {g : Mor (X' ⊗ₒ Y') Z'}
    (a : X = X') (b : Y = Y') (e : ArrowEq f g)
    (x : Spigot X) (y : Spigot Y) :
    redirect Z' (Spigot.twine f x y) = Spigot.twine g (redirect X' x) (redirect Y' y) := by
  cases a; cases b; cases e
  simp [redirect]

variable {w : Qty} {i : I} {n : ℕ} {m : Claim M}

lemma tags_width {β y} (h : q.tags w m n i β y) : Badges.width β = (n:ℚ)⁻¹ • w := by
  obtain ⟨A,_,rfl,_,_,p,e,_⟩ := h
  exact p.pay_width.trans e

lemma twist_tags {N : ℕ} {B : Tokens} {x : Spigot (M.V i B)}
    (tw : (M.book i).Twisted (portion w m n i) N B x)
    (kit : s.K i = q.D.kit i) (written : Written (q.D.tray i) (q.b i) (M.R i))
    (word : B ⊆ (q.D.tray i).kit.tokens) :
    B.Plain ∧ (q.b i).Twisted (q.tags w m n i) N B.pay (redirect _ x) := by
  induction tw with
  | @atom B _ g =>
    refine ⟨g.1.plain, .atom ⟨B, kit.symm ▸ word, rfl, _,
      redirect_sync (written.page word g.1.plain) _, g⟩⟩
  | @pair A B C _ _ x y e _ _ l r =>
    have a := e.left.trans word
    have b := e.right.trans word
    obtain ⟨p,u⟩ := l a
    obtain ⟨q,v⟩ := r b
    have c : Tokens.Plain C := e.eq ▸ p.union q
    refine ⟨c, ?_⟩
    erw [redirect_twine (written.page a p) (written.page b q) (written.book_mul e word c) x y]
    exact .pair e.pay u v

variable {B : I → Tokens}

def relay (q : Period s h O) (β : Badges) (x : Button M B) :
    Move (q.b.v β) := fun i => redirect _ (x i)

variable {x : Button M B}

/-- One fixed chip count in each episode suffices. -/
lemma Bank.twist [PrintingKit] (g : q.Bank) (page : PlainPage s B)
    (claim : Lodged s w m B x) (white : s.F.White w) :
    ∀ᶠ t in s.U.f, let β := (B t).pay
      q.ok t β ∧
      (∀ᶠ i in (q.year t).f, Sync (Spigot (N := M.N i)) (x i) (q.relay β x i)) ∧
      ∃ n, ∀ᶠ i in (q.year t).f,
        (q.b i).Twisted (q.tags w m n i) n β (q.relay β x i) := by
  have base := ((g.printing.kit.and g.printing.written).and page.valid).and claim
  filter_upwards [(PrintingKit.claims g.printing).page page,
    q.D.epoch.eventually_iff.mp base] with t h₁ h₂
  intro β
  refine ⟨h₁.1, h₁.2.page.mono fun i e => redirect_sync e _, ?_⟩
  have H : ∀ᶠ i in (q.year t).f, ∃ n ∈ Finset.range (β.card + 1),
      (q.b i).Twisted (q.tags w m n i) n β (q.relay β x i) := by
    filter_upwards [h₂,h₁.2.paid] with i hi e
    change (B i).pay = β at e
    obtain ⟨⟨⟨k,d⟩,a⟩,n,tw⟩ := hi
    rw [← e]
    rw [k] at a
    have u := (twist_tags tw k d a).2
    refine ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le (twist_bound u ?_)), u⟩
    intro C _ _ y
    obtain ⟨r,hr⟩ := g.slots
    obtain ⟨j,pos⟩ := white.positive r hr
    have : 0 < Badges.width C (r,j) := by
      have hn := u.pos
      rw [tags_width y, Pi.smul_apply, smul_eq_mul]
      positivity
    by_contra e
    simp [Badges.width, Finset.not_nonempty_iff_eq_empty.mp e] at this
  obtain ⟨n,_,h⟩ := pickIn _ H
  exact ⟨n,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
