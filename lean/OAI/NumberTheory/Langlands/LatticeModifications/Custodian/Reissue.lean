module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Writ
import OAI.NumberTheory.Langlands.LatticeModifications.Author.Alias
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Stock
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Wires
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Balance

/-!
# Reissuing a writ

We use cleared rather than full tenant receipts to obtain an interface
also supporting chipping gear across different epoch depths. For
purposes of merely reissuing a writ with new labels, we can replace
clearance by the simpler full payment condition. Indeed they coincide
at a live price with a little room.
-/

noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Mirror Epic Filter
open scoped Ac Topology
open Pillar (Orchard addC Button)

variable {S : Type*} {T : Type*} {I : Type}
  {U : UFrame I} {g : I → Gear}
  {X : Wire g} {σ : Type} {O : Orchard σ}

@[expose] public def stamped {g : Gear} {X : g.N} (a : S → T)
    (p : Account g S X) : Account g T X :=
  { p with stall := { p.stall with tag := fun z => a (p.stall.tag z) } }

def Ample (p : Crate U g S X) (a : S → ℝ) : Prop :=
  ∀ b, 0 ≤ b → b ≤ addC a 1 → p.Room b

lemma Ample.room {p : Crate U g S X} {a} (h : Ample p a) (nn : 0 ≤ a) : p.Room a :=
  h a nn fun _ => le_add_of_nonneg_right zero_le_one

lemma cleared_full {p : Crate U g O.S X} (hp : p.Healthy) (s : O.Sound) {x}
    (pay : ∀ b, p.Room b → O.weak x b → p.value b = O.pay x b)
    {a E} (room : Ample p a) (nn : 0 ≤ a) (l : O.Live x a)
    (h : p.Cleared (O.hot x) a E) : p.Full a E := by
  apply hp.full (room.room nn) h.pays
  intro ε hε
  obtain ⟨b, hot, le, up, near⟩ := s.hot_raise l.wide l.weak
    (lt_min zero_lt_one (half_pos hε))
  have rb := room b (nn.trans le)
    (fun i => (up i).trans (add_le_add le_rfl (min_le_left ..)))
  have lt : p.value b < p.value a + ε := by
    rw [pay b rb (s.hot_weak hot), pay a (room.room nn) l.weak]
    linarith [(lt_min_iff.mp (abs_lt.mp near).2).2]
  obtain ⟨F, low, full⟩ := h.obtain hp rb hot le
  filter_upwards [(full.limit hp rb).eventually (ge_mem_nhds lt)] with i hi
  refine le_trans ?_ hi
  exact div_le_div_of_nonneg_right (gap_anti_right (low i) _) (p.cash_pos _).le

lemma Register.Promising.funded {p : Register U g O.S X} {x L}
    (hp : p.Promising O L x) (s : O.Sound)
    {a} (room : Ample p.crate a) (nn : 0 ≤ a) (l : O.Live x a) {w}
    (h : p.Authorized O L x a w) : ∃ F, Author.Funded p L a F w := by
  obtain ⟨F, T, lease, c⟩ := h
  have light := Lease.light lease
  have healthy := hp.fiscal.special.healthy
  refine ⟨F, T, lease, cleared_full (healthy.wr light) s ?_ room nn l c⟩
  intro b rb weak
  exact (healthy.value_wr light rb).trans (hp.pay rb weak)

def redact (p : Register U g S X) (a : S → ℝ) : Register U g ℝ X :=
  ⟨fun i => stamped a (p.acct i)⟩

lemma funded_redact (p : Register U g S X) (a : S → ℝ) (r : ℝ) (L F w) :
    Author.Funded p L (r • a) F w ↔ Author.Funded (redact p a) L (r • id) F w := by
  have west : Author.Faces p.crate (r • a) (redact p a).crate (r • id) :=
    fun n => ⟨n, .of_forall fun _ => ⟨rfl, rfl, fun y hy => ⟨y, hy, rfl, rfl⟩⟩⟩
  have east : Author.Faces (redact p a).crate (r • id) p.crate (r • a) :=
    fun n => ⟨n, .of_forall fun _ => ⟨rfl, rfl, fun y hy => ⟨y, hy, rfl, rfl⟩⟩⟩
  have eq : p.crate.cash =ᶠ[U.f] (redact p a).crate.cash := .rfl
  exact ⟨((Author.Alias.both west east (Author.sized_of_eq eq)).portable p.send).funded,
         ((Author.Alias.both east west (Author.sized_of_eq eq.symm)).portable p.send).funded⟩

lemma Wallet.Braid.travel
    {M : Books g} {O' : Orchard σ}
    {p : Wallet U g O.S M} {p' : Wallet U g O'.S M}
    {a : O.Fee} {a' : O'.Fee} {ok : Badges → Prop} {L x}
    (s : O.Sound)
    (st : ∀ A, ok A → redact (p A) a = redact (p' A) a')
    (hp : ∀ A, ok A → (p A).Promising O L (x A))
    (room : ∀ A, ok A → Ample (p A).crate a) (nn : 0 ≤ a)
    {z} (l : O.Live z a)
    (r : ℝ) (lo : 0 < r) (hi : r ≤ 1) {n A w}
    (h : p.Braid O L x ok (r • z) (r • a) n A w) :
    p'.Braid O' L x ok (r • z) (r • a') n A w := by
  induction h with
  | @leaf A _ ok ink auth =>
    have low : 0 ≤ r • a := fun _ => mul_nonneg lo.le (nn _)
    have high : r • a ≤ a := fun _ => mul_le_of_le_one_left (nn _) hi
    have ample : Ample (p A).crate (r • a) := fun b bn le =>
      room A ok b bn (fun i => (le i).trans (add_le_add (high i) le_rfl))
    obtain ⟨F, hF⟩ := (hp A ok).funded s ample low (ink.symm ▸ l.smul s lo) auth
    rw [funded_redact, st A ok, ← funded_redact] at hF
    obtain ⟨T, lease, full⟩ := hF
    exact .leaf ok ink ⟨F, T, lease, Crate.Full.cleared full⟩
  | mul cat eq _ _ ih jh => exact .mul cat eq ih jh

namespace Period

open PIT Supply

variable {M : Machine I} {p : Lamps M} {s : Station I} {h : Holders p} {q : Period s h O}

@[expose] public def retag (q : Period s h O) (O' : Orchard σ)
    (book : Booklet h q.b O'.S) : Period s h O' where
  lit := q.lit
  D := q.D
  c := q.c
  b := q.b
  booklet := book
  W := q.W
  paint := q.paint

lemma Good.ample (g : q.Good) {a} (v : O.Valid a) :
    ∀ᶠ i in s.U.f, ∀ A, q.ok i A → Ample (q.wallet i A).crate a := by
  obtain ⟨r, _, up⟩ := g.sound.bounded v.mem
  filter_upwards [g.imprint.deep (max (r + 1) 0) (le_max_right ..)] with i hi A ok b bn le
  exact ⟨bn, _, hi _ ok, fun j =>
    ((le j).trans (add_le_add (up j) le_rfl)).trans (le_max_left ..)⟩

public theorem Writ.reissue {O' : Orchard σ} {book : Booklet h q.b O'.S}
    {z a a'} {B : I → Tokens} {x : Button M B}
    (r : q.Writ z a x)
    (g : q.Good) (l : O.Live z a)
    (eq : ∀ (A : Badges), A.slots = s.F.slots → ∀ i,
      stamped a (q.booklet.page A i) = stamped a' (book.page A i)) :
    (q.retag O' book).Writ z a' x := by
  obtain ⟨_, tr⟩ := g.trusted
  filter_upwards [r, tr, g.ample l.valid] with i r t room
  obtain ⟨y, sy, n, pos, h⟩ := r
  refine ⟨y, sy, n, pos, h.travel g.sound ?_ (fun _ => t.promising) room
    (l.valid.nonneg g.debit) l _ (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast pos))⟩
  intro A ok
  exact congrArg Register.mk (funext (eq A ok.slots))

end Period
end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
