module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterDraft
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
# Receipt wealth

Using supply of rotors, produce supported slips, for any words
of nonnegative width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Insert
open scoped Ac

variable {B : Bench}

theorem exposes_bank {r} (h : B.S.Bank r) {Y D E : B.N}
    (f : Mor D (Y ⊗ₒ E)) (d : B.rank D = 1) (e : B.rank E = 1) :
    ∃ g, Exposes g f ∧ B.s.Supports r g := by
  obtain ⟨a,ha⟩ := B.iso_bank h (B.rank_unit.trans d.symm)
  obtain ⟨b,hb⟩ := B.iso_bank h (e.trans B.rank_unit.symm)
  refine ⟨cash f a.hom b.hom,⟨_,_,rfl,a.hom_isIso,b.hom_isIso⟩,ha.seq ?_⟩
  exact (B.s.supports_passive ..).seq ((hb.wl _).seq (B.s.supports_passive ..))

theorem turnedVia_bank (s : Spigot.Supply B.rank)
    {r} (h : B.S.Bank r) {Y X E : B.N}
    (f : Mor X (Y ⊗ₒ E)) (e : B.rank E = 1) :
    ∃ g, TurnedVia g f ∧ B.s.Supports r g := by
  obtain ⟨v,hv⟩ := s X
  obtain ⟨g,n,m⟩ := exposes_bank h (through f v.val) hv.rank
    (by rw [B.rank_tensor,e,hv.rank,mul_one])
  exact ⟨g,⟨e,v,hv,n⟩,m⟩

theorem turned_bank (s : Spigot.Supply B.rank)
    {r} (h : B.S.Bank r) (Y : B.N) :
    ∃ g : Coin B Y, Turned g ∧ B.s.Supports r g := by
  obtain ⟨g,n,m⟩ := turnedVia_bank s h (tRUnit Y).inv B.rank_unit
  exact ⟨g,⟨_,_,_,_,(tRUnit Y).hom_inv,n⟩,m⟩

variable {I : Type} {M : Machine I} {i : I}

theorem mint_bank (s : Spigot.Supply (M.bench i).rank)
    {r} (h : (M.bench i).S.Bank r) (A : Tokens) :
    ∃ g, Mint M i A g ∧ (M.bench i).s.Supports r g := by
  obtain ⟨g,n,m⟩ := turned_bank s h (M.V i A)
  exact ⟨g, .inl n, m⟩

theorem slip_bill (s : Spigot.Supply (M.bench i).rank)
    {r} (h : (M.bench i).S.Bank r) {A X} (a : Principal A X) :
    ∃ w : Slip M i, w.Valid A ∧ w.root = X ∧ (M.bench i).s.Supports r w.fee := by
  obtain ⟨g,n,m⟩ := mint_bank s h (A \ X)
  exact ⟨⟨_,_,g⟩,⟨a,rfl,n⟩,rfl,m⟩

theorem slip_bank (s : Spigot.Supply (M.bench i).rank)
    {r} (h : (M.bench i).S.Bank r) {A : Tokens} (a : 0 ≤ A.width) :
    ∃ w : Slip M i, w.Valid A ∧ w.Supported r := by
  obtain ⟨_,x⟩ := Tokens.has_principal a
  obtain ⟨w,b,_,c⟩ := slip_bill s h x
  exact ⟨w,b,c⟩

theorem ticket_spec (s : Spigot.Supply (M.bench i).rank)
    {r} (h : (M.bench i).S.Bank r) {A : Tokens} (a : 0 ≤ A.width) :
    (ticket M i r A).Valid A ∧ (ticket M i r A).Supported r :=
  Classical.epsilon_spec (slip_bank s h a)

theorem Office.file_valid (s : Spigot.Supply (M.bench i).rank)
    {A : Tokens} (a : 0 ≤ A.width) :
    (file M i A).Valid A := by
  obtain ⟨w,e,_⟩ := slip_bank s (M.bench i).S.bank_top a
  exact Classical.epsilon_spec (p := (·.Valid A)) ⟨w,e⟩

/-- Machine has annual rotor supply. -/
def Wealth (M : Machine I) := ∀ i, Spigot.Supply (M.bench i).rank

variable {s : Station I} {p : Lamps M} {x : Qty} {U : UFrame I} {a : Batch M.N}

theorem Foundation.wealth (h : Foundation s p) : Wealth M :=
  fun i => (h.furnished i).supply

theorem Anchor.wealth {B} (h : Anchor s p B) : Wealth M :=
  fun i => (h.full i).supply

def OnBook (U : UFrame I) (a : Batch M.N) :=
  ∀ᶠ i in U.f, ∀ j, 0 ≤ (word ((a i).term j)).width

theorem Shoal.onBook (h : Shoal s x a) (hx : 0 ≤ x) : OnBook s.U a := by
  obtain ⟨_,n,m⟩ := h.width
  filter_upwards [m,n.le] with i m n j using (hx.trans n).trans (m j).2.ge

theorem Swarm.onBook (h : Swarm s x a) : OnBook s.U a :=
  h.toShoal.onBook h.white.nonneg

theorem Clear.onBook {D} {p : Sheet M.N D} (h : Clear s p) (hx : 0 ≤ p.tag.width) :
    OnBook s.U p.box := by
  filter_upwards [h.term,h.approaches.le] with i m n j using (hx.trans n).trans (m j).2.ge

def Receipts.Supported (U : UFrame I) (w : Receipts M a) (r : Region M) :=
  ∀ᶠ i in U.f, ∀ j, (w i j).Supported (r i)

namespace Wealth
variable (g : Wealth M)
include g

theorem forms (h : OnBook U a) : Receipts.Valid U (Office.forms M a) :=
  h.mono fun i u j => Office.file_valid (g i) (u j)

theorem padlock_valid (h : OnBook U a) {r} (b : BankZone U r) :
    Receipts.Valid U (padlock r a) := by
  filter_upwards [h,b] with i h b j using (ticket_spec (g i) b (h j)).1

theorem padlock_supported (h : OnBook U a) {r} (b : BankZone U r) :
    Receipts.Supported U (padlock r a) r := by
  filter_upwards [h,b] with i h b j using (ticket_spec (g i) b (h j)).2

theorem file {A : I → Tokens} (h : ∀ᶠ i in s.U.f, 0 ≤ (A i).width) :
    Auth s A (fun i => Office.file M i (A i)) :=
  h.mono fun i w => Office.file_valid (g i) w

theorem auth {A : I → Tokens} (h : ∀ᶠ i in s.U.f, 0 ≤ (A i).width) :
    ∃ r : ∀ i, Slip M i, Auth s A r := ⟨_,g.file h⟩

end Wealth

theorem Swarm.forms (h : Swarm s x a) (g : Wealth M) :
    Receipts.Valid s.U (Office.forms M a) :=
  g.forms h.onBook

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
