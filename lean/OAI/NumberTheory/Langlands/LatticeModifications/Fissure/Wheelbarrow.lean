module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Cart
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Anchor
import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Vault
import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Fade
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spinner
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-! # Market comparison for signed words

Joint clearance reduces to the plain aisle. Insert the spectator
fee first, with passive tensor coordinate paid for by freeness.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure
open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I} {p : Lamps M}
variable {s : PIT.Station I} {w : Qty} {slots : Finset ℕ} {P Q : Plate p}
variable {K : Kite.Provider M}

private theorem Intent.base {A B : I → Tokens} {m}
    (h : Intent s w slots A B m) (stock : Stock s p slots) :
    ∀ᶠ i in s.U.f, ((M.book i).mul (A i) (B i) (crowd A B i)).IsIso := by
  filter_upwards [h.alloc, h.mark.allowed.valid, stock.split] with i e v k
  exact k _ _ e v

private theorem gap_le_zero {B : Bench} {l : Lamp B} {X : l.C} {U V : Sb X} (h : U ≤ V) :
    l.gap U V ≤ 0 := by
  have e : V.proj.push U ≤ ⊥ := by rwa [Mor.push_le_iff, Mor.pull_bot, Sb.ker_proj]
  let f : Mor 0 V.quot := 0
  refine (l.ν_sb_mono (e.trans (show ⊥ ≤ f.range from bot_le))).trans ?_
  rw [l.ν_range, ←l.ν_zero]
  exact l.ν_epic f.ker.proj_epic

private theorem beq_of_loss {X : ∀ i, (p i).C} {U V : ∀ i, Sb (X i)} {m}
    {Z : ∀ i, (p i).C} (h : PIT.Small s p m Z)
    (g : ∀ᶠ i in s.U.f, U i ≤ V i ∧ (p i).gap (V i) (U i) ≤ (p i).ν (Z i)) :
    Beq s p m U V :=
  ⟨Ble.tiny_of h (g.mono fun i a => div_le_div_of_nonneg_right
      ((gap_le_zero a.1).trans ((p i).ν_nonneg _)) ((s.s i).unit_pos _).le),
    Ble.tiny_of h (g.mono fun i a => div_le_div_of_nonneg_right a.2 ((s.s i).unit_pos _).le)⟩

private theorem board
    (a : Anchor s p K) (paid : Protected s K w P)
    (stock : Stock s p slots) (sale : Sale s w slots P Q)
    {A B m} (h : Intent s w slots A B m) (dry : ∀ᶠ i in s.U.f, (A i).Plain)
    {r : ∀ i, Slip M i} (rr : Auth s (crowd A B) r) :
    Beq s p m (fun i => P.signed i (crowd A B i) (r i))
      (fun i => market p i (A i) (B i) (Q.cut i (A i))) := by
  obtain ⟨u,uu⟩ := a.wealth.auth h.passive_nonneg
  obtain ⟨t,d⟩ := h.passive a.toAdjusted uu
  let D := crowd A (roots u)
  have ord : ∀ᶠ i in s.U.f, (D i).Plain :=
    (dry.and uu).mono fun _ ⟨x,y⟩ => x.union y.principal.plain
  obtain ⟨free,e⟩ := sale.plain _ _ _ t ord
  have tt : Auth s D (fun i => Slip.penny M i (D i)) :=
    ord.mono fun _ x => Slip.penny_valid x
  have z := d.fade a paid t.mark h.mark t.spare h.spare rr tt
  have penny : (fun i => P.signed i (crowd A (roots u) i) (Slip.penny M i (D i))) =
      fun i => P.cut i (crowd A (roots u) i) := by
    funext i
    change P.signed i (D i) _ = _
    rw [Plate.signed, Slip.penny_map]
    change ((p i).eye.map (aid _)).push (P.cut i (D i)) = P.cut i (D i)
    rw [Bench.Eye.map_aid, Mor.aid_push]
  rw [←penny] at e
  refine z.trans ((e.map _).trans (beq_of_loss (d.vanish a t.mark) ?_))
  filter_upwards [free, t.alloc, h.alloc, t.base stock, h.base stock,
    uu, d.fits.disj, d.join] with i f x y b c v m n
  exact passive_market (a.full i).bright x.disjoint y.disjoint b c
    (ticket_cat v) ⟨m,n⟩ _ f

theorem Sale.ticket
    (sale : Sale s w slots P Q) (stock : Stock s p slots)
    (a : Anchor s p K) (paid : Protected s K w P) :
    Single s w slots P Q := by
  intro A B m h r t rr tt
  obtain ⟨k,d⟩ := h.active a.toAdjusted tt
  obtain ⟨u,uu⟩ := a.wealth.auth k.nonneg
  have e := board a paid stock sale k (tt.mono fun _ z => z.principal.plain) uu
  refine (d.fade a paid k.mark h.mark k.spare h.spare rr uu).trans
    ((e.map _).slide ?_)
  filter_upwards [k.alloc, h.alloc, tt, d.fits.disj, d.join] with i x y v c b
  exact active_market (a.full i).bright x.disjoint y.disjoint
    (ticket_cat v) ⟨c,b⟩ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
