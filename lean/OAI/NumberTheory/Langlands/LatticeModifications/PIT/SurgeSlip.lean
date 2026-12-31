module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dyed
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Anchor
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Calm
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bidder
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StillJoin
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase

import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Slipping patient trims

On path, tickets for shrinking words carry residual width zero.
If a patient root-coin starts the payment, apply calm there; adding
the residual fee still gives a surge.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter Topology
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}

theorem Surge.extra (k : ∀ i, (p i).Good)
    {r : ℝ} (r0 : 0 ≤ r)
    {B C D : ℕ → I → Tokens}
    {f : ∀ n, Coins M (B n)} {g : ∀ n, Coins M (C n)}
    (u : Surge s p f) (v : Surge s p g)
    (e : ∀ᶠ n in atTop, ∀ᶠ i in s.U.f, CatWords (B n i) (C n i) (D n i))
    (b : ∀ᶠ n in atTop, ∀ᶠ i in s.U.f, Box s.F (s.K i) r (B n i)) :
    Surge s p (fun n i => f n i ≫ₐ put M i _ _ (D n i) (g n i)) := by
  intro R ε h t
  filter_upwards [u _ _ h (half_pos t),v _ _ (add_pos_of_pos_of_nonneg h r0) (half_pos t),e,b]
    with n u v e b
  filter_upwards [u,v,e,b] with i u v e b
  simpa using u.extra (k i) e v b

theorem Calm.creditStill (h : Calm s p)
    {Y} {g : Coins M Y} (a : Credit s g) : Still s p g := by
  refine h.mint a.allowed ⟨fun _ _ => rfl,?_,?_,?_⟩ a.mint
  · exact a.zero.mono fun i e _ _ => by rw [e]; rfl
  · exact a.zero.mono fun _ e => e.ge
  · exact tendsto_const_nhds.congr' (EventuallyEq.symm a.zero)

theorem Calm.ticket (h : Calm s p) (a : s.Adjusted) (k : ∀ i, (p i).Good)
    {r : Region M} {x : ℕ → Qty} {Y : ℕ → I → Tokens} {m : ℕ → I → Marker}
    {f : ∀ n : ℕ, Coins M (roots r (Y n))}
    (b : BankZone s.U r) (w : Wealth M)
    (z : ∀ᶠ n in atTop, Dyed s (x n) (Y n) (m n))
    (t : Tendsto x atTop (𝓝 0))
    (u : ∀ᶠ n in atTop, Patient s p (m n) (f n)) :
    Surge s p (fun n i => f n i ≫ₐ (tins r (Y n) i).map (Y n i)) := by
  have valid : ∀ᶠ n in atTop, Auth s (Y n) (tins r (Y n)) :=
    z.mono fun _ g => (g.slip w b).mono fun _ l => l.1
  have sz : ∀ d > 0, ∀ᶠ n in atTop, Pool s (m n) (roots r (Y n)) d := by
    refine pool_shrinking ?_ t
    filter_upwards [z,valid] with n z v
    have ⟨d,_⟩ := z.root a v
    exact ⟨d.toMark,d.current⟩
  refine Surge.extra (g := fun n i => (tins r (Y n) i).fee)
    k zero_le_one (h.patient sz u) ?_ ?_ ?_
  · intro R ε l q
    filter_upwards [z,valid] with n z v
    exact h.creditStill (v.credit z.allowed z.spare) R ε l q
  · filter_upwards [z,valid] with n z v
    filter_upwards [v.join,(v.fits z.toMark).disj] with i e d
    exact ⟨d,e⟩
  · filter_upwards [sz 1 zero_lt_one] with n ⟨_,_,j⟩
    exact j.mono fun _ x => x.1.toBox

theorem patient_of_bids {r : Region M} {Y : I → Tokens} {m : I → Marker}
    {U : ∀ i, (p i).Cut (M.V i (Y i))} {d : I → ℝ}
    {g : ∀ i, TokenBid (M.V i (Y i))}
    (floor : unitFloor s p) (k : ∀ i, (p i).Good)
    (u : ∀ᶠ i in s.U.f, (g i).Paid (p i) (U i) (r i) ∧ (g i).loss (p i) (U i) ≤ d i)
    (tall : Ble s p m (fun _ => ⊤) U)
    (t : Tendsto (fun i => d i / s.unit m i) s.U.f (𝓝 0)) :
    Patient s p m (fun i => (g i).coin) := by
  refine patient_of_trim floor k (fun i => (g i).trim) (u.mono fun _ h => h.1.2.1) ?_
  have top : Tendsto (fun i => (p i).gap ⊤ (U i) / s.unit m i) s.U.f (𝓝 0) := tall
  have c := top.add t
  rw [add_zero] at c
  refine squeeze_zero' (.of_forall fun i =>
    div_nonneg ((p i).ν_nonneg _) ((s.s i).unit_pos _).le) ?_ c
  filter_upwards [u] with i h
  rw [← add_div,Lamp.gap_top]
  exact div_le_div_of_nonneg_right
    (((g i).coker_le (k i) h.1).trans (add_le_add le_rfl h.2)) ((s.s i).unit_pos _).le

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
