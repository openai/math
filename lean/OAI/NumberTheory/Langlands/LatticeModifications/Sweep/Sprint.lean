module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Dash
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Current
public import OAI.NumberTheory.Langlands.Probe.Funding
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Hook.HookUp
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Budget
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Balance
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Cable.Live.SmoothCable

/-!
# Dash guarantee
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

variable [Probe.PricingAPI] [Probe.FundingAPI] [CurrentAPI] [FlexAPI]

theorem dashAPI : DashAPI := by
  constructor
  intro r ok
  obtain ⟨b, book⟩ := book_exists r.G.d
  choose K k current using
    fun n => CurrentAPI.supply r.G.d ok.2.1 (r.G.label n) (r.k n) (ok.2.2 _)
  have kp (n) : 1 ≤ K n := le_trans (by norm_num) (k n)
  choose c c1 fare using fun n => FlexAPI.fee r.G b n (kp n)
  obtain ⟨C, upper⟩ := ((Set.finite_Iio r.size).image c).bddAbove
  refine ⟨max C 1, le_max_right .., ?_⟩

  intro n X Y cab σ F S β x y live report prompt hook

  have le : c n ≤ max C 1 := (upper (Set.mem_image_of_mem _ prompt.in_range)).trans
    (le_max_left ..)
  obtain ⟨xi, _, xr⟩ := x
  have hx : b.Seat r.G X.slot := ⟨xr.budget book, xi⟩
  have hy : b.Seat r.G Y.slot := ⟨report.budget book, y.1⟩
  obtain ⟨π,L,hL,seat,load⟩ := hook.up hx
  have sm := live.smooth xr.prices report.prices seat prompt.small r.G
  have kd : K n ≤ K n * L := le_mul_of_one_le_right (zero_le_one.trans (kp _)) hL
  refine ⟨sm, K n * L, zero_lt_one.trans_le ((kp n).trans kd), ?_⟩


  have glide := sm.glides seat.exact le_rfl (k n)
  obtain ⟨start,step⟩ := current n hL prompt.label live prompt.fits xr.prices report seat
  constructor
  · intro T U α route
    exact (fare n hx hy glide kd (Passes.transmits (start α route) n)).1.inflate
      (zero_lt_one.trans_le (c1 n)) le le_rfl
  intro η nonneg lock seed
  have ty : r.G.label n ≤ cab.y := prompt.label ▸ live.ty
  have yt : cab.y ≤ r.G.label n + 1 := by
    rw [← prompt.label]
    exact_mod_cast prompt.fits.2.trans (add_le_add le_rfl r.w.le)
  unfold Cable.Locked at lock
  obtain ⟨bare,g,pg,pass,v⟩ := step β load nonneg (lock.expand nonneg)
  have trust := xr.prices.trusted hx.toAllows (r.z (n+1)) (X.stand r (n+1)) nonneg pg
  have flex : Flex r.G n (X.port r (n+1)) (Y.port r n) (c n) (K n * L) η β cab.y :=
    (fare n hx hy glide kd (pass.transmits n)).2 β ty yt seed bare nonneg pg
    ⟨trust.toTestLaw, fun _ _ => le_rfl, v⟩
  suffices fl : Flex r.G n (X.port r (n+1)) (Y.port r n) (max C 1) (K n * L) η β cab.y from
    ⟨fl.advance xi (report.exact _) seed, fl⟩
  intro i e h A t M hit B a f tr miss
  exact (flex t hit tr miss).mono (mul_le_mul_of_nonneg_right le
    (add_nonneg t.e_nonneg (mul_nonneg nonneg t.h_nonneg))) le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
