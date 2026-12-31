module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Roof
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Roast.Stew

/-!
# A tray of point jobs and their ceiling

For two-temperature insertion, it suffices that masked coupons recover
the total rent less the marked simplex, at a slightly reduced price. We
slacken the skipped price range. Discount error is outside this lemma.

For the deep rent calculation at a single point, we use the same bidiagonal
upper/lower method, now with no loss on slopes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Topology
open scoped Ac
variable {I : Type} [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}] {U : UFrame I}
  {sites : I → Type} {c : Capsule C sites}
  {hc : c.Valid U} {v : Viewport U}

namespace Lease.Roof

variable {L : Lease c} (h : L.Roof hc v)
  {d : ℝ} (hd : 0 < d)
include h hd

local notation "B" => L.box hc v d

lemma drop (a : ℝ) {t} (ht : 0 ≤ t) :
    lower t (B a) = B (a - t/d) := by
  have e : (a - (a - t/d))*d = t := by rw [sub_sub_cancel, div_mul_cancel₀ _ hd.ne']
  exact (congrArg (lower · (B a)) e.symm).trans
    ((h.has hd a).lower_box (e.symm ▸ ht))

lemma tail {a} (ha : 0 ≤ a) : TailLE (B a) ⊥ (L.r a) := by
  intro t ht
  rw [clip_eq_gap,sup_bot_eq,h.drop hd _ ht.le]
  refine (h.cost hd ha (sub_le_self _ (div_nonneg ht.le hd.le))).trans ?_
  rw [sub_sub_cancel,div_mul_cancel₀ _ hd.ne']

lemma add {a b} (hab : a ≤ b) :
    rk (B a) + clip (B b) ⊥ ((b-a)*d) = rk (B b) := by
  rw [clip,gap,inf_bot_eq,gap,inf_bot_eq,
    (h.has hd b).lower_box (mul_nonneg (sub_nonneg.mpr hab) hd.le)]
  ring


lemma paid_by {j : ℝ} (hj : 0 < j)
    (earn : ∀ a b z, 0 < a → a < b → b < z → z ≤ j →
        (z-b)*d*L.r a ≤ clip (B z) ⊥ ((z-b)*d)) :
    L.Paid hc v d j := by
  have step : ∀ x y, 0 ≤ x → x < y → y ≤ j →
      rk (B x) + d*((y-x)*L.r x) ≤ rk (B y) := by
    intro x y hx hy hle
    rw [mul_left_comm d, ← mul_assoc, ← h.add hd hy.le]
    apply add_le_add le_rfl
    rcases hx.eq_or_lt with rfl|hx
    · have e : Tendsto (fun b => (y-b)*d*L.r 0) (𝓝[>] (0 : ℝ)) (𝓝 ((y-0)*d*L.r 0)) :=
        (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
      apply le_of_tendsto e
      filter_upwards [Ioo_mem_nhdsGT hy] with b hb
      obtain ⟨a,p,l⟩ := exists_between hb.1
      refine le_trans ?_ ((earn a b y p l hb.2 hle).trans (clip_mono _ _ <|
        mul_le_mul_of_nonneg_right (sub_le_sub_left hb.1.le _) hd.le))
      exact mul_le_mul_of_nonneg_left (h.mono Set.self_mem_Ici p.le p.le)
        (mul_nonneg (sub_nonneg.mpr hb.2.le) hd.le)
    apply le_of_tendsto (((h.continuous.tendsto x).mono_left (show 𝓝[<] x ≤ _ from nhdsWithin_le_nhds)).const_mul _)
    filter_upwards [Ioo_mem_nhdsLT hx] with a ha
    exact earn a x y ha.1 ha.2 hy hle
  have dyad (n : ℕ) : ∀ x y, 0 ≤ x → x < y → y ≤ j →
      rk (B x) + d*(∫ t in x..y, L.r t) ≤
        rk (B y) + (2:ℝ)⁻¹ ^ n * (d*(y-x)*(L.r y-L.r x)) := by
    induction n with

    | zero =>
      intro x y hx hy hle
      have e : (∫ t in x..y, L.r t) ≤ (∫ _ in x..y, L.r y) :=
        intervalIntegral.integral_mono_on hy.le (h.continuous.intervalIntegrable ..)
          intervalIntegrable_const fun _ ht => h.mono (hx.trans ht.1) (hx.trans hy.le) ht.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at e
      linarith only [step _ _ hx hy hle,mul_le_mul_of_nonneg_left e hd.le]
    | succ n ih =>
      intro x y hx hy hle
      have l : x < (x+y)/2 := by linarith
      have r : (x+y)/2 < y := by linarith
      rw [pow_succ, ← intervalIntegral.integral_add_adjacent_intervals
        (h.continuous.intervalIntegrable x ((x+y)/2)) (h.continuous.intervalIntegrable _ y)]
      linarith only [ih _ _ hx l (r.le.trans hle),ih _ _ (hx.trans l.le) r hle]
  apply h.paid hd hj.le
  have t : Tendsto (fun n : ℕ => (2:ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have e := ge_of_tendsto'
    ((t.mul_const _).const_add _) (fun n => dyad n _ _ le_rfl hj le_rfl)
  simpa [Lease.box_free (d := d) (j := 0) (by simp),Snapshot.rk_bot] using e
end Lease.Roof

omit [GenericKit] [Serre.Available] in
private lemma lower_finset_sup {A ι : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
    (s : Finset ι) (f : ι → A) (t : ℝ) : lower t (s.sup f) = s.sup fun i => lower t (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact le_bot_iff.mp (lower_le t ⊥)
  | insert i s hi ih => rw [Finset.sup_insert,lower_sup,ih,Finset.sup_insert]

namespace Point.Cool

variable {ι : Type} [Fintype ι]

def vault (L : ι → Lease c) (hc : c.Valid U) (v : Viewport U) (d j : ℝ) :=
  Finset.univ.sup fun i => (L i).box hc v d j

lemma vault_one [Unique ι] (L : ι → Lease c) (d j : ℝ) :
    vault L hc v d j = (L default).box hc v d j := by simp [vault]

lemma refund {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
    {L : ι → Lease c} (roof : ∀ i, (L i).Roof hc v)
    (q : (c.sound v).Pic (c.bus v) → A)
    {d h K m loss : ℝ} (hd : 0 < d) (hh : 0 ≤ h) (hk : 0 < K)
    (rent : (∑ i, (L i).r K) ≤ m)
    (earn : ∃ᶠ z in 𝓝[>] (0 : ℝ), ∃ δ > (0 : ℝ),
      δ * (m - loss) ≤ clip (q (vault L hc v z (K-h/d))) ⊥ δ)
    {x} (le : x ≤ vault L hc v d K) :
    Roast.Refund q x h m loss := by
  refine ⟨_,le,TailLE.mono ?_ rent,?_⟩
  · classical
    unfold vault
    generalize (Finset.univ : Finset ι) = s
    induction s using Finset.induction_on with
    | empty => simpa using tailLE_of_le (le_refl (⊥ : (c.sound v).Pic (c.bus v)))
    | insert i s hi ih => simpa [hi] using ((roof i).tail hd hk.le).sup ih
  intro b hb
  obtain ⟨z,e,hz⟩ := (earn.and_eventually
    (eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_min hd (div_pos hb.1 hk))))).exists
  refine ⟨_,Finset.sup_le (fun i hi => ?_), ?_, e⟩
  · refine ((roof i).radial hz.1 ((lt_min_iff.mp hz.2).1.le) _).trans ?_
    rw [← (roof i).drop hd _ hh]
    exact lower_mono _ (Finset.le_sup (f := fun i => (L i).box hc v d K) hi)
  · rw [lower_finset_sup]
    refine le_bot_iff.mp (Finset.sup_le (fun i _ => ?_))
    rw [(roof i).drop hz.1 _ hb.1.le,Lease.box_free]
    rw [sub_mul,div_mul_cancel₀ _ hz.1.ne',mul_comm]
    exact sub_nonpos.mpr
      ((mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg hh hd.le)) hz.1.le).trans
        ((lt_div_iff₀ hk).mp (lt_min_iff.mp hz.2).2).le)
end Point.Cool
end OAI.NumberTheory.Langlands.LatticeModifications
