module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Blot
import OAI.NumberTheory.Langlands.FundamentalCurve.Reink
import OAI.NumberTheory.Langlands.FundamentalCurve.Slip
import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Stroke
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Supplying the blot

Letterpress with widths tending to infinity.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Camp.Vat

open ArithmeticIntersections Arith WireClass
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    {W : WireClass R} {U : R.wires.Sub} {l : t.Label G} {s : Sample P G}
    {w : ℝ} {b : Profile G} (v : Vat W U l s w b)
    {a c : W.book U}

local notation "Q" => W.quill U
local notation "S" => W.deck U

open Filter
open scoped Topology

variable (x : W.space U)

include v in
theorem wider {u : ℝ} (le : w ≤ u) : Vat W U l s u b :=
  ⟨v.camp, v.camp.lamp.valid.gmono v.ok le, v.broad.trans_le le⟩

private theorem full (u : ℕ → ℝ) (tu : Tendsto u atTop atTop)
    (p : ℕ → (Q).Ink) (g : ∀ n, Quill.Stroke (p n) (v.blot x))
    (fast : ∀ n a k, Jet.SlopeLower (W.sheet U a) (W.printCut U a) k →
      l.portage b k < u n → ((g n).give a).Epic) (a : W.book U) :
    Tendsto (fun n => (len _).rk ((g n).give a)) atTop (𝓝 (len _ ((v.blot x).L a))) := by
  apply tendsto_order.2
  refine ⟨fun r hr => ?_, fun r hr => .of_forall fun _ => ((len _).rk_le_tgt _).trans_lt hr⟩
  rw [blot_size] at hr
  have mp := v.camp.lamp.mult_pos
  rcases (mul_nonneg mp.le (Profile.mass_nonneg b)).eq_or_lt with m|m
  · rw [← m, zero_mul] at hr
    exact .of_forall fun _ => hr.trans_le ((len _).rk_nonneg _)

  obtain ⟨c,f,sf,gt,k,hk⟩ := v.camp.lower a ((div_lt_iff₀' m).mpr hr)
  filter_upwards [tu.eventually (eventually_gt_atTop (l.portage b k))] with n hn
  refine lt_of_lt_of_le ?_ ((len _).rk_seq_le_right (((S).film x).map ((p n).L.map f)) _)
  rw [(g n).natural f, (len _).rk_epic_seq (fast n c k hk hn)]
  have mono : ((v.blot x).L.map f).Monic := v.drip_monic x sf
  rwa [(len _).rk_monic mono, blot_size, ← div_lt_iff₀' m]

theorem supply [TotalKit R] : Nonempty (Quill.Supply (v.blot x) t.mult) := by
  let u (n : ℕ) := w + n
  have le n : w ≤ u n := le_add_of_nonneg_right (by positivity)
  have tu : Tendsto u atTop atTop :=
    tendsto_atTop_add_const_left atTop w tendsto_natCast_atTop_atTop
  let p := v.camp.well (fun n => v.nn.trans (le n)) tu
  choose g fast using fun n => v.revert (v.wider (le n)) (le n) x
  exact ⟨p, g, v.full x u tu p.ink g fast⟩

include v in
theorem cost [TotalKit R] [IntervalAPI] (M) [IsTorsion M] :
    (S).through (S) l s x 0 b M ≤ (S).H.deg M := by
  obtain ⟨a,c,f,r,hx,he⟩ := Quill.printed_over v.camp.toBody.valid.generates M
  obtain ⟨p⟩ := v.supply x
  obtain ⟨h,e⟩ := v.drip_rightExact x hx he
  apply le_of_mul_le_mul_left _ v.camp.lamp.mult_pos
  rw [v.camp.lamp.width v.ok, ← x.len_rep]
  have t := p.price ((S).film_exact x).rightExact ((S).film_size x) f hx he
    ((v.drip x).map r) h.seq_eq_zero
  erw [(len _).rk_epic e] at t
  exact t

end OAI.NumberTheory.Langlands.FundamentalCurve.Camp.Vat

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

theorem campBudget [IntervalAPI] (tk : ∀ R, TotalKit R) : CampBudget where
  paid h _ _ ok x M _ :=
    Camp.Vat.cost ⟨h, Lantern.broad ok, lt_add_of_pos_right _ one_pos⟩ x M

end OAI.NumberTheory.Langlands.FundamentalCurve
