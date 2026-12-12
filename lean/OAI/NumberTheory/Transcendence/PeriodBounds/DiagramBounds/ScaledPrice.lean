module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.OutputLayout
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.StaticCompilation


@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Arena RecoveryOrders Filter
open scoped Alphabet Topology

variable [Digit] [OperatorBounds] [Stabilize.{1,1}]
  {A : Arena} {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
  {r : RecoveryOrders G F S} [∀ X, WSpace (Dome F.C S X)]
  (h : r.Hot)
  {Y : Type} [Alphabet Y] [AddCommGroup Y]

section

variable {P : SeedTable} (d : SeedPreparation P Y)
include h

lemma RecoveryOrders.Hot.compare (hk : 1 < F.k) {g : r.Acts P} {x : G (Y × d.W)} {e : r.Cast → ℝ}
    (hx : r.Tracks g d.meal x e) {J : ℝ} (y : A Y)
    {δ : ℝ} (hy : dist x (d.serves G J y) / √(Real.log F.k) < δ) :
    ∀ᶠ c in r.season.L, dist (r.serve g d.meal c.n) (r.target d J c y) / uMac F.k c.n ≤
      e c / uMac F.k c.n + δ := by
  obtain ⟨a, ha, ea⟩ := hx
  have w := h.promises.dist_lim ha
    (h.promises.prod (r.season.plays_act (thaw G J y)) (h.plays_dress d.anc))
  filter_upwards [(w.div_const _).eventually (gt_mem_nhds hy)] with c hc
  have hu := uMac_pos hk c.n
  refine (div_le_div_of_nonneg_right
    (dist_triangle _ ((a c).val ⊠ r.restful c.n d.pile) _) hu.le).trans ?_
  rw [add_div]
  refine add_le_add (div_le_div_of_nonneg_right (ea c) hu.le) ?_
  rw [target, adorn, dist_pack_right, mac, div_mul_eq_div_div]
  exact hc.le

end

namespace SeedCompilation

variable {B : Type} {I : B → Type} {R : B → ℕ → Type}
  [Fintype B] [∀ b, Finite (I b)] {N : ℕ}
  {m : SampleProduct I R Y} {p : Seating.Plan R N} {d : SeedPreparation (p.inputsOf I) Y}
  {w : Stage} {room : Room}

include h

lemma Ordered.after [Arena.Facts]
    (o : Ordered w room F.k m p d) (hk : 1 < F.k) (hT : 0 ≤ w.T) (hJ : 0 ≤ w.J)
    {song : BlockStates I R A} (hc : Clear w F.k m.src song)
    {g : r.Acts (p.inputsOf I)} {e}
    (inputs : Basket.Lit I w.T w.J p room.t r g song e)
    {y : A Y} (hy : Caps 0 w.T y)
    {δ : ℝ} (hd : w.ε + dist (m.sample w.T song) y / √(Real.log F.k) < δ) :
    ∀ᶠ c in r.season.L,
      dist (r.serve g d.meal c.n) (r.target d w.J c y) / uMac F.k c.n ≤
        w.factor * (∑ z, e z c / uMac F.k c.n) + δ := by
  obtain ⟨x, hx, tx⟩ := o.cooks h hc inputs
  simp_rw [← Finset.sum_div, ← mul_div_assoc]
  apply h.compare d hk tx
  have hz : Caps 0 w.T (m.sample w.T song) :=
    ((m.src.caps_emit hT hc.tune).gradeK m.pat.good_left).gradeQ m.pat.good_right
  have hr := Real.sqrt_pos.mpr (Real.log_pos hk)
  refine (div_le_div_of_nonneg_right
    (dist_triangle x (d.serves G w.J (m.sample w.T song)) _) hr.le).trans_lt ?_
  rw [add_div]
  apply lt_of_le_of_lt _ hd
  refine add_le_add ((div_le_iff₀ hr).mpr hx) ?_
  rw [SeedPreparation.serves, SeedPreparation.serves, dist_pack_right, dist_thaw G hJ hz hy]

end SeedCompilation
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
