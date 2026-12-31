module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Toll
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove.IndoorGate

/-!
# Fee costs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln
open Filter Topology Supply Vacuum Dust
open scoped Ac

variable {I : Type} {U : UFrame I} {S : Shelf} {r : I → RateCard} {p : I → Stove}
  {d : Dial} {v : Volume} {s : ℕ} {X Y Z : Badges}
variable {L : Face} {c : Cell Badge} {J : Finset Badges} {a g : ℝ}

lemma yield_gt (J : Finset Badges) {x y : ℝ} (h : y < x) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ y < yieldRate J δ x := by
  have q : Continuous (fun δ => yieldRate J δ x) :=
    (continuous_const.sub continuous_id).mul
      (continuous_const.sub (continuous_const.mul continuous_id))
  have w : ∀ᶠ δ in 𝓝[>] (0:ℝ), y < yieldRate J δ x :=
    q.continuousWithinAt.eventually (lt_mem_nhds (by simpa [yieldRate]))
  have t : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  have v : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ≤ 1 := mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)
  exact (t.and (v.and w)).exists

lemma Floor.of_yield (J : Finset Badges) {x} {u f : I → ℝ} (hu : ∀ i, 0 < u i)
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ᶠ i in U.f, yieldRate J δ x * u i ≤ f i) :
    Floor U u f x := by
  refine .of_forall fun _ l => .of_eventually hu ?_
  obtain ⟨δ,a,g,k⟩ := yield_gt J l
  exact (h δ a g).mono fun i z => (mul_le_mul_of_nonneg_right k.le (hu i).le).trans z

namespace Baked

variable (b : Baked U S d r p v)
include b

variable [ChartKit] [SemiRotorKit.{0,0}]

lemma gold : ∀ᶠ w : Slice p in (era U p).f, w.chart.mill.Gold w.gear S.inventory :=
  U.eventually_bind.mpr (b.burns.mono fun _ hb => hb.gold)

variable [Mirror.BoardKit]

lemma cell (f : S.Fee s L c a g) :
    Floor U (scale r c.A) (fun i => (p i).G.counter.cost ((p i).g.mill.cell c).d)
      (iceScore (curve v s L) c.G a g) := by
  have w : Floor (era U p) (span p r c.A)
      (fun w : Slice p => w.gear.c.counter.cost (w.chart.mill.cell c).d) (iceScore (curve v s L) c.G a g) := by
    refine .of_yield c.G (fun _ => scale_pos _) ?_
    intro δ hd hd'
    filter_upwards [b.gold,b.steam.ice f δ hd] with w gold ice
    change Slice p at w
    have cost := Ice.heat ice gold (fee_fits f).grains hd.le hd' w.gear.c.pos.le le_rfl (unit_pos ..).le
    rw [le_div_iff₀ w.gear.c.pos,mul_comm,mul_comm _ (span p r c.A w),← mul_assoc]
    exact cost.trans (w.gear.c.cost_mono _ le_top bot_le)
  exact w.descend (b.errors f.base (fee_right f)) scale_pos
    (b.burns.mono fun _ hb => hb.cell (fee_fits f) (.unary f.base) (fee_used f))

lemma stack (f : S.Fee s L ⟨X, insert Y J⟩ a g) (y : Y ∉ J) :
    Floor U (scale r X) (fun i => (p i).G.counter.cost
      ((p i).g.mill.stack X (insert Y J) J Y)) (coalScore (curve v s L) J a g) := by
  have w : Floor (era U p) (span p r X)
      (fun w : Slice p => w.gear.c.counter.cost (w.chart.mill.stack X (insert Y J) J Y))
      (coalScore (curve v s L) J a g) := by
    refine .of_yield J (fun _ => scale_pos _) ?_
    intro δ hd hd'
    have yy : Y ∈ insert Y J := Finset.mem_insert_self ..
    filter_upwards [b.gold,b.steam.coal f Y yy δ hd] with w gold coal
    change Slice p at w
    have cost := Coal.heat (y := ⟨Y,yy⟩) coal gold (fee_fits f).grains hd.le hd' (unit_pos ..).le
    rw [le_div_iff₀ w.gear.c.pos,mul_comm,mul_comm _ (span p r X w),← mul_assoc]
    dsimp only at cost
    rw [Finset.erase_insert y] at cost; exact cost
  have q : ∀ e, Load S X (Stove.right (X ∪ Y) J e) :=
    fun e => fee_two f _ e.mates.mem
  refine w.descend (b.errors f.base q) scale_pos ?_
  exact b.burns.mono fun _ hb => hb.stack (fee_fits f) (fee_apart f y)
    (fee_fits f).grains ((fee_step f).used f.base)
    (fun _ z => fee_used f _ (Finset.mem_insert_of_mem z))
    (fun _ z => (fee_two f _ z).used f.base)

end Baked
end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
