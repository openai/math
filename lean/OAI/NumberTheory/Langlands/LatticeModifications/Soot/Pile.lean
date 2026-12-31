module

public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Coal
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Span

/-!
# Prices after replacement

The extra heat (`Oven`) yields lower bounds on cell and stack
costs for the repaired actor, and negligibility of left-emission
losses. Also the glazed test (Hall for a slim slab).
Compare `Kiln.TollCost`.

-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Soot

noncomputable section

open scoped Ac
open Dust Supply

open Kiln Vacuum Filter Needle Strings Stove

variable {I : Type} {U : UFrame I} {S : Shelf} {r : I → RateCard} {p : I → Stove}
  {d : Dial} {v : Volume} {s : ℕ} {X Y : Badges} {ar : Badges → ℕ+}
  {f : ∀ i, Repair (p i).g}
  {L : Face} {c : Cell Badge} {J : Finset Badges} {a : ℝ} {t : Tuning}

structure Test (S : Shelf) (ar : Badges → ℕ+) (s : ℕ) (L : Face) (c : Cell Badge)
    (a : ℝ) (t : Tuning) : Prop extends Strings.Fee S s L c a t where
  ok : ∀ j ∈ c.G, t.arity j = ar j

namespace Test

variable (g : Test S ar s L c a t)
include g

lemma cost_pos (y : Y ∈ c.G) : 0 < t.cost Y :=
  div_pos (g.grain_pos _ y) (by positivity)

lemma mono (j : J ⊆ c.G) : t.debt J ≤ t.debt c.G :=
  Finset.sum_le_sum_of_subset_of_nonneg j fun _ y _ => (g.cost_pos y).le

lemma pos : 0 < a :=
  lt_of_le_of_lt (Finset.sum_nonneg fun _ y => (g.cost_pos y).le) g.surplus

lemma fits : c.Fits S.inventory :=
  ⟨g.base.sub, fun _ y => Finset.mem_powerset.mpr (g.each _ y).sub, fun y => g.disj _ y⟩

lemma more (y : Y ∈ c.G) : Load S c.A (c.A ∪ Y) :=
  .one g.base.sub (g.each _ y).sub (g.lags _ y)

lemma rightward (j) : Load S c.A (right c.A c.G j) := g.more j.mates.mem

lemma used : ∀ j ∈ c.G, Used S (c.A ∪ j) :=
  fun _ y => (g.more y).used g.base

lemma price (y : Y ∈ c.G) : width (c.A ∪ Y) = ray L (a + t.width Y) := by
  rw [width_union (g.disj _ y), g.width_base, g.width_grains _ y]
  ext; simp only [Pi.add_apply, ray]
  split <;> simp

lemma sub (j : J ⊆ c.G) (n : J.Nonempty) : Test S ar s L ⟨c.A, J⟩ a t :=
  ⟨⟨g.base, g.slots, g.width_base, n,
    fun _ y => g.each _ (j y), fun _ y => g.width_grains _ (j y),
    fun _ y => g.lags _ (j y), fun _ y => g.disj _ (j y),
    fun _ y _ z => g.pairs (j y) (j z), fun _ y => g.grain_pos _ (j y),
    lt_of_le_of_lt (g.mono j) g.surplus⟩, fun _ y => g.ok _ (j y)⟩

lemma strings {x : Stove} {R : Repair x.g} {k} (h : Fired R S ar k) :
    StringsReady (x.A k) (send R k) t c.G := by
  intro j y
  rw [g.ok _ y]
  exact h.ready (g.fits.grains y)

end Test

lemma Test.step (g : Test S ar s L ⟨X, insert Y J⟩ a t) : Load S X (X ∪ Y) :=
  g.more (Finset.mem_insert_self ..)

lemma Test.apart (g : Test S ar s L ⟨X, insert Y J⟩ a t)
    (y : Y ∉ J) : ∀ j ∈ J, Disjoint Y j :=
  fun _ z => g.pairs (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem z)
    (by rintro rfl; contradiction)

structure Batch (U : UFrame I) (S : Shelf) (d : Dial) (r : I → RateCard)
    (v : Volume) (ar : Badges → ℕ+) (f : ∀ i, Repair (p i).g) : Prop where
  baked : Baked U S d r p v
  oven : Oven (era U p) S d (fun w => r w.1)
    (fun w => (p w.1).A w.2) (fun w => ((p w.1).h w.2).book) v
  live : ∀ᶠ i in U.f, Live (f i) S ar

abbrev ships (f : ∀ i, Repair (p i).g) (w : Kiln.Slice p) := send (f w.1) w.2

namespace Batch

variable (b : Batch U S d r v ar f)
include b

lemma fired : ∀ᶠ w in (era U p).f, Fired (f w.1) S ar w.2 :=
  U.eventually_bind.mpr (b.live.mono fun _ h => h.fired)

lemma emit (g : Test S ar s L c a t) (y : Y ∈ c.G) :
    Cap U (scale r c.A)
      (fun i => (p i).G.counter.loss ((f i).mill.emit c.A (c.A ∪ Y) c.G Y false)) 0 := by
  have h : Cap (era U p) (span p r c.A)
      (fun w : Kiln.Slice p => w.gear.c.counter.loss
        ((ships f w).emit c.A (c.A ∪ Y) c.G Y false)) 0 := by
    intro ε hε
    filter_upwards [b.fired,
      b.oven.emit g.base (g.each _ y) (g.lags _ y) (g.disj _ y) _ hε] with w hw he
    rw [zero_add, div_le_iff₀ (scale_pos _), mul_comm]
    exact he _ hw.solid _ (g.strings hw Y y) _ g.fits.grains y
  exact h.descend (Cap.add_zero (b.baked.tiny (.unary g.base))
      (b.baked.error g.base (g.more y))) scale_pos <|
    b.live.mono fun _ hb => hb.emit (.unary g.base) g.fits.grains (g.used _ y) (g.disj _ y)

lemma cell (g : Test S ar s L c a t) :
    Floor U (scale r c.A) (fun i => (p i).G.counter.cost ((f i).mill.cell c).d)
      (cold (curve v s L) c.G a t) := by
  have h : Floor (era U p) (span p r c.A)
      (fun w : Kiln.Slice p => w.gear.c.counter.cost ((ships f w).cell c).d)
      (cold (curve v s L) c.G a t) := by
    refine .of_forall fun z l => .of_eventually (fun _ => scale_pos _) ?_
    filter_upwards [b.fired, b.oven.ice g.toFee _ (sub_pos.mpr l)] with w hw he
    change Kiln.Slice p at w
    specialize he _ hw.solid (g.strings hw)
    dsimp only [Chilled] at he
    rw [sub_sub_cancel] at he
    rw [le_div_iff₀ w.gear.c.pos, mul_comm, mul_comm z, ← mul_assoc]
    exact he.trans (w.gear.c.cost_mono _ le_top bot_le)
  exact h.descend (b.baked.errors g.base g.rightward) scale_pos <|
    b.live.mono fun _ hb => hb.cell g.fits (.unary g.base) g.used

lemma stack (g : Test S ar s L ⟨X, insert Y J⟩ a t) (y : Y ∉ J) :
    Floor U (scale r X) (fun i => (p i).G.counter.cost
      ((f i).mill.stack X (insert Y J) J Y)) (hot (curve v s L) J a t (t.width Y)) := by
  have h : Floor (era U p) (span p r X)
      (fun w : Kiln.Slice p => w.gear.c.counter.cost ((ships f w).stack X (insert Y J) J Y))
      (hot (curve v s L) J a t (t.width Y)) := by
    refine .of_forall fun z l => .of_eventually (fun _ => scale_pos _) ?_
    filter_upwards [b.fired, b.oven.coal g.toFee Y (Finset.mem_insert_self ..) _
      (sub_pos.mpr l)] with w hw he
    change Kiln.Slice p at w
    specialize he _ hw.solid (g.strings hw)
    let P := fun D => w.gear.c.W * span p r X w *
        (hot (curve v s L) D a t (t.width Y) - (hot (curve v s L) J a t (t.width Y)-z)) ≤
      w.gear.c.cost ⊤ ((ships f w).stack X (insert Y J) D Y) ⊥
    have e : P J := Eq.mp (congrArg P (Finset.erase_insert y)) he
    unfold P at e
    rw [sub_sub_cancel] at e
    rw [le_div_iff₀ w.gear.c.pos, mul_comm, mul_comm z, ← mul_assoc]
    exact e
  have two : ∀ j ∈ J, Load S X (X ∪ Y ∪ j) := fun j z =>
    let k : j ∈ insert Y J := Finset.mem_insert_of_mem z
    g.step.grow (g.each _ k).sub (g.lags _ k)
  have q : ∀ e, Load S X (right (X ∪ Y) J e) := fun e => two _ e.mates.mem
  exact h.descend (b.baked.errors g.base q) scale_pos <|
    b.live.mono fun _ hb => hb.stack g.fits (g.apart y) g.fits.grains (g.step.used g.base)
      (fun _ z => g.used _ (Finset.mem_insert_of_mem z)) (fun _ z => (two _ z).used g.base)

lemma glazed {R ε μ δ : ℝ} (hR : 0 < R) (he : 0 < ε) (hm : 0 < μ)
    (g : Test S ar s L c a t) (x : S.Unary s X) (k : S.Appends L c X)
    (ha : a ≤ R) (hx : UpTo R X) (hg : μ ≤ a - t.debt c.G) (l : 0 < δ) :
    ∀ᶠ w : Kiln.Slice p in (era U p).f, Slabs w.gear.g
      (fun h => Glazed w.gear (ships f w) (curve v s L) c X a t (scale r c.A w.1)
        h δ (scale r X w.1) ε (d.tol R ε μ)) := by
  filter_upwards [b.fired, b.oven.frost hR he hm g.toFee x k ha hx hg _ l] with w hw he
  exact he _ hw.solid (g.strings hw)

end Batch
end
end OAI.NumberTheory.Langlands.LatticeModifications.Soot
