module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Warm
import Mathlib.Data.ZMod.Basic

/-!
# Typed literals and their tap deals

A beam has a controlled resource set and is unconditionally
localized by the rears in every laboratory. We can allocate a
fresh beam of any finite alphabet on a sector. Taps on beams have
uniform budget bounds using just sector sizes; this is especially
important when the residual loss must not depend on intermediate
temperatures.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open MT Analysis.Langlands.Square Filter
open Real hiding Angle

/-- Purely typed literal. -/
structure Beam (W : Web) (s : Set ℕ) (r : Cut) {X : Type} (x : Ω → X) : Prop where
  uses : Uses s x
  typed (i) (m : Model (W.B i)) : m.TypeOn r x

variable {W : Web} {s t : Set ℕ} {r : Cut} {X Y Z : Type}
  {x : Ω → X} {y : Ω → Y}

namespace Beam

lemma mono (bx : Beam W s r x) (hst : s ⊆ t) : Beam W t r x :=
  ⟨bx.uses.mono hst,bx.typed⟩

lemma map (bx : Beam W s r x) (e : X → Y) :
    Beam W s r (fun a => e (x a)) :=
  ⟨bx.uses.map _,fun i m => (bx.typed i m).map _⟩

variable [Calibrated W]

lemma widen (bx : Beam W s r x) {r' : Cut} (hr : MeasurableSet r)
    (hr' : MeasurableSet r') (h : r ⊆ r') :
    Beam W s r' x :=
  ⟨bx.uses, fun i m => (bx.typed i m).mono_ae hr hr' (Eventually.of_forall (fun _ e => h e))⟩

lemma const (a : X) : Beam W s r (fun _ => a) :=
  ⟨ReadsOnly.const _,fun _ m _ _ => m.tap_const ..⟩

lemma zero [Zero X] : Beam W s r (0 : Ω → X) := const _

lemma pair (bx : Beam W s r x) (by' : Beam W s r y) (hr : Region r) :
    Beam W s r (fun a => (x a,y a)) :=
  ⟨bx.uses.pair by'.uses,fun i m => (bx.typed i m).pair (by'.typed i m) hr⟩

lemma map₂ (bx : Beam W s r x) (by' : Beam W s r y)
    (hr : Region r) (e : X → Y → Z) :
    Beam W s r (fun a => e (x a) (y a)) :=
  (bx.pair by' hr).map (Function.uncurry e)

lemma add [Add X] {y} (bx : Beam W s r x) (by' : Beam W s r y)
    (hr : Region r) :
    Beam W s r (x+y) := bx.map₂ by' hr (· + ·)

lemma sub [Sub X] {y} (bx : Beam W s r x) (by' : Beam W s r y)
    (hr : Region r) :
    Beam W s r (x-y) := bx.map₂ by' hr (· - ·)

lemma combines (hr : Region r) : Combines (Beam W s r) :=
  ⟨const,map,fun hx hy => hx.pair hy hr⟩

lemma univ (hx : Uses s x) : Beam W s Set.univ x := by
  refine ⟨hx,fun _ m h _ => ?_⟩
  simpa [patch] using m.tap_zero hx

lemma leaf (hr : Region r) (X : Type) [AddCommGroup X] [Finite X] {j} (hj : j ∈ s) :
    Beam W s r (MT.leaf j r X) :=
  ⟨uses_leaf hj,fun _ m => m.typeOn_leaf j hr X⟩

end Beam

lemma log_range_le (x : Ω → X) [Finite X] :
    log (Nat.card (Set.range x)) ≤ log (Nat.card X) :=
  log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective))

def tap (W : Web) (p : Profile) (x : Ω → X) (fee : ℝ) : Deal W :=
  .plain (fun _ m => m.Tap p x) fee

lemma Beam.good [Calibrated W] (bx : Beam W s r x) (hr : MeasurableSet r)
    {p : Profile} (hp : IsTap p) (hn : ∀ᵐ a ∂ω, 0 ≤ p a)
    {L : ℝ} (hL : log (Nat.card (Set.range x)) ≤ L) :
    (tap W p x (L * charge W.δ p r)).Good s := by
  refine Deal.good_plain (fun _ => UsesCtx.tap hp bx.uses)
    (Calibrated.matched hp hn bx.uses) (fun i E hE => ?_)
  rw [zero_add,Δ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hL (charge.nonneg W.nonneg hn))
  exact sub_le_iff_le_add'.mpr
    (price_add_tap W.nonneg hE bx.uses hr (fun m _ => bx.typed i m) hp hn)

abbrev heatTap (W : Web) (H : ℝ) (x : Ω → X) (fee : ℝ) : Deal W :=
  tap W (fun _ => H) x fee

lemma Beam.heat_good [Calibrated W] (bx : Beam W s r x)
    (hr : MeasurableSet r) {H L} (hH : 0 ≤ H)
    (hL : log (Nat.card (Set.range x)) ≤ L) :
    (heatTap W H x (ω.real r * L * chi W.δ H)).Good s := by
  rw [mul_comm _ L,mul_assoc, ← charge.const]
  exact bx.good hr (IsTap.const _) (Eventually.of_forall (fun _ => hH)) hL

/-- Beam attaining the full fresh tap price. -/
structure Bright (W : Web) (s : Set ℕ) (r : Cut) {X : Type} (x : Ω → X)
    (L : ℝ) : Prop extends Beam W s r x where
  exact_price {p} (hp : IsTap p) (hn : ∀ᵐ a ∂ω, 0 ≤ p a) :
    price W.δ (fun m : Model (W.B W.z) => m.Tap p x) = L * charge W.δ p r

namespace Bright

lemma encode {L} (bx : Bright W s r x L) {e : X → Y} (he : Function.Injective e) :
    Bright W s r (fun a => e (x a)) L := by
  have : Nonempty X := ⟨x 0⟩
  obtain ⟨d,hd⟩ := he.hasLeftInverse
  refine ⟨bx.toBeam.map _, ?_⟩
  intro p hp hn
  rw [← bx.exact_price hp hn]
  congr 1
  funext m; apply propext
  exact ⟨fun h => by simpa only [hd _] using h.map d, fun h => h.map e⟩

lemma heat_price {L} (bx : Bright W s r x L) {H} (hH : 0 ≤ H) :
    price W.δ (fun m : Model (W.B W.z) => Warm m H x) =
      ω.real r * L * chi W.δ H := by
  rw [mul_comm _ L,mul_assoc, ← charge.const]
  exact bx.exact_price (IsTap.const _) (Eventually.of_forall (fun _ => hH))

variable [Calibrated W]

lemma leaf (hr : Region r) (X : Type) [Finite X] [AddCommGroup X] {j} (hj : j ∈ s) :
    Bright W s r (MT.leaf j r X) (log (Nat.card X)) :=
  ⟨Beam.leaf hr X hj, fun hp hn => price_tap W.nonneg j hr.meas X hp hn⟩

lemma fresh (hr : Region r) (X : Type) [Finite X] [Nonempty X] (hs : s.Nonempty) :
    ∃ x : Ω → X, Bright W s r x (log (Nat.card X)) := by
  let n := Nat.card X
  have : NeZero n := ⟨Nat.card_pos.ne'⟩
  have h : Nat.card (ZMod n) = Nat.card X := Nat.card_zmod _
  obtain ⟨e⟩ := Finite.card_eq.mp h
  obtain ⟨j,hj⟩ := hs
  have b := (leaf (W := W) hr _ hj).encode e.injective
  rw [h] at b
  exact ⟨_,b⟩

end Bright

/-! ## Independent prices and earning -/

section Lower

variable {B : Bank} [PriceAPI B] {δ : ℝ} {ι : Type*}

lemma price_all_mem (hδ : 0 ≤ δ) {S : ι → Set ℕ} {I : Finset ι} {C : ι → Ctx B}
    (hd : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hs : ∀ i ∈ I, UsesCtx (S i) (C i)) :
    price δ (fun m => ∀ i ∈ I, C i m) = ∑ i ∈ I, price δ (C i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty,IsEmpty.forall_iff, implies_true,Finset.sum_empty]
    exact PriceAPI.top hδ
  | insert i I hi ih =>
    rw [Finset.forall_mem_insert] at hs
    simp only [Finset.forall_mem_insert]
    rw [Finset.sum_insert hi, ← ih hs.2]
    exact PriceAPI.indep hδ hs.1 (T := (S i)ᶜ) (UsesCtx.forall_mem I.finite_toSet
      (fun j hj => (hs.2 j hj).mono
        (hd (fun (e : i = j) => hi (e ▸ hj))).le_compl_left)) disjoint_compl_right

lemma price_all [Fintype ι] (hδ : 0 ≤ δ) {S : ι → Set ℕ} {C : ι → Ctx B}
    (hd : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hs : ∀ i, UsesCtx (S i) (C i)) :
    price δ (fun m => ∀ i, C i m) = ∑ i, price δ (C i) := by
  simpa using price_all_mem hδ (I := Finset.univ) hd (fun i _ => hs i)

lemma price_ge_sum [Fintype ι] (hδ : 0 ≤ δ)
    {S : ι → Set ℕ} {C : ι → Ctx B} {E : Ctx B}
    (hd : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hs : ∀ i, UsesCtx (S i) (C i))
    (hE : UsesCtx s E) (h : ∀ m, E m → ∀ i, C i m) :
    ∑ i, price δ (C i) ≤ price δ E := by
  rw [← price_all hδ hd hs]
  exact PriceAPI.mono hδ hE h

end Lower

/-- Decoupling in earn form: charge a lower bound on the keys to be earned,
after assuming all other keys hot. -/
lemma earn_decouple [Calibrated W] {d : Deal W}
    {C : Ctx (W.B W.z)} (hs : UsesCtx s C) (hg : d.Good t)
    {L} (hp : d.budget - L ≤ price W.δ C)
    (h : ∀ m, d.pool m → m.HotOn sᶜ → C m) :
    d.Earn s L := by
  intro E hE
  refine hp.trans (le_sub_iff_add_le'.mpr ?_)
  exact PriceAPI.decouple W.nonneg (hE.globalize.inf hg.pool.globalize) hE hs
    disjoint_compl_left (fun _ h => h.1) (fun m hm => h m hm.2)

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
