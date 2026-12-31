module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Warm
public import OAI.NumberTheory.Langlands.WeightMonodromy.Price

/-!
# Echo and digit reading conveniences
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN MT Analysis.Langlands.Square NumberField Filter

class Fine (B : Bank) : Prop where
  meter : Meter B
  echo : Echo.API B.geo
  ear : Echo.MeterAPI B

class FineWeb (W : Web) : Prop where
  cal : Calibrated W
  fine (i) : Fine (W.B i)

attribute [scoped instance] Fine.meter Fine.echo Fine.ear FineWeb.cal FineWeb.fine

variable {B : Bank} [Fine B] {m : Model B}
  {R : Type} [AddCommGroup R]
  {P : Echo B.geo R} {x y : Ω → R} {H : ℝ}

lemma ear_add (hx : m.Ear P x) (hy : m.Ear P y) : m.Ear P (x+y) := hx.add hy

lemma ear_sub (hx : m.Ear P x) (hy : m.Ear P y) : m.Ear P (x-y) := hx.sub hy

lemma ear_sum {ι : Type*} {I : Finset ι} {x : ι → Ω → R}
    (h : ∀ i ∈ I, m.Ear P (x i)) :
    m.Ear P (∑ i ∈ I, x i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Model.ear_const ..
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact ear_add h.1 (ih h.2)

lemma Warm.ear (hx : Warm m H x) (hp : P.Bound H) : m.Ear P x :=
  Model.ear_of_tap (hx.weaken hp.1) hx hp

lemma ear_tap_iff {A : Type} [AddCommGroup A] [Finite A] {p : R →+ A}
    (hx : Warm m 0 x) :
    m.Ear (Echo.tap B.geo p H) x ↔ Warm m H (fun a => p (x a)) := by
  rw [Model.ear_tap hx, ← B.shade_const]
  exact ⟨fun h => h.tap (IsTap.const _), fun h => h.read (labOf A) id⟩

abbrev redAdd (K p n) := (red K p n).toAddMonoidHom

abbrev depth (B : Bank) (K p n) (H) := Echo.tap B.geo (redAdd K p n) H

lemma depth_fee (K p n) (hH : 0 ≤ H) (δ : ℝ) :
    (depth B K p n H).fee δ = K.d * (n * Real.log (p:ℕ)) * chi δ H := by
  have h := Echo.lamp_facts B (redAdd K p n) .univ hH
  rw [depth,← h.tap rfl,h.fee (red_surj K p n)]
  rw [MeasureTheory.probReal_univ, mul_one, word_card, Nat.cast_pow, Nat.cast_pow,
    Real.log_pow, Real.log_pow]
  rfl

variable {K : GField} {p : Nat.Primes} {n : ℕ} {v : Ω → 𝓞 K}

lemma ear_depth (hv : Warm m 0 v) :
    m.Ear (depth B K p n H) v ↔ Warm m H (digits p n v) :=
  ear_tap_iff hv

lemma depth_mono {i j : ℕ} {H' : ℝ} (hij : i ≤ j) (hH : 0 ≤ H) (hh : H ≤ H') :
    depth B K p i H ≤ depth B K p j H' := by
  have hf := (Echo.rep_tap (G := B.geo) (p := redAdd K p i) (red_surj K p i) hH).fits
  have hf' : _ := hf.up (q := redAdd K p j) (red_surj K p j) (by
    intro z h
    change red K p j z = 0 at h
    change red K p i z = 0
    rw [← shorten_red hij,h,map_zero])
  exact hf'.le_tap ((Echo.bound_tap _ hH).up hh)

variable {W : Web}

lemma depth_bill [FineWeb W] (i) (hH : 0 ≤ H) :
    (depth (W.B i) K W.p n H).fee W.δ = bill W K H n :=
  depth_fee _ _ _ hH _

lemma Δ_upgrade {P' : Echo B.geo R} {S T} {C D : Ctx B} {δ}
    (hδ : 0 ≤ δ) (hC : UsesCtx S C) (hx : Uses T x) (le : P ≤ P')
    (low : ∀ m, C m → m.Ear P x) (high : ∀ m, C m → m.Ear P' x → D m) :
    Δ δ C D ≤ P'.fee δ - P.fee δ :=
  sub_le_iff_le_add'.mpr <| price_upgrade hδ hC hx le low (fun m h h' => ⟨h, high m h h'⟩)

lemma price_depth [FineWeb W] {i} {C D : Ctx (W.B i)} {S T}
    {e : Echo (W.B i).geo (𝓞 K)}
    (hH : 0 ≤ H) (hC : UsesCtx S C) (hv : Uses T v)
    (le : e ≤ depth (W.B i) K W.p n H)
    (low : ∀ m, C m → m.Ear e v)
    (high : ∀ m, C m → Warm m H (digits W.p n v) → D m) :
    price W.δ D ≤ price W.δ C + (bill W K H n - e.fee W.δ) := by
  rw [← depth_bill i hH]
  apply price_upgrade W.nonneg hC hv le low
  intro m h he
  exact high m h ((ear_depth he.low).mp he)

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
