module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.TapAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceCap

/-!
# Ideal prices for taps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Set
open Analysis.Langlands.Square MeasureTheory Filter

variable {B : Bank} [FiniteAPI B.geo] [TapAPI B] {A : AL}
  {S S' : Set ℕ} {s : Cut} {δ : ℝ} {p : Profile} {X : Type*} {f : Ω → X}

lemma Model.tap_iff_code (m : Model B) (hp : IsTap p) (e : X → A) (d : A → X)
    (he : ∀ ω, d (e (f ω)) = f ω) :
    m.Tap p f ↔ m.Read (B.shade A p) (fun ω => e (f ω)) :=
  ⟨fun h => h.read A e, fun h => by simpa only [he] using (h.tap hp).map d⟩

lemma UsesCtx.tap (hp : IsTap p) (hf : Uses S f) :
    UsesCtx S (fun m : Model B => m.Tap p f) := by
  obtain ⟨A,e,d,_,he⟩ := hf.cyl.code
  exact (UsesCtx.read (hf.map e)).congr (fun m => (m.tap_iff_code hp e d he).symm)

variable [PriceAPI B] [B.OK]

/-- Cost of adding a true tap on a value typed on s. -/
lemma price_add_tap (hδ : 0 ≤ δ)
    {C : Ctx B} (hC : UsesCtx S C) (hf : Uses S' f)
    (hs : MeasurableSet s) (ht : ∀ m, C m → m.TypeOn s f)
    (hp : IsTap p) (hpos : ∀ᵐ x ∂ω, 0 ≤ p x) :
    price δ (fun m => C m ∧ m.Tap p f) ≤ price δ C +
      Real.log (Nat.card (range f)) * ∫ x in s, (p x + δ * (p x)^2) ∂ω := by
  obtain ⟨A,e,d,hcard,he⟩ := hf.cyl.code
  obtain ⟨K,hK⟩ := hp.bound
  let H := max K 0
  have h0 : 0 ≤ H := le_max_right ..
  have hH : ∀ᵐ x ∂ω, p x ≤ H :=
    ae_arc.mono (fun x hx => (le_abs_self _).trans ((hK x hx).trans (le_max_left ..)))
  have hq := reg_patch hs.compl H
  have hr := hp.reg.sup hq
  rw [← hcard, ← B.cap_with_rear A hs hp.reg hpos hH δ]
  refine PriceAPI.promote hδ hC (B.c_zero_le_screen A hs.compl h0)
    (B.shade_mono A hq hr (Eventually.of_forall fun _ => le_sup_right)) (hf.map e)
    (fun m hm => (ht m hm H h0).read A e) (fun m hm h => ⟨hm,?_⟩)
  rw [m.tap_iff_code hp e d he]
  exact h.mono (B.shade_mono A hp.reg hr (Eventually.of_forall fun _ => le_sup_left))

/-- Price of a true tap on a fresh leaf of type s. -/
lemma price_tap [ShadeJoinAPI B] (hδ : 0 ≤ δ) (i : ℕ)
    (hs : MeasurableSet s) (α : Type) [AddCommGroup α] [Finite α]
    (hp : IsTap p) (hpos : ∀ᵐ x ∂ω, 0 ≤ p x) :
    price δ (fun m : Model B => m.Tap p (leaf i s α)) =
      Real.log (Nat.card α) * ∫ x in s, (p x + δ * (p x)^2) ∂ω := by
  let A := labOf α
  have he : (fun m : Model B => m.Tap p (leaf i s α)) =
      (fun m : Model B => m.Read (B.shade A p) (Paid.leaf i s A).eval) :=
    funext (fun m => propext (m.tap_iff_code (A := A) hp id id (fun _ => rfl)))
  rw [he]
  apply PriceAPI.fresh hδ i hs (B.c_le_shade A hp.reg hpos)
  obtain ⟨K,hK⟩ := hp.bound
  filter_upwards [eventually_ge_atTop K] with H hH
  have hq := reg_patch hs.compl H
  have hr := hp.reg.sup hq
  exact ⟨_, B.shade_mono A hp.reg hr (Eventually.of_forall fun _ => le_sup_left),
    B.shade_mono A hq hr (Eventually.of_forall fun _ => le_sup_right),
    fun _ => ShadeJoinAPI.least hp.reg hq,
    B.cap_with_rear A hs hp.reg hpos
      (ae_arc.mono (fun x hx => (le_abs_self _).trans ((hK x hx).trans hH))) δ⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
