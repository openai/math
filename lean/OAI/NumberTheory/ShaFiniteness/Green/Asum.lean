module
public import OAI.NumberTheory.ShaFiniteness.Green.World
public import OAI.NumberTheory.RankCircuits.Place.Product

/-!
# Absolute summation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter

variable {f g : World → ℝ} {K L : Amb}

private lemma lift_psum_le_field (hf : WFinite f) [NumberField K] [NumberField L]
    (hK : Over K f) (h : K ≤ L) :
    psum (fun v : Place K => f (liftWorld v)) =
      psum (fun v : Place L => f (liftWorld v)) := by
  rw [← psum_restrict (IntermediateField.inclusion h).toRingHom (hf.lift_cofinite hK)]
  exact congrArg psum (funext fun v => hK (by rw [place_liftWorld, ← restrict_place h,
    place_liftWorld]))

lemma asum_spec :
    ∀ (K : Amb) [NumberField K] (f : Place K → ℝ), (∀ᶠ v in cofinite, f v = 0) →
      asum (fun w ↦ f (place K w)) = psum f := by
  let D : Submodule ℝ (World → ℝ) :=
    { carrier := {f | WFinite f}
      zero_mem' := WFinite.zero
      add_mem' := WFinite.add
      smul_mem' := fun a _ h => WFinite.const_mul h a }
  have hf (x : D) : WFinite x.val := x.property
  have hex (x : D) : ∃ a, ∀ (K : Amb) [NumberField K], Over K x.val →
      a = psum (fun v : Place K => x.val (liftWorld v)) := by
    obtain ⟨K,_,hK⟩ := (hf x).field
    exact ⟨_,fun L _ hL => (lift_psum_le_field (hf x) hK (L := K ⊔ L) le_sup_left).trans
      (lift_psum_le_field (hf x) hL le_sup_right).symm⟩
  choose a ha using hex
  let l : D →ₗ[ℝ] ℝ :=
    { toFun := a
      map_add' := fun x y => by
        obtain ⟨K,_,hx,hy⟩ := (hf x).field₂ (hf y)
        rw [ha x K hx, ha y K hy, ha (x+y) K (fun _ _ h => congrArg₂ (·+·) (hx h) (hy h))]
        exact psum_add ((hf x).lift_cofinite hx) ((hf y).lift_cofinite hy)
      map_smul' := fun b x => by
        obtain ⟨K,_,hx⟩ := (hf x).field
        rw [ha x K hx, ha (b • x) K (fun _ _ h => congrArg (b * ·) (hx h))]
        simp only [RingHom.id_apply, smul_eq_mul, psum, ← mul_div_assoc, mul_finsum]
        rfl }
  obtain ⟨l',hl⟩ := l.exists_extend
  let P (l : (World → ℝ) →ₗ[ℝ] ℝ) :=
    ∀ (K : Amb) [NumberField K] (f : Place K → ℝ), (∀ᶠ v in cofinite, f v = 0) →
      l (fun w ↦ f (place K w)) = psum f
  refine Classical.epsilon_spec (p := P) ⟨l', fun K _ f h => ?_⟩
  let x : D := ⟨_,WFinite.place h⟩
  exact (LinearMap.congr_fun hl x).trans ((ha x K (over_place f)).trans (congrArg psum
    (funext fun v => congrArg f (place_liftWorld v))))

lemma asum_congr (h : ∀ w, f w = g w) : asum f = asum g :=
  congrArg _ (funext h)

lemma asum_zero : asum (fun _ => 0) = 0 := map_zero _

lemma asum_add (f g) :
    asum (fun w => f w + g w) = asum f + asum g := map_add ..

lemma asum_neg (f) : asum (fun w => -f w) = -asum f := map_neg ..

lemma asum_sub (f g) :
    asum (fun w => f w - g w) = asum f - asum g := map_sub ..

lemma asum_const_mul (a : ℝ) (f) : asum (fun w => a * f w) = a * asum f :=
  map_smul asum a f

lemma asum_mul_const (f) (a : ℝ) : asum (fun w => f w * a) = asum f * a := by
  simp_rw [mul_comm _ a]; exact asum_const_mul ..

lemma asum_sum {ι : Type*} (s : Finset ι) (f : ι → World → ℝ) :
    asum (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, asum (f i) := by
  rw [← map_sum]; exact asum_congr fun _ => (Finset.sum_apply ..).symm

lemma asum_lift (hf : WFinite f) [NumberField K] (hK : Over K f) :
    asum f = psum (fun v : Place K => f (liftWorld v)) := by
  rw [← asum_spec K _ (hf.lift_cofinite hK)]
  exact asum_congr fun w => (hK.lift_place w).symm

lemma asum_nonneg (hf : WFinite f) (h : ∀ w, 0 ≤ f w) : 0 ≤ asum f := by
  obtain ⟨K,_,hK⟩ := hf.field
  rw [asum_lift hf hK]
  exact psum_nonneg fun _ => h _

lemma asum_mono (hf : WFinite f) (hg : WFinite g) (h : ∀ w, f w ≤ g w) :
    asum f ≤ asum g := by
  rw [← sub_nonneg, ← asum_sub]
  exact asum_nonneg (hg.sub hf) fun w => sub_nonneg.mpr (h w)

lemma asum_wact (hf : WFinite f) (e : AutC) :
    asum (fun w => f (wact w e)) = asum f := by
  obtain ⟨K,_,hK⟩ := hf.field
  let i := (K.equivMap e.toRingHom.toRatAlgHom).toRingHom
  rw [asum_lift hf hK, ← psum_restrict i (hf.lift_cofinite hK),
    ← asum_spec _ _ (cofinite_restrict i (hf.lift_cofinite hK))]
  exact asum_congr fun w => hK ((place_wact w e).trans (place_liftWorld _).symm)

section Algebraic

lemma over_v {x} (hx : x ∈ K) : Over K (fun w => w.v x) :=
  over_iff.mpr (fun w g hg => by simp [hg x hx])

lemma cofinite_v_le_one {x} (hx : x ∈ alg) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, (World.fin e).v x ≤ 1 := by
  obtain ⟨K,_,hK⟩ := exists_numberField hx
  exact cofinite_place_iff.mp (cofinite_abs_le_one (⟨x,hK⟩ : K))

lemma cofinite_v_eq_one {x} (hx : x ∈ alg) (hx0 : x ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, (World.fin e).v x = 1 := by
  obtain ⟨K,_,hK⟩ := exists_numberField hx
  exact cofinite_place_iff.mp (cofinite_abs_eq_one (x := (⟨x,hK⟩ : K))
    (fun h => hx0 (congrArg Subtype.val h)))

lemma WFinite.log_v {x} (hx : x ∈ alg) : WFinite (fun w => Real.log (w.v x)) := by
  obtain ⟨K,_,hK⟩ := exists_numberField hx
  exact (place (cofinite_log (⟨x,hK⟩ : K))).congr fun w =>
    congrArg Real.log (place_abs w ⟨x,hK⟩)

lemma asum_log_v {x} (hx : x ∈ alg) : asum (fun w => Real.log (w.v x)) = 0 := by
  obtain ⟨K,_,hK⟩ := exists_numberField hx
  rw [← psum_log (⟨x,hK⟩ : K), ← asum_spec K _ (cofinite_log _)]
  exact asum_congr fun w => congrArg Real.log (place_abs w ⟨x,hK⟩).symm

end Algebraic

/-- Weights depending only on places of ℚ. -/
def wbase {α : Type*} (x : α) (f : Nat.Primes → α) : World → α
  | .inf _ => x
  | .fin (p := p) _ => f p

lemma over_wbase {α : Type*} (x : α) (f : Nat.Primes → α) : Over K (wbase x f) :=
  over_iff.mpr fun w _ _ => by cases w <;> rfl

lemma WFinite.wbase (x : ℝ) {f : Nat.Primes → ℝ} (hf : ∀ᶠ p in cofinite, f p = 0) :
    WFinite (wbase x f) :=
  ⟨⟨⊥, inferInstance, over_wbase ..⟩, hf.mono fun _ h _ => h⟩

lemma asum_wbase (x : ℝ) (s : Finset Nat.Primes)
    {f : Nat.Primes → ℝ} (hf : ∀ p ∉ s, f p = 0) :
    asum (wbase x f) = x + ∑ p ∈ s, f p := by
  let g : Place (⊥ : Amb) → ℝ
    | .arch _ => x
    | .fin v => f v.1
  have hg : ∀ᶠ v in cofinite, g v = 0 := by
    rw [cofinite_place,cofinite_finPlace]
    filter_upwards [s.finite_toSet.eventually_cofinite_notMem] with p hp v
    exact hf p hp
  rw [asum_congr (g := fun w => g (place ⊥ w)) (fun w => by cases w <;> rfl),
    asum_spec _ _ hg, psum_expect s (fun p hp _ => hf p hp)]
  simp [g]

def winf (x : ℝ) : World → ℝ := wbase x fun _ => 0

lemma WFinite.winf (x : ℝ) : WFinite (winf x) :=
  .wbase _ (Eventually.of_forall fun _ => rfl)

lemma asum_winf (x : ℝ) : asum (winf x) = x := by
  rw [winf, asum_wbase _ ∅ (fun _ _ => rfl), Finset.sum_empty, add_zero]

end OAI.NumberTheory.ShaFiniteness
