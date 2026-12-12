module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Presentations

/-!
# Resource bounds

* `Cap` wraps mathlib `IsBoundedUnder`; small API keeping only
  the upper bound relevant for resources. See also
  Schanuel.Presentation Growth (Mild, subpower)
  and PadicSchanuel.GrowthScale (including API there for polynomial bounds).
  We use a natural-number, natural-power polynomial bound at
  the specific scale (no clock params needed), and use
  Growth to convert this to mild log bounds.
* PortLayout resources: sites and radius.

Adapted from Schanuel.Presentation Core, Growth, Rep, TensorBound.Rad;
sites also ../Can/Lay (see private sites_prod for cardinal
inequality), ../Bursa/Object (support argument).
-/

@[expose] public section

open Filter Topology

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.PortLayout

open Tensor

lemma sites_emb {m n : PortLayout} (f : m.port → n.port)
    (hf : ∀ y a b, n.net.rel y (f a) (f b) → m.net.rel y a b) :
    m.sites ⊆ n.sites := by
  intro y hy
  rw [mem_sites] at hy ⊢
  refine hy.imp_right ?_
  rintro ⟨a,b,h⟩
  exact ⟨f a, f b, mt (hf y a b) h⟩

lemma sites_sigma {I : Type} [Fintype I] [Nonempty I] (m : I → PortLayout) :
    (sigma m).sites = tagSites m := by
  refine Finset.Subset.antisymm (sites_sigma_subset _) ?_
  intro y hy
  obtain ⟨i,h⟩ := (mem_tagSites _).mp hy
  exact sites_emb (tag m i) (fun _ _ _ => (tag_rel ..).mp) h

lemma sites_prod (m n : PortLayout) : (m.prod n).sites = m.sites ∪ n.sites := by
  apply Finset.Subset.antisymm
  · intro z hz
    rcases (mem_sites ..).mp hz with rfl|hz
    · simp
    rw [Finset.mem_union, mem_sites, mem_sites]
    exact (Layout.supp_prod _ _ hz).imp Or.inr Or.inr
  · exact Finset.union_subset
      (sites_emb (fun x => (x, Classical.ofNonempty)) (fun _ _ _ h => h.1))
      (sites_emb (fun x => (Classical.ofNonempty, x)) (fun _ _ _ h => h.2))

lemma sites_card_prod_le (m n : PortLayout) : (m.prod n).sites.card ≤ m.sites.card + n.sites.card :=
  sites_prod m n ▸ Finset.card_union_le _ _

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.PortLayout

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Presentation

variable {ι : Type}

namespace Cap
variable {U : Filter ι}

section
variable {A : Type*} {f g : ι → A}

lemma add [AddCommMonoid A] [PartialOrder A] [IsOrderedAddMonoid A]
    (h : Cap U f) (k : Cap U g) : Cap U (fun i => f i + g i) := by
  obtain ⟨x,h⟩ := h
  obtain ⟨y,k⟩ := k
  exact ⟨x+y,(h.and k).mono fun _ hi => add_le_add hi.1 hi.2⟩

lemma max [LinearOrder A] (h : Cap U f) (k : Cap U g) : Cap U (fun i => max (f i) (g i)) :=
  IsBoundedUnder.sup h k

end

variable {f g : ι → ℝ} {P : Pace ι} {d e : Bulk ι}

lemma of_tendsto {x : ℝ} (h : Tendsto f U (𝓝 x)) : Cap U f :=
  h.isBoundedUnder_le

lemma mul (h : Cap U f) (k : Cap U g) (hn : ∀ i, 0 ≤ g i) : Cap U (fun i => f i * g i) := by
  obtain ⟨x,h⟩ := h
  obtain ⟨y,k⟩ := k
  exact ⟨Max.max x 0 * y,(h.and k).mono fun _ hi =>
    mul_le_mul (hi.1.trans (le_max_left ..)) hi.2 (hn _) (le_max_right ..)⟩

lemma const_mul (h : Cap U f) {a : ℝ} (ha : 0 ≤ a) :
    Cap U (fun i => a * f i) := by
  simpa [mul_comm] using h.mul (const a) (fun _ => ha)

lemma rescale (h : Cap P.U (fun i => f i / d i)) (he : P.Fits d e) :
    Cap P.U (fun i => f i / e i) :=
  (h.mul (of_tendsto he.limit)
      (fun i => (div_pos (d.pos i) (e.pos i)).le)).of_le
    (fun i => (div_mul_div_cancel₀ (d.pos i).ne').ge)

lemma fits_iff : Cap P.U (fun i => d i / e i) ↔ P.Fits d e :=
  ⟨by rintro ⟨_,h⟩; exact Pace.fits_of_bound h, fun h => of_tendsto h.limit⟩

lemma prod_bulk (h : Cap U (fun i => f i / d i)) (k : Cap U (fun i => g i / e i))
    (hn : ∀ i, 0 ≤ g i) : Cap U (fun i => f i * g i / (d * e) i) := by
  simpa [div_mul_div_comm] using h.mul k (fun i => div_nonneg (hn i) (e.pos i).le)

lemma dim_prod {X Y : Frame ι} (h : Cap U (fun i => X.dim i / d i))
    (k : Cap U (fun i => Y.dim i / e i)) :
    Cap U (fun i => (X.prod Y).dim i / (d * e) i) := by
  simpa only [Frame.dim_prod] using h.prod_bulk k (fun _ => Nat.cast_nonneg _)

variable {m n : ι → PortLayout}

lemma sites_prod (h : Cap U (fun i => (m i).sites.card))
    (k : Cap U (fun i => (n i).sites.card)) :
    Cap U (fun i => ((m i).prod (n i)).sites.card) :=
  (h.add k).of_le fun _ => PortLayout.sites_card_prod_le ..

lemma rad_prod (h : Cap P.U (fun i => (m i).rad / P.eps i))
    (k : Cap P.U (fun i => (n i).rad / P.eps i)) :
    Cap P.U (fun i => ((m i).prod (n i)).rad / P.eps i) := by
  refine (h.max k).of_le fun i => ?_
  rw [max_div_div_right (P.eps_pos i).le]
  exact div_le_div_of_nonneg_right (PortLayout.rad_prod_le ..) (P.eps_pos i).le

end Cap

namespace ChargeScale

variable (b : ChargeScale ι)

lemma step_eps (f : ι → ℝ) :
    Cap b.U (fun i => f i / b.step i) ↔ Cap b.U (fun i => f i / b.eps i) := by
  let d : Bulk ι := ⟨_, b.step_pos⟩
  let e : Bulk ι := ⟨_, b.eps_pos⟩
  have h : b.Fits d e := Pace.fits_of_le b.step_le
  have g : b.Fits e d := by
    obtain ⟨C,h⟩ := b.bounded
    exact Pace.fits_of_bound (C := C) (.of_forall fun i => (div_le_iff₀ (b.step_pos i)).mpr (h i))
  exact ⟨fun a => a.rescale h, fun a => a.rescale g⟩

lemma step_grows : Tendsto (fun i => (b.step i)⁻¹) b.U atTop :=
  tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨b.step_zero,.of_forall b.step_pos⟩)

namespace Polyn
variable {b} {f g : ι → ℕ}

lemma const (c : ℕ) : b.Polyn (fun _ => c) :=
  ⟨1, by simpa only [pow_one] using b.step_grows.eventually (eventually_ge_atTop (c:ℝ))⟩

lemma mono (h : b.Polyn f) (hle : ∀ᶠ i in b.U, g i ≤ f i) : b.Polyn g := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,(hle.and h).mono fun _ hi => (Nat.cast_le.mpr hi.1).trans hi.2⟩

lemma of_le (h : b.Polyn f) (hle : ∀ i, g i ≤ f i) : b.Polyn g :=
  h.mono (.of_forall hle)

lemma of_cap (h : Cap b.U f) : b.Polyn f := by
  obtain ⟨k,h⟩ := h
  exact (const k).mono h

lemma mul (h : b.Polyn f) (j : b.Polyn g) : b.Polyn (fun i => f i * g i) := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,j⟩ := j
  refine ⟨k+l, (h.and j).mono fun i hi => ?_⟩
  rw [Nat.cast_mul, pow_add]
  exact mul_le_mul hi.1 hi.2 (by positivity) ((Nat.cast_nonneg _).trans hi.1)

lemma max (h : b.Polyn f) (j : b.Polyn g) : b.Polyn (fun i => max (f i) (g i)) := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,j⟩ := j
  refine ⟨Max.max k l, ?_⟩
  filter_upwards [h,j,b.step_grows.eventually (eventually_ge_atTop 1)] with i hi ji h1
  rw [Nat.cast_max]
  exact max_le (hi.trans (pow_le_pow_right₀ h1 (le_max_left ..)))
    (ji.trans (pow_le_pow_right₀ h1 (le_max_right ..)))

lemma add (h : b.Polyn f) (j : b.Polyn g) : b.Polyn (fun i => f i + g i) :=
  ((const 2).mul (h.max j)).of_le (fun i => by omega)

lemma of_pow {k : ℕ} {C : ℝ} (h : ∀ᶠ i in b.U, (f i : ℝ) ≤ C * (b.step i)⁻¹ ^ k) :
    b.Polyn f := by
  refine ⟨k+1, ?_⟩
  filter_upwards [h,b.step_grows.eventually (eventually_ge_atTop C)] with i hi hi'
  rw [pow_succ']
  exact hi.trans (mul_le_mul_of_nonneg_right hi' (pow_nonneg (inv_nonneg.mpr (b.step_pos i).le) _))

lemma mild_log (h : b.Polyn f) (hp : ∀ᶠ i in b.U, 0 < f i) :
    b.Mild (fun i => Real.log (f i)) := by
  obtain ⟨k,h⟩ := h
  obtain ⟨C,hC⟩ := b.bounded
  apply Pace.mild_log_of_poly (C := C ^ k) (Nat.cast_nonneg k)
  filter_upwards [hp,h] with i hp hi
  refine ⟨Nat.cast_pos.mpr hp, hi.trans ?_⟩
  rw [Real.rpow_neg (b.eps_pos i).le, Real.rpow_natCast]
  rw [← div_eq_mul_inv, ← div_pow]
  refine pow_le_pow_left₀ (inv_nonneg.mpr (b.step_pos i).le) ?_ _
  rw [← one_div, div_le_div_iff₀ (b.step_pos i) (b.eps_pos i), one_mul]
  exact hC i

end Polyn
end ChargeScale
end OAI.NumberTheory.Transcendence.PeriodBounds
