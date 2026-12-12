module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.CommonScale
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.BinaryGrowth

/-!
# Budgets for arrays

The budget on a fold is measured by:

* number of variables summed over columns,
* size summed likewise,
* site union.

We track closure under summing arrays column-by-column, both
eventually and globally. Likewise, locality to subarrays and
building arrays by repetition.

Includes modifications from TensorArrays.{Feed,Fund,Cast};
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel.Presentation Matrix Filter

/-- Comparing all clay budget-relevant data. -/
structure Thinner (a b : Clay) : Prop where
  number : a.number ≤ b.number
  size : a.size ≤ b.size
  sites : a.sites ⊆ b.sites

variable {ι : Type} {m : ValuedScale ι} {d : Bulk ι}

namespace Thinner

lemma std {a b : Clay} (h : Thinner a b) : a.std.portLayout.sites ⊆ b.std.portLayout.sites := by
  rw [Clay.std, Clay.std, Stamp.std_sites, Stamp.std_sites]
  exact h.sites

lemma rad {a b : Clay} (h : Thinner a b) : a.std.portLayout.rad ≤ b.std.portLayout.rad :=
  Finset.sup'_mono _ h.std _

variable {a b : ι → Clay}

lemma fits (h : ∀ i, Thinner (a i) (b i)) (g : FitsClay m d b)
    (k : ∀ i, (a i).Over m.K) :
    FitsClay m d a where
  std := ⟨g.std.rad.of_le (fun i =>
    div_le_div_of_nonneg_right (h i).rad (m.eps_pos i).le),
    g.std.sites.of_le fun i => Finset.card_le_card (h i).std⟩
  size := g.size.of_le fun i => div_le_div_of_nonneg_right (h i).size (d.pos i).le
  number := g.number.of_le fun i => max_le_max le_rfl (h i).number
  field := k

lemma budget (h : ∀ i, Thinner (a i) (b i)) (g : Budget m d b) :
    Budget m d a :=
  let ⟨_,_,g⟩ := g
  ⟨_,_,fun i => ⟨(h i).rad.trans (g i).rad,
    (Nat.cast_le.mpr (Finset.card_le_card (h i).sites)).trans (g i).sites,
    (h i).size.trans (g i).size,
    (Nat.cast_le.mpr (h i).number).trans (g i).number⟩⟩

variable {I J : Type} [Fintype J]

lemma component (c : J → Clay) (j : J) : Thinner (c j) (Clay.sigma c) where
  number := by
    rw [Clay.sigma_number]
    exact Finset.single_le_sum
      (f := fun j => (c j).number) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  size := by
    rw [Clay.sigma_size]
    exact Finset.single_le_sum
      (f := fun j => (c j).size) (fun j _ => (c j).size_nonneg) (Finset.mem_univ _)
  sites _ h := (Clay.mem_sites_sigma ..).mpr (.inr ⟨_,h⟩)

lemma subarray [Fintype I] (c : J → Clay) (f : I ↪ J) :
    Thinner (Clay.sigma (c ∘ f)) (Clay.sigma c) := by
  constructor
  · rw [Clay.sigma_number, Clay.sigma_number]
    exact (Finset.sum_map Finset.univ f (fun j => (c j).number)).ge.trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  · rw [Clay.sigma_size, Clay.sigma_size]
    exact (Finset.sum_map Finset.univ f (fun j => (c j).size)).ge.trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => (c j).size_nonneg))
  · intro x h
    rw [Clay.mem_sites_sigma] at h ⊢
    exact h.imp_right (by rintro ⟨i,h⟩; exact ⟨f i,h⟩)

open Tablet

lemma nest_sum {X Y : J → Type} (p : ∀ j, Tablet (X j)) (q : ∀ j, Tablet (Y j)) :
    Thinner (sigma fun j => (p j).sum (q j)).clay ((sigma p).sum (sigma q)).clay := by
  constructor
  · rw [Tray.sum_number]
    dsimp only [sigma]
    simp only [Clay.sigma_number, bricks, Tray.sum_number, Finset.sum_add_distrib, le_rfl]
  · rw [Tray.sum_size]
    dsimp only [sigma]
    simp only [Clay.sigma_size, bricks, Tray.sum_size, Finset.sum_add_distrib, le_rfl]
  · intro x h
    rw [Tablet.sites_sum, Finset.mem_union]
    dsimp only [sigma] at h ⊢
    simp only [Clay.mem_sites_sigma, bricks, Tablet.sites_sum, Finset.mem_union, exists_or]
      at h ⊢
    tauto

end Thinner

namespace Run

variable {J : Frame ι} {X Y : Band J}
  {p : Pages X} {q : Pages Y}
  (t : Row m d p) (u : Row m d q)

namespace Row

lemma of_funded (h : Funded m d (allSlots X) (fold p))
    (hj : m.Polyn (fun i => Fintype.card (J i))) (k : ∀ i j, (p i j).Over m.K) :
    Row m d p :=
  ⟨k,(h.tray fun i => .sigma _ (k i)).clay,hj⟩

include t

lemma calm_std : Calm m.toChargeScale p (std p) :=
  let ⟨_,h⟩ := t.clay.std.rad
  ⟨_,h.mono fun i hi j => le_trans (div_le_div_of_nonneg_right
    (Thinner.component (Tablet.bricks (p i)) j).rad (m.eps_pos i).le) hi⟩

lemma component (j : ∀ i, J i) :
    Tray m d (.mk fun i => X i (j i)) (fun i => p i (j i)) :=
  ⟨Thinner.fits (fun i => .component (Tablet.bricks (p i)) (j i)) t.clay (fun i => (t.over i _).1),
    fun i => (t.over i _).2⟩

lemma subarray (I : Frame ι) (f : ∀ i, I i ↪ J i) :
    Row (X := fun i => .mk fun j => X i (f i j)) m d (fun i j => p i (f i j)) :=
  ⟨fun i _ => t.over i _, Thinner.fits (fun i => .subarray (Tablet.bricks (p i)) (f i)) t.clay
    (fun i => .sigma (fun _ => (t.over i _).1)),
    t.count.of_le (fun i => Fintype.card_le_of_embedding (f i))⟩

include u

lemma sum :
    Row (X := fun i => (X i).sum (Y i)) m d (fun i j => (p i j).sum (q i j)) :=
  let k i j := (t.over i j).sum (u.over i j)
  ⟨k,Thinner.fits (fun _ => .nest_sum ..) (t.tray.sum u.tray).clay
    (fun i => .sigma (fun j => (k i j).1)),t.count⟩

lemma merge (M : Maps Y X) (k : ∀ i, InMats m.K (M i)) :
    Row m d (merge p q M) :=
  ⟨fun i j => ((t.sum u).over i j).push (.cols (k i j) .one) (.codiag _),
    (t.sum u).clay,t.count⟩

lemma guardAlong (M : Maps Y X) (k : ∀ i, InMats m.K (M i)) :
    Row m d (guardAlong p q M) :=
  ⟨fun i j => (((t.sum u).over i j).push (.blocks (k i j) InMat.one.neg .one .zero)
    (Tablet.screen_surj _)).fiber,
    (t.sum u).clay,t.count⟩

end Row

lemma funded_sum (a : Funded m d (allSlots X) (fold p))
    (b : Funded m d (allSlots Y) (fold q)) :
    Funded m d (allSlots (fun i => (X i).sum (Y i)))
      (fold fun i j => (p i j).sum (q i j)) :=
  Thinner.budget (fun _ => .nest_sum ..) (a.sum b)

end Run

lemma Bound.copies {r d L M : ℝ} {k l : ℕ} {a : Clay} (h : Bound r d L k a)
    (hr : 0 < r) (hd : 0 < d) (I : Type) [Fintype I] (hm : 1 ≤ M)
    (hc : (Fintype.card I : ℝ) ≤ M * (max 1 r⁻¹)^l) :
    Bound r (d * Fintype.card I) (L * M) (k+l) (Clay.sigma (fun _ : I => a)) := by
  have hs : (Clay.sigma (fun _ : I => a)).sites ⊆ a.sites := by
    intro x hx
    rcases (Clay.mem_sites_sigma ..).mp hx with rfl|⟨_,h⟩
    · exact Clay.zero_sites _
    · exact h
  have lm : L ≤ L * M := le_mul_of_one_le_right h.nonneg hm
  constructor
  · apply le_trans _ (h.rad.trans (mul_le_mul_of_nonneg_right lm hr.le))
    apply Finset.sup'_mono
    simpa only [Clay.std,Stamp.std_sites] using hs
  · exact (Nat.cast_le.mpr (Finset.card_le_card hs)).trans (h.sites.trans lm)
  · rw [Clay.sigma_size, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_comm (↑_ : ℝ),
      ← mul_assoc (L*M)]
    exact mul_le_mul_of_nonneg_right
      (h.size.trans (mul_le_mul_of_nonneg_right lm hd.le)) (by positivity)
  · rw [Clay.sigma_number, Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.cast_mul,
      mul_comm (↑_ : ℝ), pow_add, mul_mul_mul_comm L]
    exact mul_le_mul h.number hc (by positivity) (mul_nonneg h.nonneg (by positivity))

open Run

variable {X : Frame ι} {p : ∀ i, Tablet (X i)}

lemma Funded.copies (g : Funded m d X p) (J : Reg ι) {M : ℝ} {l : ℕ}
    (hm : 1 ≤ M) (hj : ∀ i, J.dim i ≤ M * (max 1 (m.step i)⁻¹)^l) :
    Funded m (d * J.bulk) (allSlots (constant J X)) (fold (copies J p)) :=
  let ⟨_,_,g⟩ := g
  ⟨_,_,fun i => (g i).copies (m.step_pos i) (d.pos i) (J i) hm (hj i)⟩

lemma Tray.copies (g : Tray m d X p) (J : Reg ι)
    (hj : m.Polyn (fun i => Fintype.card (J i))) :
    Row m (d * J.bulk) (copies J p) := by
  refine ⟨fun i _ => g.over i, ?_,hj⟩
  obtain ⟨l,hj⟩ := hj
  obtain ⟨L,k,a⟩ := g.clay.bound
  apply FitsClay.of_bound (k := k+l) (L := L * 1) (fun i => .sigma fun _ => g.clay.field i)
  filter_upwards [hj,a,m.step_grows.eventually (eventually_ge_atTop 1)] with i hj ai hi
  exact ai.copies (m.step_pos i) (d.pos i) (J i) le_rfl (by rwa [one_mul,max_eq_right hi])

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays
