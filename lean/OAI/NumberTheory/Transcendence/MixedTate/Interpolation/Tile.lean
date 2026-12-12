module

public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Slots
public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympTools

/-!
# Tile energy and a Weyl-type lemma

We prepare for a minor-arc argument. For free-block laws of length b,
we use Fourier transforms at scale about 1/X^b (`tile` resolution).
We'll need the energy of that transform, so that (e.g.) there can
only be a modest number of tiles on which it's significant.

Here we give an explicit envelope argument; it also controls
perturbations in our law, useful later for pruning. Then we show that,
when our transform is significant at a frequency, the frequency
is about rational of modest order, with error at most a modest
multiple of the tile resolution.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open CurvePeriods.Pair.Ultra Scales Filter Topology Finset NumberField

variable {F : Type} [Field F] [NumberField F]

open scoped Real

/-! ## Envelope construction

Idea: for a **small** frequency, the wave restricted to a box
can be reconstructed as an average of bounded separated
functions, by telescoping (bounded variation in each coordinate);
the functions of the space variable x will be simple indicators.

Therefore if a frequency is a mesh frequency plus a small
frequency, for the transform we get an envelope in terms of
mesh transforms, using those indicators. Its energy is then
controlled just by Parseval.
-/

namespace Tile

def thresholds (n : ℕ) : Law ℕ :=
  if h : 0 < n then Law.uniformOn (range (2*n)) (nonempty_range_iff.mpr (by omega))
  else Law.single 0

def levels (n : ℕ) : Law (Bool × ℕ) :=
  (Law.uniform Bool).prod (thresholds n)

def coeff (n : ℕ) (v : ℝ) : Bool × ℕ → ℂ
  | (false, _) => 2 * phase (-n * v)
  | (true, k) => (2 * (2 * n)) * (phase (((k+1:ℕ) - (n:ℝ))*v) - phase (((k:ℝ) - n)*v))

def mask (n : ℕ) (a : ℤ) : Bool × ℕ → ℂ
  | (false, _) => 1
  | (true, k) => if k < (a+n).toNat then 1 else 0

variable {n : ℕ}

theorem recon_one (hn : 0 < n) (v : ℝ) {a : ℤ} (ha : |a| ≤ n) :
    (levels n).avg (fun j => coeff n v j * mask n a j) = phase (a*v) := by
  let f (k : ℕ) := phase ((k - (n:ℝ))*v)
  let b := (a+n).toNat
  rw [abs_le] at ha
  have he : (b:ℝ) - n = (a:ℝ) := by exact_mod_cast (show (b:ℤ) - n = a by omega)
  have hs : {k ∈ range (2*n) | k < b} = range b := by ext k; simp; omega
  rw [levels,Law.avg_prod,Law.avg_uniform,Fintype.sum_bool]
  simp only [coeff,mask,mul_one, mul_ite,mul_zero,Law.avg_const]
  rw [thresholds,dite_eq_left hn,Law.avg_uniformOn, card_range,
    ← sum_filter,hs, ← mul_sum,sum_range_sub f]
  simp [f,he,Complex.real_smul]
  have : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp
  ring

theorem mask_norm (n : ℕ) (a : ℤ) (j) : ‖mask n a j‖ ≤ 1 := by
  rcases j with ⟨_|_,k⟩
  · simp [mask]
  · rw [mask]; split <;> simp

theorem coeff_norm (hn : 0 < n) {v : ℝ} (hv : |v| ≤ (n:ℝ)⁻¹) (j) :
    ‖coeff n v j‖ ≤ 2 + 8*π := by
  rcases j with ⟨_|_,k⟩
  · simp [coeff,Real.pi_pos.le]
  · rw [coeff,norm_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (phase_bound ..) (norm_nonneg _))
    rw [show (((k+1:ℕ) - (n:ℝ))*v - ((k:ℝ) - n)*v) = v by push_cast; ring]
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (by positivity))
      (norm_nonneg _))
    simp
    field_simp
    linarith

abbrev Index (F : Type) [Field F] [NumberField F] := Iota F → Bool × ℕ

def tests (n : ℕ) : Law (Index F) := Law.pi fun _ => levels n

def factor (n : ℕ) (θ : Freq F) (j : Index F) :=
  ∏ i, coeff n (principal θ i) (j i)

def patch (n : ℕ) (x : 𝓞 F) (j : Index F) :=
  ∏ i, mask n (coord x i) (j i)

def cost (F : Type) [Field F] [NumberField F] :=
  (2 + 8*π) ^ dim F

theorem factor_norm (hn : 0 < n) {θ : Freq F} (h : ‖θ‖ ≤ (n:ℝ)⁻¹)
    (j : Index F) : ‖factor n θ j‖ ≤ cost F := by
  rw [factor,norm_prod,cost,dim,← card_univ,← prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => coeff_norm hn
    ((norm_le_pi_norm (principal θ) i).trans (by simpa)) _

theorem patch_norm (n : ℕ) (x : 𝓞 F) (j) : ‖patch n x j‖ ≤ 1 := by
  rw [patch,norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => mask_norm ..)

theorem reconstruct (hn : 0 < n) {x : 𝓞 F} (hx : ‖coord x‖ ≤ n)
    (θ : Freq F) :
    (tests n).avg (fun j => factor n θ j * patch n x j) = wave θ x := by
  simp only [tests,factor,patch, ← prod_mul_distrib]
  rw [Law.pi_avg_prod _ (fun i b => coeff n (principal θ i) b * mask n (coord x i) b)]
  have e := wave_wrap (principal θ) x
  rw [wrap_principal,phase_sum] at e
  rw [e]
  refine prod_congr rfl fun i _ => recon_one hn _ ?_
  have h := (norm_le_pi_norm (coord x) i).trans hx
  rw [Int.norm_eq_abs] at h
  exact_mod_cast h

/-! ## Mesh envelope -/

def raw (n : ℕ) (s : Finset (𝓞 F)) (w : 𝓞 F → ℝ) (τ : Freq F) :=
  cost F ^ 2 * (tests n).avg (fun j =>
    ‖∑ x ∈ s, (w x * patch n x j) * wave τ x‖ ^ 2)

def envelope (n : ℕ) (μ : Law (𝓞 F)) (τ : Freq F) :=
  cost F ^ 2 * (tests n).avg (fun j =>
    ‖μ.avg (fun x => patch n x j * wave τ x)‖ ^ 2)

theorem raw_nonneg (n : ℕ) (s : Finset (𝓞 F)) (w) (τ) : 0 ≤ raw n s w τ :=
  mul_nonneg (sq_nonneg _) (Law.avg_nonneg _ (fun _ _ => sq_nonneg _))

theorem envelope_nonneg (n : ℕ) (μ : Law (𝓞 F)) (τ) : 0 ≤ envelope n μ τ :=
  mul_nonneg (sq_nonneg _) (Law.avg_nonneg _ (fun _ _ => sq_nonneg _))

theorem envelope_raw (n : ℕ) {μ : Law (𝓞 F)} {s} (h : μ.supp ⊆ s) :
    envelope n μ = raw n s μ.weight := by
  funext τ
  simp only [envelope,μ.avg_eq_sum _ h,Complex.real_smul, ← mul_assoc,raw]

theorem envelope_le (n : ℕ) {μ ν : Law (𝓞 F)} (h : ν.supp ⊆ μ.supp) (τ) :
    envelope n ν τ ≤ 2 * envelope n μ τ +
      2 * raw n μ.supp (fun x => ν.weight x - μ.weight x) τ := by
  rw [envelope_raw n h,envelope_raw n (Subset.refl _)]
  simp only [raw,mul_left_comm (2:ℝ) ((cost F)^2),← Law.avg_const_mul,← mul_add,
    ← Law.avg_add,Complex.ofReal_sub,sub_mul,sum_sub_distrib]
  have ht (u v : ℂ) : ‖u‖^2 ≤ 2 * (‖v‖^2 + ‖u-v‖^2) := by
    calc
      _ ≤ (‖u-v‖ + ‖v‖)^2 := by gcongr; simpa using norm_add_le (u-v) v
      _ ≤ _ := by nlinarith [sq_nonneg (‖u-v‖ - ‖v‖)]
  exact Law.avg_mono _ fun _ _ => mul_le_mul_of_nonneg_left (ht ..) (sq_nonneg _)

/-- Envelope controls the squared norm in a whole tile. -/
theorem cf_le (hn : 0 < n) {μ : Law (𝓞 F)} (h : ∀ x ∈ μ.supp, ‖coord x‖ ≤ n)
    {ξ τ : Freq F} (hξ : ‖ξ-τ‖ ≤ (n:ℝ)⁻¹) : ‖cf μ ξ‖ ^ 2 ≤ envelope n μ τ := by
  have e : cf μ ξ = (tests n).avg (fun j =>
      factor n (ξ-τ) j * μ.avg (fun x => patch n x j * wave τ x)) := by
    simp only [← Law.avg_const_mul, ← mul_assoc]
    rw [Law.avg_comm]
    exact Law.avg_congr fun x hx => by
      rw [Law.avg_mul_const,reconstruct hn (h x hx), ← wave_add_left, sub_add_cancel]
  rw [e,envelope,← Law.avg_const_mul]
  refine (Law.sq_norm_avg_le ..).trans (Law.avg_mono _ (fun j _ => ?_))
  rw [norm_mul,mul_pow]
  gcongr
  exact factor_norm hn hξ j

theorem sum_raw (hn : 0 < n) {s : Finset (𝓞 F)}
    (hs : ∀ x ∈ s, ‖coord x‖ < n / (2:ℝ)) (w : 𝓞 F → ℝ) :
    ∑ τ ∈ mesh F n, raw n s w τ ≤
      cost F ^ 2 * (∑ x ∈ s, ((n:ℝ)^dim F * |w x|) * |w x|) := by
  have hi (x) (hx : x ∈ s) (y) (hy : y ∈ s) (hd : (n:𝓞 F) ∣ x-y) : x = y := by
    refine sub_eq_zero.mp (zero_of_dvd_small hd ?_)
    rw [map_sub]
    exact (norm_sub_le ..).trans_lt (by linarith [hs x hx,hs y hy])
  simp only [raw, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [← Law.avg_sum]
  refine Law.avg_le _ fun j _ => ?_
  rw [parseval hn s hi,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc,← sq]
  gcongr
  exact mul_le_of_le_one_right (abs_nonneg _) (patch_norm ..)

end Tile

/-! ## At our scales -/

def tileDen [Step] (b : ℕ) := T * X^b

def tiles (F : Type) [Field F] [NumberField F] [Step] (b : ℕ) :=
  mesh F (tileDen b)

def tile [Step] (b : ℕ) (ξ : Freq F) :=
  snap (tileDen b) ξ

theorem tileDen_pos [Step] (b : ℕ) : 0 < tileDen b := by
  unfold tileDen
  exact Nat.pos_of_neZero _

theorem tileDen_spec (b : ℕ) :
    (↑X ^ b ≪≪[base] ↑(tileDen b)) ∧
    (↑(tileDen b) ≪[modest] ↑X ^ b) := by
  simp only [tileDen,Nat.cast_mul,Nat.cast_pow]
  constructor <;> price [largeT,largeX,modestT]

theorem tile_mem [Step] (b : ℕ) (ξ : Freq F) : tile b ξ ∈ tiles F b :=
  snap_mem (tileDen_pos b) ξ

theorem tile_error (b : ℕ) (ξ : Fam (Freq F)) :
    ‖ξ - tile b ξ‖ ≪[base] (↑X ^ b)⁻¹ :=
  Price.trans (.of_norm_le (always (snap_norm ..)))
    (by price [tileDen_spec b,largeX])

/-- Here and later a convenient notation-free triangle estimate
for the price of a difference. -/
theorem price_triangle {E : Type*} [SeminormedAddCommGroup E]
    {x y z : Fam E} {C : Cut} {r : Fam ℝ}
    (h : ‖x-y‖ ≪[C] r) (k : ‖z-y‖ ≪[C] r) : ‖x-z‖ ≪[C] r := by
  simpa using h.norm_add (k.congr_left (always (norm_sub_rev ..)))

variable {b : ℕ} {μ ν : Fam (Law (𝓞 F))}

theorem tile_close {ξ η : Fam (Freq F)} (h : Ev (tile b ξ = tile b η)) :
    ‖ξ - η‖ ≪[base] (↑X ^ b)⁻¹ :=
  price_triangle (tile_error b ξ) ((tile_error b η).congr_left
    (h.mono fun _ hi => by rw [hi]))

namespace Thick

theorem size_tiles (h : Thick (↑X ^ b) μ) :
    Ev (∀ x ∈ μ.supp, ‖coord x‖ < tileDen b / (2:ℝ)) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  price [h.size x hx,tileDen_spec b]

theorem atom_tiles (h : Thick (↑X ^ b) μ) (x : Fam (𝓞 F)) :
    ↑(tileDen b) ^ dim F * μ.weight x ≪[modest] 1 := by
  price [h.atom x,(tileDen_spec b).2.pow (dim F),largeX]

open Tile

theorem raw_price (h : Thick (↑X ^ b) μ) {w : Fam (𝓞 F → ℝ)}
    (hw : ∀ x : Fam (𝓞 F), ↑(tileDen b) ^ dim F * w x ≪[modest] 1) :
    (∑ τ ∈ tiles F b, raw (tileDen b) μ.supp w τ) ≪[modest]
      ∑ x ∈ μ.supp, |w x| := by
  refine Price.trans (.of_le (always (sum_nonneg fun _ _ => raw_nonneg ..))
    (h.size_tiles.mono fun _ hi => sum_raw (tileDen_pos b) hi w)) ?_
  refine Price.const_mul (Price.sum_variable_abs fun x _ => ?_) _
  price [hw x]

theorem energy (h : Thick (↑X ^ b) μ) :
    (∑ τ ∈ tiles F b, envelope (tileDen b) μ τ) ≪[modest] 1 := by
  simpa only [envelope_raw _ (Subset.refl _),abs_of_nonneg (Law.nonneg ..), Law.total] using
    h.raw_price h.atom_tiles

theorem energy_refines (h : Thick (↑X ^ b) μ) (hr : Refines ν μ) :
    ∃ g : Fam (Freq F → ℝ),
      Ev (∀ τ, 0 ≤ g τ ∧
        envelope (tileDen b) ν τ ≤ 2 * envelope (tileDen b) μ τ + g τ) ∧
      (∑ τ ∈ tiles F b, g τ) ≪≪[modest] 1 := by
  refine ⟨_,hr.sub.mono (fun _ hi τ => ⟨?_,envelope_le _ hi τ⟩),?_⟩
  · exact mul_nonneg zero_le_two (raw_nonneg ..)
  · simp only [← mul_sum]
    refine ((h.raw_price ?_).trans_saving hr.difference).const_mul _
    intro x
    simp only [mul_sub]
    exact ((h.refines hr).atom_tiles x).sub (h.atom_tiles x)

end Thick

/-- Tile energy profile for the transform corresponding to b slots. -/
def profile [Step] (μ : Law (𝓞 F)) (b : ℕ) :=
  Tile.envelope (tileDen b) (block μ b)

theorem profile_nonneg [Step] (μ : Law (𝓞 F)) (b : ℕ) (τ) :
    0 ≤ profile μ b τ := Tile.envelope_nonneg ..

namespace SlotLaw
variable [IsTotallyComplex F]

theorem energy (h : SlotLaw ↑X μ) (b : ℕ) :
    (∑ τ ∈ tiles F b, profile μ b τ) ≪[modest] 1 :=
  (h.block_thick b).energy

theorem energy_refines (h : SlotLaw ↑X μ) (hr : Refines ν μ) (b : ℕ) :
    ∃ g : Fam (Freq F → ℝ),
      Ev (∀ τ, 0 ≤ g τ ∧ profile ν b τ ≤ 2 * profile μ b τ + g τ) ∧
      (∑ τ ∈ tiles F b, g τ) ≪≪[modest] 1 :=
  (h.block_thick b).energy_refines (hr.blocks b)

theorem profile_bound (h : SlotLaw ↑X μ) (b : ℕ) :
    Ev (∀ ξ, ‖cf (block μ b) ξ‖ ^ 2 ≤ profile μ b (tile b ξ)) := by
  filter_upwards [(h.block_thick b).size_tiles] with i hi ξ
  exact Tile.cf_le (tileDen_pos _) (fun x hx => by linarith [hi x hx]) (snap_norm ..)

end SlotLaw

/-! ## Weyl lemma

If the transform is significant at ξ, then ξ has a strong rational
approximation with modest denominator.
-/

theorem weighted_significant {A : Type*} {C : Cut}
    {s : Fam (Finset A)} {f w : Fam (A → ℝ)}
    (hw : Ev (∀ i ∈ s, 0 ≤ w i)) (he : (∑ i ∈ s, w i) ≪[C] 1)
    (h : 1 ≪[C] ∑ i ∈ s, f i * w i) :
    ∃ i : Fam A, Ev (i ∈ s) ∧ 1 ≪[C] f i := by
  obtain ⟨i,hi,hne,hs⟩ := saturate_sum (h.ne (always one_ne_zero)) hw
  exact ⟨i,hi,by price [h,he,hne,hs]⟩

/-- First, splitting off one slot, get many labels whose corresponding
pullbacks all hit one tile. -/
theorem SlotLaw.many_hits [IsTotallyComplex F] (h : SlotLaw ↑X μ)
    {ξ : Fam (Freq F)} (hξ : 1 ≪[modest] ‖cf (block μ (b+1)) ξ‖) :
    ∃ s : Fam (Finset (𝓞 F)), Ev (s ⊆ μ.supp) ∧ (↑X^dim F ≪[modest] ↑(#s)) ∧
      ∃ τ : Fam (Freq F), Ev (∀ x ∈ s, tile b (pull x ξ) = τ) := by
  classical
  let f : Fam (𝓞 F → Freq F) := fun x => tile b (pull x ξ)
  let ν : Fam (Law (Freq F)) := μ.map f
  have hs : 1 ≪[modest] ∑ τ ∈ tiles F b, ν.weight τ * profile μ b τ := by
    refine price_via (‖cf (block μ (b+1)) ξ‖ ^ 2) (by price [hξ])
      (.of_le (always (sq_nonneg _)) ?_)
    filter_upwards [h.profile_bound b] with i hi
    have e : ν.supp ⊆ tiles F b := by
      intro τ hτ
      obtain ⟨x,-,rfl⟩ := Law.mem_supp_map.mp hτ
      exact tile_mem ..
    calc
      _ ≤ μ.avg (fun x => profile μ b (f x)) := by
        rw [cf_block_succ]
        exact (Law.sq_norm_avg_le ..).trans (Law.avg_mono _ fun x _ => hi _)
      _ = _ := (μ.avg_map f _).symm.trans (ν.avg_eq_sum _ e)
  obtain ⟨τ,-,hτ⟩ := weighted_significant
    (always fun _ _ => profile_nonneg ..) (h.energy b) hs
  let s : Fam (Finset (𝓞 F)) := {x ∈ μ.supp | f x = τ}
  refine ⟨s,always (by intro; exact filter_subset ..),?_,τ,always
    (fun _ hx => (mem_filter.mp hx).2)⟩
  have e : Ev (ν.weight τ = ∑ x ∈ s, μ.weight x) :=
    always (by intro; rw [show ν = μ.map f from rfl,Law.weight_map,Law.prob_sum])
  have hm := Price.sum_card (s:=s) (fun x _ => h.atom x)
  price [hm,hτ,e]

/-- Translate the set by many steps in a chosen direction;
if K copies would oversaturate the box, we get a difference. -/
theorem difference_multiple
    (s : Fam (Finset (𝓞 F))) (hs : ∀ x : Fam (𝓞 F), Ev (x ∈ s) → ‖coord x‖ ≪[base] ↑X)
    (K : Fam ℕ) (hK : ↑X ^ dim F ≪≪[base] ↑(#s) * K)
    (v : Fam (𝓞 F)) (hv : ↑K * ‖coord v‖ ≪[base] ↑X) :
    Ev (∃ p : ℕ, 0 < p ∧ p ≤ K ∧ ∃ x ∈ s, x + p • v ∈ s) := by
  classical
  let f : Fam (𝓞 F × ℕ → 𝓞 F) := fun z => z.1 + z.2 • v
  let t : Fam (Finset (𝓞 F)) := (s ×ˢ range K).image f
  have ht : ↑(#t) ≪[base] ↑X ^ dim F := by
    refine price_card_of_dense_bound t (by price [largeX]) (fun y hy => ?_)
    obtain ⟨z,hz⟩ := ev_exists.mp (hy.mono fun _ => mem_image.mp)
    have hx := hs z.1 (hz.mono fun _ hi => (mem_product.mp hi.1).1)
    have hn := cast_le (hz.mono fun _ hi => (mem_range.mp (mem_product.mp hi.1).2).le)
    refine (hx.norm_add (show ‖z.2 • coord v‖ ≪[base] ↑X from
      Price.trans (.of_norm_le (always norm_nsmul_le)) (by price [hn,hv]))).congr_left ?_
    filter_upwards [hz] with i hi; rw [← hi.2]
    simp only [f,map_add,map_nsmul]
  have hc : Ev ((#t : ℝ) < #(s ×ˢ range K)) := by
    simp only [card_product,card_range,Nat.cast_mul]
    price [ht,hK]
  filter_upwards [hc] with i hi
  obtain ⟨⟨x,a⟩,hx,⟨y,b⟩,hy,hne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (Nat.cast_lt.mp hi) (fun _ => mem_image_of_mem f)
  simp only [mem_product,mem_range] at hx hy
  change x + a • v = y + b • v at e
  rcases lt_trichotomy a b with h|rfl|h
  · refine ⟨b-a,by omega,by omega,y,hy.1,?_⟩
    rw [sub_nsmul _ h.le,← sub_eq_add_neg,← add_sub_assoc,← e, add_sub_cancel_right]
    exact hx.1
  · exact (hne (Prod.ext (add_right_cancel e) rfl)).elim
  · refine ⟨a-b,by omega,by omega,x,hx.1,?_⟩
    rw [sub_nsmul _ h.le,← sub_eq_add_neg,← add_sub_assoc,e,add_sub_cancel_right]
    exact hy.1

/-- Pullback collisions for the directions n times 1.
There is a modest K so the argument works for n up to X/K. -/
theorem SlotLaw.steps [IsTotallyComplex F] (h : SlotLaw ↑X μ)
    {ξ : Fam (Freq F)} (hξ : 1 ≪[modest] ‖cf (block μ (b+1)) ξ‖) :
    ∃ K : Fam ℕ, (↑K ≍[modest] 1) ∧
      ∀ n : Fam ℕ, (↑K * n ≪[base] ↑X) →
      ∃ p : Fam ℕ, Ev (0 < p) ∧ (↑p ≍[modest] 1) ∧
        ‖(p*n) • ξ‖ ≪[base] (↑X ^ b)⁻¹ := by
  obtain ⟨s,hs,hc,τ,ht⟩ := h.many_hits hξ
  obtain ⟨d,-,hd⟩ := widen_power_nat largeB hc.ratio
  let K : Fam ℕ := B ^ d
  have hK : ↑X ^ dim F ≪≪[base] ↑(#s) * K := by
    simp only [K,Nat.cast_pow]; price [largeX,hc,hd.base]
  have hk : ↑K ≍[modest] 1 := by
    simpa only [K,Nat.cast_pow,one_pow] using
      (show ↑B ≍[modest] 1 by price [largeB]).pow d
  refine ⟨K,hk,fun n hn => ?_⟩
  let v : Fam (𝓞 F) := n • 1
  have hv : ↑K * ‖coord v‖ ≪[base] ↑X := by
    simp only [v,map_nsmul]
    have he := Price.of_norm_le (C:=base) (always
      (norm_nsmul_le (n:=n) (a:=coord (1:𝓞 F))))
    price [hn,he]
  obtain ⟨p,hp⟩ := ev_exists.mp (difference_multiple s
    (fun x hx => h.size x ((hs.and hx).mono fun _ hi => hi.1 hi.2)) K hK v hv)
  obtain ⟨hp,hp'⟩ := ev_and.mp hp
  obtain ⟨hle,hp'⟩ := ev_and.mp hp'
  refine ⟨p,hp,by price [cast_le hle,hk,cast_one_le (hp.mono fun _ hi => hi.ne')],?_⟩
  obtain ⟨x,hx⟩ := ev_exists.mp hp'
  have ht' : Ev (tile b (pull (x + p • v) ξ) = tile b (pull x ξ)) :=
    (ht.and hx).mono fun _ hi => (hi.1 _ hi.2.2).trans (hi.1 _ hi.2.1).symm
  exact (tile_close ht').congr_left (always (by
    intro; rw [pull_add,add_sub_cancel_left]
    unfold v; rw [← mul_smul,nsmul_one,pull_nat]))

/-- Inverse exponential sum bound for free blocks. -/
theorem SlotLaw.approx [IsTotallyComplex F] (h : SlotLaw ↑X μ)
    (hb : 3 ≤ b)
    {ξ : Fam (Freq F)} (hξ : 1 ≪[modest] ‖cf (block μ b) ξ‖) :
    ∃ θ : Fam (Freq F), Low θ ∧ ‖ξ-θ‖ ≪[modest] (↑X ^ b)⁻¹ := by
  obtain _|b := b
  · cases hb
  obtain ⟨K,hK,hs⟩ := h.steps hξ
  obtain ⟨p,hp,hpb,h1⟩ := hs 1 (by simp; price [hK,hugeX])
  simp only [mul_one] at h1
  let n : Fam ℕ := ⌈(X:ℝ)/K⌉₊
  have hn : ↑n ≍[base] ↑X / K := comparable_ceil (by price [hK,hugeX])
  obtain ⟨q,-,hqb,h2⟩ := hs n (by price [hn,hK])
  have hb' : (1:ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  have hm : ↑(q*n) ≍[modest] ↑X := by
    simp only [Nat.cast_mul]
    price [hqb,hn,hK]
  -- Compare norms for p·ξ and its large multiple. No wraparound
  -- since X^b has degree at least two.
  have he : Ev (↑(q*n) * ‖p • ξ‖ ≤ (1:ℝ)/2) := by
    price [hm,h1,hugeX] scale [hb']
  have ht : ↑(q*n)*‖p • ξ‖ ≪[base] ↑p * ‖(q*n) • ξ‖ := by
    apply Price.of_le (always (by intro; positivity))
    filter_upwards [he] with i hi
    rw [← norm_nsmul_small hi,smul_comm]
    exact norm_nsmul_le
  refine ⟨snap p ξ,Low.killed hp (hp.mono fun _ hi =>
    (mem_mesh hi).mp (snap_mem hi ξ)) hpb.1,?_⟩
  simp only [snap,sub_sub_cancel,pow_succ]
  exact Price.trans (.of_norm_le (always (divide_le ..)))
    (by price [hm,ht,h2,hpb,hugeX])


end OAI.NumberTheory.Transcendence.MixedTate.Interpolation
