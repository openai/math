module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Volume
public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.RowTests
public import OAI.NumberTheory.Transcendence.Schanuel.Places.ConicProfile
public import OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Bounds

/-!
# Opposite translations of tensor sectors

We compare cold and thermal prices by partitioning tensor powers into
sectors of constant total column score.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison

open OAI.NumberTheory.Transcendence.PeriodRelations

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical

open ModeTests ThermalPrice Places Presentation

/-!
We compare thermal and exact prices on a generator row test, at finite horizontal
hub coordinate h (before subtracting length slopes). Denote

* H(h): cold price of coefficient tensor in layout h, with score t × column score;
* P(h): thermal price at one archimedean sample of the evaluated generator there.

Target estimate

    E P(h) ≥ 2 H(h+2g) − H(h) + rate * log d − t*p.

Here d is a room bound for both port and hub, and p the arithmetic height budget.
We follow K5, using variable-size rectangular sectors. Pass to large tensor powers
and restrict to one sector (of port indices) at a time: this freezes the total
column score, reducing to ordinary cold prices and enabling the bridge. Compress
to the sector's own layout; if the compressed tensor does not vanish then the
sector has at most d^n elements, thanks to the product-mass room certificate.
The bridge can now effectively trade log d nats in opposite directions.
Sum back to estimate H(h+2g) from above. This and bounding H(h) from below
by restricting are handled entirely in the cold score calculus.
-/

private theorem encode (X : Type) [Finite X] [Nonempty X] :
    Nonempty (X ↪ (Fin ⌈bits X⌉₊ → Bool)) := by
  let := Fintype.ofFinite X
  rw [Function.Embedding.nonempty_iff_card_le]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have := (bits_le_iff X _).mp (Nat.le_ceil (bits X))
  rw [Real.rpow_natCast] at this
  exact_mod_cast this

/-- One additional bit per site suffices to encode the local labels. -/
lemma exists_bit_encoding {S X : Type} [Finite X] [Nonempty X] [Nonempty S]
    (L : Layout S X) {V : Finset S} (hV : L.supp ⊆ V)
    {m : ℕ} (hm : bits X + V.card ≤ m) :
    ∃ (a : Fin m → S) (A : Fin m → X → Bool),
      (∀ i, L.At (a i) (A i)) ∧
      (∀ s x y, (∀ i, a i = s → A i x = A i y) → L.rel s x y) := by
  let I := (s : V) × Fin ⌈bits (L.Leg s)⌉₊
  have hi : (Fintype.card I : ℝ) ≤ m := by
    refine le_trans ?_ hm
    rw [bits_congr (L.legEquivOn V hV), bits_pi]
    simpa [I, Finset.sum_add_distrib] using (Finset.sum_le_sum
      (s := Finset.univ) (fun (s : V) _ =>
        (Nat.ceil_lt_add_one (bits_nonneg (L.Leg s))).le))
  obtain ⟨e⟩ : Nonempty (I ↪ Fin m) := by
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin]
    exact_mod_cast hi
  let f (s : S) := (encode (L.Leg s)).some
  refine ⟨Function.extend e (fun i => (i.1 : S)) (fun _ => Classical.arbitrary _),
    Function.extend e (fun i x => f i.1 (L.coord i.1 x) i.2) (fun _ _ => false), ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hj
      rw [e.injective.extend_apply, e.injective.extend_apply]
      exact (L.at_coord i.1).then_apply (fun y => f i.1 y i.2)
    rw [Function.extend_apply' _ _ _ hj, Function.extend_apply' _ _ _ hj]
    exact fun _ _ _ => rfl
  · intro s x y h
    by_cases hs : s ∈ V
    · rw [← L.coord_eq_iff]
      refine (f s).injective (funext fun k => ?_)
      have := h (e ⟨⟨s,hs⟩,k⟩)
      rw [e.injective.extend_apply, e.injective.extend_apply] at this
      exact this rfl
    exact L.rel_of_notMem (fun h' => hs (hV h')) _ _

lemma opposite_translation {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (L : Layout Plane X) (K : Layout Plane Y)
    {V W : Finset Plane} (hV : L.supp ⊆ V) (hW : K.supp ⊆ W)
    (t : ℝ) {d : Plane} (hd : d ≠ 0) {m : ℕ}
    (hx : bits X + V.card ≤ m)
    (hy : bits Y + W.card ≤ m) :
    ThermalPrice.Move t (L.prod K) ((L.map (· + d)).prod (K.map (· - d)))
      (m * ThermalPrice.reward t ‖d‖) := by
  obtain ⟨a,A,hA,lA⟩ := exists_bit_encoding L hV hx
  obtain ⟨b,B,hB,lB⟩ := exists_bit_encoding K hW hy
  refine ⟨Fin m, inferInstance, fun _ => d, a, b, fun i x => A i x.1, fun i x => B i x.2,
    fun i => ⟨hd, (hA i).pull (L.local_fst K), (hB i).pull (L.local_snd K)⟩, ?_, by simp⟩
  intro s x y _ ha hb
  constructor
  · intro t et
    exact lA t _ _ (fun i ei => ha i (by rw [ei]; exact et))
  · intro t et
    exact lB t _ _ (fun i ei => hb i (by rw [ei]; exact et))

/-- Per nat asymptotic bridge reward (slight underestimate). -/
def rate (t g : ℝ) : ℝ := t / 2 - 4*g - t^2/g

lemma rate_le (t : ℝ) {g : ℝ} (hg : 0 < g) :
    rate t g * Real.log 2 ≤ ThermalPrice.reward t g := by
  unfold rate ThermalPrice.reward
  have h0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2 : Real.log 2 ≤ 2 := Real.log_le_self (by norm_num)
  field_simp
  linear_combination (t^2) * h2

/-- The bridge move needed in sector selection. A single-location hub
isn't essential here. -/
lemma opposite_translation_of_card_le {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (L : Layout Plane X) (K : Layout Plane Y)
    {V W : Finset Plane} (hV : L.supp ⊆ V) (hW : K.supp ⊆ W)
    (t : ℝ) {d : Plane} {g : ℝ} (hg : 0 < g) (hd : ‖d‖ = g)
    {D : ℝ} (hD : 1 ≤ D) (n : ℕ)
    (hx : Nat.card X ≤ D ^ n) (hy : Nat.card Y ≤ D ^ n)
    {c : ℝ} (hx' : (V.card : ℝ) ≤ c) (hy' : (W.card : ℝ) ≤ c) :
    ThermalPrice.Move t (L.prod K) ((L.map (· + d)).prod (K.map (· - d)))
      (n * (Real.log D * rate t g) - (c+1) * |ThermalPrice.reward t g|) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let w := (n : ℝ) * Real.log D / Real.log 2
  have hw : 0 ≤ w := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hD)) hl.le
  let m := ⌈w + c⌉₊
  have wm : w + c ≤ m := Nat.le_ceil _
  have hc := (Nat.cast_nonneg _).trans hx'
  have den (Z : Type) [Finite Z] [Nonempty Z] (h : Nat.card Z ≤ D ^ n) :
      bits Z ≤ w := by
    apply div_le_div_of_nonneg_right _ hl.le
    rw [← Real.log_pow]
    exact Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos) h
  obtain ⟨I,i,d',a,b,A,B,h,j,k⟩ := opposite_translation L K hV hW t
    (norm_pos_iff.mp (hd.symm ▸ hg))
    ((add_le_add (den X hx) hx').trans wm) ((add_le_add (den Y hy) hy').trans wm)
  refine ⟨I,i,d',a,b,A,B,h,j, le_trans ?_ k⟩
  rw [hd]
  have h0 : 0 ≤ m - w := by linarith only [wm, hc]
  have h1 : m - w ≤ c + 1 := by
    linarith only [show (m:ℝ) < w + c + 1 from Nat.ceil_lt_add_one (add_nonneg hw hc)]
  have e : n * Real.log D = w * Real.log 2 := (div_mul_cancel₀ _ hl.ne').symm
  rw [← mul_assoc (n : ℝ), e]
  linear_combination w * rate_le t hg + (m-w) * neg_abs_le (ThermalPrice.reward t g) +
    |ThermalPrice.reward t g| * h1

/-! ### Packing -/

variable {μ : Places.Law} {v : Profile} {t : ℝ} {X : Type}
variable (r : RowTest X) {n : ℕ}

/-- Sectors and packed tensors. -/
abbrev RowSector (n : ℕ) := Sector r.g.portLayout.net n

abbrev SectorEntries (s : RowSector r n) := (Fin n → X) × s.Seat

def sectorEmbedding (s : RowSector r n) (p : SectorEntries r s) (i : Fin n) : X × r.g.portLayout.port :=
  (p.1 i, p.2.val i)

def sectorLayout (s : RowSector r n) (a : Plane) : Layout Plane (SectorEntries r s) :=
  (Layout.atom a _).prod (s.net.map wall)

def sectorTensor (s : RowSector r n) : SectorEntries r s → ℂ :=
  tpow (vec r.g.mat) n ∘ sectorEmbedding r s

def sectorScore (s : RowSector r n) : ℝ := ∑ i, r.score (s.rep i)

/-- Layout at an arbitrary hub. -/
abbrev rowLayout (a : Plane) := r.g.portLayout.scene a X

/-- Score for cold comparison. -/
def scaledScore (t : ℝ) (p : X × r.g.portLayout.port) := t * r.score p.2

lemma scored (hs : Score.IsScore r.g.portLayout.net r.score) (a : Plane) (t : ℝ) :
    Score.IsScore (rowLayout r a) (scaledScore r t) :=
  ((hs.mul t).map wall).pull (Layout.local_snd _ _)

lemma sectorEmbedding_injective (s : RowSector r n) : Function.Injective (sectorEmbedding r s) := by
  intro p q h
  exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun h i))
    (Subtype.ext (funext fun i => congrArg Prod.snd (congrFun h i)))

lemma sectorEmbedding_local (s : RowSector r n) (a : Plane) :
    (sectorLayout r s a).Local ((rowLayout r a).pow n) (sectorEmbedding r s) := by
  intro z p q h i
  exact ⟨fun e => congrFun (h.1 e) i, fun y e => h.2 y e i⟩

lemma sectorEmbedding_score (hs : Score.IsScore r.g.portLayout.net r.score)
    (s : RowSector r n) (p : SectorEntries r s) (t : ℝ) :
    Score.total (scaledScore r t) n (sectorEmbedding r s p) = t * sectorScore r s := by
  have h := sector_tpow_eq hs (p.2.property.trans s.sector_rep.symm)
  rw [tpow_apply, tpow_apply] at h
  have h' := congrArg Multiplicative.toAdd h
  simp at h'
  simp [Score.total, scaledScore, sectorEmbedding, ← Finset.mul_sum, h', sectorScore]

lemma sectorEmbedding_eval (hs : Score.IsScore r.g.portLayout.net r.score)
    (s : RowSector r n) (σ : Places.Arch) :
    tpow (vec (r.eval σ).mat) n ∘ sectorEmbedding r s =
      (Real.exp (sectorScore r s) : ℂ) • (σ ∘ sectorTensor r s) := by
  funext p
  have h := sectorEmbedding_score r hs s p 1
  simp only [Score.total, scaledScore, one_mul] at h
  simp [sectorTensor, vec, r.eval_mat, ← h, Real.exp_sum, Finset.prod_mul_distrib, mul_comm]

lemma room (s : RowSector r n) (hne : sectorTensor r s ≠ 0) {d : ℝ} (hd : 0 ≤ d) (hr : r.HasRoom d) :
    Nat.card s.Seat ≤ d ^ n := by
  obtain ⟨p,hp⟩ := Function.ne_iff.mp hne
  apply Room.card_seat hr hd p.2
  intro i
  simp only [sectorTensor, Function.comp_apply, tpow_apply, Pi.zero_apply] at hp
  exact ⟨p.1 i, Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ _)⟩

def slice (s : RowSector r n) (w : Fin n → X × r.g.portLayout.port) : ℂ :=
  if sector r.g.portLayout.net (fun i => (w i).2) = s then tpow (vec r.g.mat) n w else 0

lemma cover (n : ℕ) : ∑ s : RowSector r n, slice r s = tpow (vec r.g.mat) n := by
  funext w; simp [slice]

variable [Fintype X]

lemma extend (s : RowSector r n) (w : Fin n → X × r.g.portLayout.port) :
    slice r s w = ∑ p, sectorTensor r s p * (if sectorEmbedding r s p = w then 1 else 0) := by
  unfold slice
  split_ifs with hw
  · let p : SectorEntries r s := (fun i => (w i).1, ⟨fun i => (w i).2, hw⟩)
    have hp : sectorEmbedding r s p = w := rfl
    rw [← hp]
    simp [(sectorEmbedding_injective r s).eq_iff, sectorTensor]
  · symm
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [ite_eq_right, mul_zero]
    rintro rfl
    exact hw p.2.property

variable [Nonempty X]

/-! ### Cold decomposition -/

def coldPrice (v : Profile) (t : ℝ) (a : Plane) : ℝ :=
  Score.fee v (rowLayout r a) (vec r.g.mat) (scaledScore r t)

lemma sectorPrice_le (hs : Score.IsScore r.g.portLayout.net r.score)
    (v : Profile) (t : ℝ) (a : Plane) (s : RowSector r n) (hne : sectorTensor r s ≠ 0) :
    ice v (sectorLayout r s a) (sectorTensor r s) + t * sectorScore r s ≤ n * coldPrice r v t a := by
  rw [coldPrice, ← Score.fee_pow, ice, ← Score.fee_const _ _ hne]
  apply Score.fee_of_rate_le hne
  exact Score.rate_pull _ ((scored r hs _ _).pow n) (sectorEmbedding_local r s a)
    (fun _ => rfl) (fun p _ => (sectorEmbedding_score r hs s p t).ge)

/-- An affine bound on packed prices implies an exact bound. -/
lemma of_sectorPrice_le (hs : Score.IsScore r.g.portLayout.net r.score)
    (v : Profile) (t : ℝ) (a : Plane) {b c : ℝ}
    (h : ∀ n (s : RowSector r n), sectorTensor r s ≠ 0 →
      ice v (sectorLayout r s a) (sectorTensor r s) + t * sectorScore r s ≤ n * b + c) :
    coldPrice r v t a ≤ b := by
  let S := (rowLayout r a).finite_supp.toFinset
  have hv := v.overhead_nn S
  have slice_bound (n : ℕ) :
      n * coldPrice r v t a ≤ n * b + c + v.overhead S * Real.log (Fintype.card (RowSector r n)) := by
    rw [coldPrice, ← Score.fee_pow, ← cover]
    apply Score.fee_sum ((scored r hs a t).pow n)
    · simpa [S] using (rowLayout r a).supp_pow n
    · rw [cover]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp r.g.vec_ne
      exact Function.ne_iff.mpr ⟨fun _ => i, by
        simpa [tpow_apply] using pow_ne_zero n hi⟩
    intro s hslice
    have hne : sectorTensor r s ≠ 0 := by
      intro he
      exact hslice (funext fun w => by simp [extend, he])
    refine le_trans ?_ (h n s hne)
    rw [ice, ← Score.fee_const _ _ hne]
    apply Score.fee_of_rate_le hslice
    exact Score.rate_push _ (sectorEmbedding_local r s a) (.const ..) (extend r s)
      (fun p _ => (sectorEmbedding_score r hs s p t).le)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := ε / (v.overhead S * Real.log 2 + 1)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨n,hn,hc,hbits⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (c/δ))).and
      (eventually_bits_types r.g.portLayout.port hδ))).exists
  rw [bits_eq, Real.logb, div_le_iff₀ hl] at hbits
  have small : Real.log (Fintype.card (RowSector r n)) ≤ δ * n * Real.log 2 := by
    refine le_trans ?_ hbits
    apply Real.log_le_log (by positivity)
    rw [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast card_sector r.g.portLayout.net n
  rw [div_le_iff₀ hδ] at hc
  have hδε : δ * (v.overhead S * Real.log 2 + 1) = ε :=
    div_mul_cancel₀ _ (by positivity)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hn)
  linear_combination slice_bound n + hc + v.overhead S * small + n * hδε

/-! ### Bridge -/

lemma shift (s : RowSector r n) (hne : sectorTensor r s ≠ 0)
    {d g : ℝ} (hd : 1 ≤ d) (hx : Fintype.card X ≤ d) (hr : r.HasRoom d)
    (side : Side) (h t : ℝ) (hg : 0 < g) :
    Move t (sectorLayout r s (side.hub h)) ((sectorLayout r s (side.hub (h+2*g))).map
      (· + -side.hub g))
      (n * (Real.log d * rate t g) -
        ((r.g.portLayout.sites.card : ℝ) + 1) * |ThermalPrice.reward t g|) := by
  have e : side.hub (h + 2*g) + -side.hub g = side.hub h + side.hub g := by
    ext i
    fin_cases i <;> simp
    ring
  have norm : ‖side.hub g‖ = g := by
    simpa [abs_of_pos hg] using side.dist_hub g 0
  let W := r.g.portLayout.sites.image wall
  have hw : (s.net.map wall).supp ⊆ W := by
    rw [Layout.supp_map]
    rintro y ⟨z,⟨a,b,h⟩,rfl⟩
    have hz := r.g.portLayout.net.supp_pow n (a := z) ⟨a.val,b.val,h⟩
    exact Finset.mem_image_of_mem _ ((r.g.portLayout.mem_sites z).mpr (.inr hz))
  let M := Layout.atom (side.hub h) (Fin n → X)
  have hm : M.supp ⊆ (↑({side.hub h} : Finset Plane) : Set Plane) := by
    simpa using Layout.supp_atom (side.hub h) (Fin n → X)
  have small : Nat.card (Fin n → X) ≤ d ^ n := by
    simpa [Nat.card_eq_fintype_card] using pow_le_pow_left₀ (Nat.cast_nonneg _) hx n
  simpa only [M, sectorLayout, Layout.map_prod, Layout.map_atom, e, sub_eq_add_neg] using
    opposite_translation_of_card_le _ _ hm hw t hg norm hd n small
      (room r s hne ((by norm_num : (0:ℝ) ≤ 1).trans hd) hr)
      (c := (r.g.portLayout.sites.card : ℝ))
      (by rw [Finset.card_singleton, Nat.cast_le]; exact r.g.portLayout.sites_nonempty.card_pos)
      (Nat.cast_le.mpr Finset.card_image_le)

lemma ice_translate (hc : Score.Conic v)
    {Y : Type} [Finite Y] [Nonempty Y] (L : Layout Plane Y) (z : Plane) (x : Y → ℂ) :
    ice v (L.map (· + z)) x = ice v L x := by
  have h := hc.log_translate L x id z
  simp only [id_eq, Layout.map_id] at h
  simp only [ice, Score.logρ_eq, h]

/-- Evaluated thermal pre-price. -/
def thermalPrice (a : Plane) (w : Sample v t) : ℝ :=
  w.P.log (rowLayout r a) (vec (r.eval w.σ).mat)

lemma restriction (hs : Score.IsScore r.g.portLayout.net r.score)
    (s : RowSector r n) (hne : sectorTensor r s ≠ 0) (a : Plane) (w : Sample v t) :
    w.P.log (sectorLayout r s a) (w.σ ∘ sectorTensor r s) ≤ n * thermalPrice r a w - t * sectorScore r s := by
  have hz : (Real.exp (sectorScore r s) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have h := w.P.log_smul (sectorLayout r s a) hz (conjugated_ne w.σ hne)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp] at h
  rw [le_sub_iff_add_le', ← h, thermalPrice, ← Thermal.log_pow]
  apply Real.log_le_log (w.P.pos _ (smul_ne_zero hz (conjugated_ne w.σ hne)))
  rw [← sectorEmbedding_eval r hs s]
  exact w.P.pull_le (sectorEmbedding_local r s a) (sectorEmbedding_injective r s) _

lemma finite_mean_le {p : ℝ} (ha : MatrixHeight.MeanBound μ p r.g.mat)
    (s : RowSector r n) (hne : sectorTensor r s ≠ 0) :
    μ.fin (fun w => (Place.fin w).lmax (sectorTensor r s)) ≤ n * p := by
  obtain ⟨B,hB,h0,hp,hB'⟩ := ha
  calc
    _ ≤ μ.fin (fun w => n * B (.fin w)) := by
      refine μ.fin_mono (.lmax _) (hB.fin.const_mul _) (fun w => Place.lmax_le _ hne ?_)
      intro i
      simp only [sectorTensor, Function.comp_apply, tpow_apply, vec, map_prod]
      rw [Real.exp_nat_mul]
      conv_rhs => rw [← Fintype.card_fin n, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => AbsoluteValue.nonneg ..)
        (fun _ _ => (hB' _).entry _ _)
    _ ≤ _ := by
      rw [mean_const_mul]
      rw [Places.Law.mean_apply] at hp
      exact mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_left (μ.arch_nonneg hB.arch (fun σ => h0 _))).trans hp)
        (Nat.cast_nonneg _)

/-- The mean of every logarithmically bounded majorant dominates the translated cold prices. -/
lemma lower (hc : Score.Conic v) (b : JointMean μ v t)
    {d p g : ℝ} (hd : 1 ≤ d) (hg : 0 < g) (hx : Fintype.card X ≤ d)
    (hs : Score.IsScore r.g.portLayout.net r.score)
    (hr : r.HasRoom d) (ha : MatrixHeight.MeanBound μ p r.g.mat)
    (side : Side) (h : ℝ)
    {f : Sample v t → ℝ} (hf : SampleLogBounded f) (hw : ∀ w, thermalPrice r (side.hub h) w ≤ f w) :
    2 * coldPrice r v t (side.hub (h+2*g)) - coldPrice r v t (side.hub h) +
      Real.log d * rate t g - t * p ≤ b.arch f := by
  rw [sub_le_iff_le_add, ← le_sub_iff_add_le, sub_le_iff_le_add,
    ← le_div_iff₀' (by norm_num : (0:ℝ) < 2)]
  refine of_sectorPrice_le r hs _ _ _
    (c := ((r.g.portLayout.sites.card : ℝ)+1) * |reward t g| / 2) ?_
  intro n s hne
  have move := b.bridge (shift r s hne hd hx hr side h t hg) (sectorTensor r s) hne
  rw [ice_translate hc] at move
  have arch := b.mono (SampleLogBounded.price _ _)
    ((hf.const_mul n).sub (SampleLogBounded.const _))
    (fun w => (restriction r hs s hne (side.hub h) w).trans
      (sub_le_sub_right (mul_le_mul_of_nonneg_left (hw w) (Nat.cast_nonneg _)) _))
  rw [mean_sub, mean_const_mul, b.const] at arch
  have := b.tpos
  linear_combination (sectorPrice_le r hs v t (side.hub h) s hne + move + arch + t*finite_mean_le r ha s hne)/2

/-! ### Norm budgets for upper and uniform estimates -/

section

open scoped Matrix.Norms.L2Operator Matrix

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J]

lemma log_frobeniusNorm_le (A : Matrix I J ℂ) (hn : vec A ≠ 0) (σ : Places.Arch)
    {B : ℝ} (h : ‖A.map σ‖ ≤ Real.exp B) :
    Real.log (eu (σ ∘ vec A)) ≤ Real.log (Fintype.card I) / 2 + B := by
  have hop := (op_iff ..).mpr h
  rw [Real.log_le_iff_le_exp (eu_pos (conjugated_ne _ hn)), Real.exp_add,
    ← sq_le_sq₀ (eu_nonneg _) (by positivity), eu_sq, Fintype.sum_prod_type,
    mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat,
    mul_div_cancel₀ _ (by norm_num), Real.exp_log (by positivity)]
  refine (Finset.sum_le_sum fun i _ => ?_).trans_eq
    (show ∑ _ : I, Real.exp B ^ 2 = _ from by simp)
  simpa [eu_sq, vec] using hop.transpose.sq (Pi.single i 1)

lemma exists_logNorm_bound [Nonempty J] [DecidableEq J] (A : Matrix I J ℂ) :
    ∃ B, ArchLogBounded B ∧ ∀ σ : Places.Arch, ‖A.map σ‖ ≤ Real.exp (B σ) := by
  refine ⟨_, (ArchLogBounded.const (Real.log (Fintype.card I * Fintype.card J))).add
    (.lmax (vec A)), fun σ => ?_⟩
  rw [Real.exp_add, Real.exp_log (by positivity)]
  exact Matrix.l2_opNorm_le_of_entry _ (fun i j =>
    (Place.arch σ).le_exp_lmax (vec A) (i,j))

/-- Logarithmic bounds for the norms of the evaluated matrix and a right inverse. -/
lemma exists_rightInverse_bound [DecidableEq X] :
    ∃ B : Places.Arch → ℝ, ArchLogBounded B ∧ (∀ σ, 0 ≤ B σ) ∧ ∀ σ,
      ‖(r.eval σ).mat‖ ≤ Real.exp (B σ) ∧
        ∃ N, (r.eval σ).mat * N = (1 : Matrix X X ℂ) ∧ ‖N‖ ≤ Real.exp (B σ) := by
  obtain ⟨T,hT⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp r.g.surj
  let D := Matrix.diagonal (fun j => (Real.exp (r.score j) : ℂ))
  let E := Matrix.diagonal (fun j => (Real.exp (-r.score j) : ℂ))
  have hD : D * E = 1 := by
    simp [D, E, Matrix.diagonal_mul_diagonal, ← Complex.ofReal_mul,
      ← Real.exp_add, -Complex.ofReal_exp]
  obtain ⟨M,hM,m⟩ := exists_logNorm_bound r.g.mat
  obtain ⟨P,hP,p⟩ := exists_logNorm_bound T
  refine ⟨_, LogBoundedOn.zero.max ((hM.add (ArchLogBounded.const (Real.log ‖D‖))).max
    ((ArchLogBounded.const (Real.log ‖E‖)).add hP)), fun σ => le_max_left _ _, fun σ => ?_⟩
  have he : (r.eval σ).mat = (r.g.mat.map σ) * D := by
    ext; simp [r.eval_mat, D]
  rw [he]
  constructor
  · refine le_trans (Matrix.l2_opNorm_mul ..) (le_trans ?_
      (Real.exp_le_exp.mpr (le_max_of_le_right (le_max_left ..))))
    rw [Real.exp_add]
    exact mul_le_mul (m σ) (Real.le_exp_log _) (norm_nonneg _) (Real.exp_nonneg _)
  refine ⟨E * T.map σ, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, hD, Matrix.one_mul,
      ← Matrix.map_mul, hT, Matrix.map_one σ (map_zero _) (map_one _)]
  · refine le_trans (Matrix.l2_opNorm_mul ..) (le_trans ?_
      (Real.exp_le_exp.mpr (le_max_of_le_right (le_max_right ..))))
    rw [Real.exp_add]
    exact mul_le_mul (Real.le_exp_log _) (p σ) (norm_nonneg _) (Real.exp_nonneg _)

end

/-! ### Testing with truncated deviation -/

/-- Abstract version of the hub-limit estimate. `C` and `V` are
pre-limit cold and thermal total fees; `z` and `Z` are the total volumes.
The thermal pre-limit approaches volume uniformly (up to `err`) on
pieces cut out by the light tail gauge `B`.

Since means needn't be countably additive, we work with a bounded test,
using it to construct an upper bound at a large but **finite** hub.
-/
lemma truncate (b : JointMean μ v t)
    (C : ℝ → ℝ) (z : ℝ) (hc : Tendsto C atTop (𝓝 z))
    (V : ℝ → Sample v t → ℝ) (Z : Sample v t → ℝ)
    (hz : ∀ h w, Z w ≤ V h w)
    (A B : Sample v t → ℝ)
    (ha : SampleLogBounded A) (hb : SampleLogBounded B)
    (ha0 : ∀ w, 0 ≤ A w) (hb0 : ∀ w, 0 ≤ B w)
    (hu : ∀ h w, V h w ≤ C h + A w)
    (step D : ℝ)
    (hl : ∀ h f, SampleLogBounded f → (∀ w, V h w ≤ f w) →
      2 * C (h+step) - C h - D ≤ b.arch f)
    {err : ℝ} (herr : 0 ≤ err)
    (he : ∀ K, 0 < K → ∀ᶠ h in atTop, ∀ w, B w ≤ K → V h w ≤ Z w + err)
    (M : ℝ) :
    b.arch (fun w => min M |Z w - z|) ≤ D + 2 * b.arch A + err := by
  let W := fun w => min M |Z w - z|
  have hw : SampleLogBounded W := by
    refine SampleLogBounded.bdd |M| ?_
    intro w
    exact abs_le.mpr ⟨le_min (neg_abs_le _) ((neg_nonpos.mpr (abs_nonneg M)).trans
      (abs_nonneg _)), (min_le_left ..).trans (le_abs_self _)⟩
  have hz' (w) : Z w ≤ z + A w :=
    ge_of_tendsto' (hc.add_const _) (fun h => (hz h w).trans (hu h w))
  have approx (K : ℝ) (hK : 0 < K) :
      2 * z - z - D ≤ max z z + err + 2 * b.arch A +
        |M| * b.arch B / K - b.arch W := by
    have hs : Tendsto (fun h => C (h + step)) atTop (𝓝 z) :=
      hc.comp (tendsto_atTop_add_const_right _ step tendsto_id)
    refine le_of_tendsto_of_tendsto ((hs.const_mul _ |>.sub hc).sub_const _)
      ((((hc.max tendsto_const_nhds).add_const _).add_const _).add_const _ |>.sub_const _) ?_
    filter_upwards [he K hK] with h hh
    rw [← b.const (max (C h) z + err), ← mean_const_mul, ← mean_const_mul,
      ← mean_div_const, ← mean_add, ← mean_add, ← mean_sub]
    apply hl
    · exact (((SampleLogBounded.const _).add (ha.const_mul _)).add
        ((hb.const_mul _).div_const _)).sub hw
    intro w
    rcases le_total (B w) K with hgood | hbad
    · have h1 : W w ≤ z - Z w + 2 * A w := by
        refine (min_le_right ..).trans (abs_le.mpr ⟨?_, ?_⟩)
        · linear_combination 2 * ha0 w
        · linear_combination 2 * hz' w
      have h2 : 0 ≤ |M| * B w / K :=
        div_nonneg (mul_nonneg (abs_nonneg _) (hb0 w)) hK.le
      linear_combination hh w hgood + h1 + le_max_right (C h) z + h2
    · have h1 : W w ≤ |M| * B w / K :=
        ((min_le_left ..).trans (le_abs_self _)).trans
          ((le_div_iff₀ hK).mpr (mul_le_mul_of_nonneg_left hbad (abs_nonneg _)))
      linear_combination hu h w + le_max_left (C h) z + herr + ha0 w + h1
  have tail := tendsto_const_nhds (x := |M| * b.arch B) |>.div_atTop
    (tendsto_id (α := ℝ) (x := atTop))
  have h := ge_of_tendsto ((tail.const_add _).sub_const _)
    (by filter_upwards [eventually_gt_atTop 0] with K hk using approx K hk)
  rw [max_self] at h
  change b.arch W ≤ _
  linear_combination h

def scaledColdPrice (v : Profile) (t : ℝ) (side : Side) (h : ℝ) :=
  let N : ℝ := Fintype.card X
  N * (coldPrice r v t (side.hub h) - h * Real.log N)

def scaledThermalPrice (side : Side) (h : ℝ) (w : Sample v t) :=
  Fintype.card X * (r.eval w.σ).fee ⟨t,w.P,side⟩ h

lemma scaledThermalPrice_eq (side : Side) (h : ℝ) (w : Sample v t) :
    scaledThermalPrice r side h w = Fintype.card X *
      (thermalPrice r (side.hub h) w - (h + t/2) * Real.log (Fintype.card X)) := by
  rw [scaledThermalPrice, Gen.fee, Gen.face_eq]
  rfl

lemma le_mean_of_majorant (hc : Score.Conic v) (b : JointMean μ v t)
    {d p g : ℝ} (hd : 1 ≤ d) (hg : 0 < g) (hx : Fintype.card X ≤ d)
    (hs : Score.IsScore r.g.portLayout.net r.score)
    (hr : r.HasRoom d) (ha : MatrixHeight.MeanBound μ p r.g.mat)
    (side : Side) (h : ℝ) (f : Sample v t → ℝ)
    (hf : SampleLogBounded f) (hw : ∀ w, scaledThermalPrice r side h w ≤ f w) :
    2 * scaledColdPrice r v t side (h+2*g) - scaledColdPrice r v t side h -
      d * (t*p + 4*g + t^2/g * Real.log d) ≤ b.arch f := by
  let N : ℝ := Fintype.card X
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hd' := hn.trans_le hx
  have hl := lower r hc b hd hg hx hs hr ha side h
    ((hf.div_const N).add (SampleLogBounded.const ((h + t/2) * Real.log N)))
    (fun w => sub_le_iff_le_add.mp ((le_div_iff₀' hn).mpr (by
      simpa only [scaledThermalPrice_eq] using hw w)))
  rw [mean_add, mean_div_const, b.const, ← sub_le_iff_le_add, le_div_iff₀' hn, rate] at hl
  have hlog : N * (Real.log d - Real.log N) ≤ d := by
    rw [← le_div_iff₀' hn, ← Real.log_div hd'.ne' hn.ne']
    exact Real.log_le_self (div_nonneg hd'.le hn.le)
  have hlog' := Real.log_le_log hn hx
  have := b.tpos
  have := ha.nonneg
  have := Real.log_nonneg hd
  simp only [scaledColdPrice]
  linear_combination hl + 4*g*hlog + N*(t/2)*hlog' + (t*p + t^2/g * Real.log d)*hx

lemma scaledThermalPrice_le (b : JointMean μ v t) {d p : ℝ} (hx : Fintype.card X ≤ d)
    (ha : MatrixHeight.MeanBound μ p r.g.mat) (side : Side)
    (hu : ∀ a (w : Sample v t), thermalPrice r a w ≤ coldPrice r v t a +
      t * Real.log (eu (w.σ ∘ vec r.g.mat))) :
    ∃ A : Sample v t → ℝ, SampleLogBounded A ∧ (∀ w, 0 ≤ A w) ∧
      b.arch A ≤ d * (t*p) ∧ ∀ h w, scaledThermalPrice r side h w ≤ scaledColdPrice r v t side h + A w := by
  obtain ⟨M,hM,h0,hp,hm⟩ := ha
  have ht := b.tpos
  have hd : 0 ≤ d := (Nat.cast_nonneg _).trans hx
  refine ⟨_, ((hM.arch.comp Sample.σ).const_mul t).const_mul d,
    fun w => mul_nonneg hd (mul_nonneg ht.le (h0 _)), ?_, ?_⟩
  · rw [mean_const_mul, mean_const_mul, b.project (fun σ => M (.arch σ))]
    rw [Places.Law.mean_apply] at hp
    gcongr
    exact (le_add_of_nonneg_right (μ.fin_nonneg hM.fin (fun _ => h0 _))).trans hp
  · intro h w
    have hz := h0 (.arch w.σ)
    rw [scaledThermalPrice_eq]
    simp only [scaledColdPrice]
    linear_combination (Fintype.card X : ℝ) * hu (side.hub h) w +
      (Fintype.card X * t) * log_frobeniusNorm_le r.g.mat r.g.vec_ne w.σ (hm _).arch +
      (t * M (.arch w.σ)) * hx

end OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison
