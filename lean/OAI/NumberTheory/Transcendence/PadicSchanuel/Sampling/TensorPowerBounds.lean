module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.LaurentCost
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Laurent.Fourier
public import OAI.NumberTheory.Transcendence.Schanuel.VolumeComparison.Translations

/-!
# Tensor power and coefficient bounds for Laurent rows

Decompose a tensor power by port multiplicity and Laurent exponent.
The numbers of relevant indices grow polynomially. Local height bounds
control the cost of the summands. A lower estimate follows by allowing
phase choices for a fixed coefficient. These estimates give the upper
and lower comparisons for the common Laurent-matrix cost.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.Power

open PeriodRelations Schanuel Presentation ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue Places PlaceComparison
open Tensor Tensor.Flat
open scoped Classical

variable {X J : Type} (A : Row J X) {n : ℕ}

open ModeTests

abbrev RowSector (n : ℕ) := Sector A.portLayout.net n
abbrev SectorEntries (s : RowSector A n) := (Fin n → X) × s.Seat

def pack (s : RowSector A n) : Matrix (Fin n → X) s.Seat (Laurent J) :=
  Matrix.of (fun x y => ∏ i, A.mat (x i) (y.val i))

def cert (s : RowSector A n) (a : J → ℤ) :=
  Laurent.coeffMat (pack A s) a

def paper (s : RowSector A n) (a : J → ℤ) : SectorEntries A s → ℂ :=
  vec (cert A s a)

abbrev hub (h : ℝ) := Side.east.hub h
abbrev scene (h : ℝ) := A.portLayout.scene (hub h) X

variable [Fintype J] [Fintype X]

abbrev track (σ : ℂ →+* ℂ) (z : J → ℂˣ) : RowTest X := ⟨A.eval σ z, 0⟩

def dock (s : RowSector A n) (h : ℝ) : Layout Plane (SectorEntries A s) :=
  VolumeComparison.sectorLayout (track A (.id _) 1) s (hub h)

def load (σ : ℂ →+* ℂ) (z : J → ℂˣ) (s : RowSector A n) : SectorEntries A s → ℂ :=
  VolumeComparison.sectorTensor (track A σ z) s

lemma load_eq (σ : ℂ →+* ℂ) (z : J → ℂˣ) (s : RowSector A n) :
    load A σ z s = vec (Laurent.run σ z (pack A s)) := by
  funext ⟨x,y⟩
  exact (map_prod (Laurent.eval σ z) (fun i => A.mat (x i) (y.val i)) Finset.univ).symm

def deg : ℕ := (Laurent.exists_box_family (vec A.mat)).choose

lemma pack_box (s : RowSector A n) (x y) :
    ((pack A s) x y).coeff.support ⊆ Laurent.box J (n * deg A) := by
  simpa only [pack, Matrix.of_apply, Finset.card_univ, Fintype.card_fin] using
    Laurent.prod_support_in_box (s := Finset.univ)
      (f := fun i => A.mat (x i) (y.val i)) (d := deg A)
      (fun i _ => (Laurent.exists_box_family (vec A.mat)).choose_spec (x i, y.val i))

lemma mem_box {s : RowSector A n} {a} (h : paper A s a ≠ 0) :
    a ∈ Laurent.box J (n * deg A) := by
  obtain ⟨⟨x,y⟩,hxy⟩ := Function.ne_iff.mp h
  exact pack_box A s x y (Finsupp.mem_support_iff.mpr hxy)

lemma load_sum (σ : ℂ →+* ℂ) (z : J → ℂˣ) (s : RowSector A n) :
    load A σ z s =
      ∑ a ∈ Laurent.box J (n * deg A), (Laurent.powz z a : ℂ) • (σ ∘ paper A s a) := by
  rw [load_eq]
  funext ⟨x,y⟩
  rw [Finset.sum_apply]
  exact Laurent.eval_eq_sum σ z _ (pack_box A s x y)

lemma extract {s : RowSector A n} {a} (ha : paper A s a ≠ 0)
    {w : Place} (G : Laurent.InterpolationGrid w J (n * deg A))
    (σ : ℂ →+* ℂ) (z : J → ℂˣ) :
    (Laurent.powz z a : ℂ) • (σ ∘ paper A s a) =
      ∑ j, G.w a j • load A σ (z * G.u j) s := by
  funext ⟨x,y⟩
  rw [Finset.sum_apply]
  simp_rw [load_eq]
  exact G.extract (mem_box A ha) σ z (pack_box A s x y)

lemma shift [Nonempty X] {s : RowSector A n} {a} (ha : paper A s a ≠ 0)
    {d g : ℝ} (hd : 1 ≤ d) (hx : Fintype.card X ≤ d) (hr : A.HasRoom d)
    (h t : ℝ) (hg : 0 < g) :
    Move t (dock A s h) ((dock A s (h+2*g)).map (· + -hub g))
      (n * (Real.log d * VolumeComparison.rate t g) -
        ((A.portLayout.sites.card : ℝ) + 1) * |ThermalPrice.reward t g|) := by
  obtain ⟨G⟩ := Laurent.exists_interpolationGrid (.arch 1) J (n * deg A)
  obtain ⟨z,hz⟩ : ∃ z, load A (.id _) z s ≠ 0 := by
    by_contra! bad
    exact (smul_ne_zero (Units.ne_zero _) ha) ((extract A ha G (.id _) 1).trans (by simp [bad]))
  refine VolumeComparison.shift (track A (.id _) z) s hz hd hx (Room.mono hr le_rfl ?_) .east h t hg
  rintro j ⟨i,hij⟩
  exact ⟨i, fun h => hij ((congrArg (Laurent.eval (.id _) z) h).trans (map_zero _))⟩

lemma pays_pack (s : RowSector A n) {w : Place} {c} (hc : Laurent.Pays w c A.mat) :
    Laurent.Pays w (n * c) (pack A s) := by
  let T := Matrix.of (fun (x : Fin n → X) (y : Fin n → A.portLayout.port) =>
    ∏ i, A.mat (x i) (y i))
  suffices h : Laurent.Pays w (n * c) T from
    h.submatrix Function.injective_id Subtype.val_injective
  intro z hz
  replace hc := hc z hz
  have hp : Real.exp (n*c) = ∏ _ : Fin n, Real.exp c := by
    simp [Real.exp_nat_mul]
  cases w with
  | arch σ =>
    rw [MatrixHeight.LocalBound, ← op_iff, hp]
    convert Op.pi (fun _ : Fin n => (op_iff ..).mpr hc.arch) using 1
    ext; simp [Laurent.run_apply, T]
  | fin v =>
    intro x y
    rw [hp, Laurent.run_apply]
    simp only [T, Matrix.of_apply, map_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => v.abv.nonneg _) (fun _ _ => hc _ _)

lemma pays (s : RowSector A n) (a : J → ℤ) {w : Place} {c} (hc : Laurent.Pays w c A.mat) :
    MatrixHeight.LocalBound w (n * c) (cert A s a) :=
  (pays_pack A s hc).coeff a

def send (s : RowSector A n) : SectorEntries A s → (Fin n → X × A.portLayout.port) :=
  VolumeComparison.sectorEmbedding (track A (.id _) 1) s

lemma send_local (s : RowSector A n) (h : ℝ) :
    (dock A s h).Local ((scene A h).pow n) (send A s) :=
  VolumeComparison.sectorEmbedding_local (track A (.id _) 1) s (hub h)

lemma send_inj (s : RowSector A n) : Function.Injective (send A s) :=
  VolumeComparison.sectorEmbedding_injective (track A (.id _) 1) s

def sites (h : ℝ) := insert (hub h) (scene A h).finite_supp.toFinset

omit [Fintype J] in
lemma sites_ne (h : ℝ) : (sites A h).Nonempty := Finset.insert_nonempty ..

omit [Fintype J] in
lemma scene_supp (h : ℝ) (n : ℕ) : ((scene A h).pow n).supp ⊆ sites A h := by
  simp only [sites, Finset.coe_insert, Set.Finite.coe_toFinset]
  exact ((scene A h).supp_pow n).trans (Set.subset_insert ..)

lemma dock_supp (s : RowSector A n) (h : ℝ) : (dock A s h).supp ⊆ sites A h := by
  rintro z ⟨x,y,hxy⟩
  exact scene_supp A h n
    ⟨_,_,mt ((send_local A s h).rel_iff (send_inj A s) z x y).mp hxy⟩

def sheet (σ : ℂ →+* ℂ) (z : J → ℂˣ) : X × A.portLayout.port → ℂ :=
  vec (A.eval σ z).mat

lemma load_pull (σ : ℂ →+* ℂ) (z : J → ℂˣ) (s : RowSector A n) :
    load A σ z s = tpow (sheet A σ z) n ∘ send A s := rfl

lemma cover (σ : ℂ →+* ℂ) (z : J → ℂˣ) (n : ℕ) :
    tpow (sheet A σ z) n =
      ∑ s : RowSector A n, Function.extend (send A s) (load A σ z s) 0 := by
  refine (VolumeComparison.cover (track A σ z) n).symm.trans (Finset.sum_congr rfl fun s _ => ?_)
  funext w
  have : VolumeComparison.slice (track A σ z) s w =
      ∑ p, load A σ z s p * (if send A s p = w then 1 else 0) := VolumeComparison.extend _ _ _
  rw [this]
  by_cases h : w ∈ Set.range (send A s)
  · obtain ⟨p,rfl⟩ := h
    simp [(send_inj A s).eq_iff, (send_inj A s).extend_apply]
  · rw [Function.extend_apply' _ _ _ h]
    simp [show ∀ p, send A s p ≠ w from fun p e => h ⟨p,e⟩]

lemma sheet_pow_ne [Nonempty X] (σ : ℂ →+* ℂ) (z : J → ℂˣ) (n : ℕ) :
    tpow (sheet A σ z) n ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show sheet A σ z ≠ 0 from (A.eval σ z).vec_ne)
  exact Function.ne_iff.mpr ⟨fun _ => i, by simpa using pow_ne_zero n hi⟩

/-! ## Loss and weight -/

open Filter Topology

/-- For n > 0, universal slot budget for port sectors, coefficient exponents
and InterpolationGrid samples (any one sum at a time). -/
def slots (n : ℕ) : ℕ :=
  ((2 * deg A + 2) * n) ^ (Fintype.card A.portLayout.port + Fintype.card J)

lemma bay_slots (hn : 0 < n) : Fintype.card (RowSector A n) ≤ slots A n := by
  refine (card_sector _ _).trans ?_
  unfold slots
  gcongr
  · exact Nat.mul_pos (by omega) hn
  · rw [Nat.add_mul]
    omega
  · omega

lemma grid_slots (hn : 0 < n) :
    (2 * (n * deg A) + 2) ^ Fintype.card J ≤ slots A n := by
  unfold slots
  gcongr
  · exact Nat.mul_pos (by omega) hn
  · rw [mul_comm n, ← mul_assoc, Nat.add_mul]
    omega
  · omega

lemma box_slots (hn : 0 < n) : (Laurent.box J (n * deg A)).card ≤ slots A n := by
  rw [Laurent.card_box]
  exact le_trans (Nat.pow_le_pow_left (by omega) _) (grid_slots A hn)

lemma pay_slots {D a b : ℝ}
    (h : ∀ n : ℕ, 0 < n → n * D ≤ a * Real.log (slots A n) + b) :
    D ≤ 0 := by
  have t : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  let m : ℕ := 2 * deg A + 2
  let k : ℕ := Fintype.card A.portLayout.port + Fintype.card J
  have t' : Tendsto (fun n : ℕ =>
      (a*k) * (Real.log n / n) + (a*k * Real.log m + b) / n) atTop (𝓝 0) := by
    simpa using (t.const_mul (a*k)).add
      (tendsto_const_div_atTop_nhds_zero_nat (a*k * Real.log m + b))
  refine ge_of_tendsto t' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← mul_div_assoc, ← add_div, le_div_iff₀' (by positivity)]
  apply (h n hn).trans
  rw [show slots A n = (m*n)^k from rfl, Nat.cast_pow, Real.log_pow, Nat.cast_mul,
      Real.log_mul (by unfold m; positivity) (by positivity)]
  exact le_of_eq (by ring)

def risk (h t : ℝ) : ℝ := max 0 (width (sites A h)) + t

def loss (h t : ℝ) (n : ℕ) : ℝ := risk A h t * Real.log (slots A n)

def credit (r : J → ℝ) (a : J → ℤ) : ℝ := ∑ j, (a j : ℝ) * r j

def size (X : Type) [Fintype X] := Real.log (Fintype.card X)

def weight [Nonempty X] (v : Profile) (r : J → ℝ) (h : ℝ) (s : RowSector A n) (a : J → ℤ) :=
  ice v (dock A s h) (paper A s a) + credit r a - n * h * size X

/-- Affine caps on power-sector cold bids, allowing logarithmic loss. -/
def Cap [Nonempty X] (v : Profile) (r : J → ℝ) (h b : ℝ) : Prop :=
  ∃ k c : ℝ, ∀ n : ℕ, 0 < n → ∀ (s : RowSector A n) (a), paper A s a ≠ 0 →
    weight A v r h s a ≤ n*b + k * Real.log (slots A n) + c

/-- Cold price, an asymptotic slope. -/
def price (v : Profile) (r : J → ℝ) (h : ℝ) :=
  if _ : Nonempty X then sInf {b | Cap A v r h b} else 0

variable [Nonempty X]

/-- DiskReturn-posed at one hub. -/
def ProperAt (v : Profile) (r : J → ℝ) (h : ℝ) : Prop :=
  IsGLB {b | Cap A v r h b} (price A v r h)

lemma properAt {v : Profile} {r : J → ℝ} {h}
    (hne : ∃ b, Cap A v r h b)
    (hb : ∃ c, ∀ b, Cap A v r h b → c ≤ b) : ProperAt A v r h := by
  rw [ProperAt, price, dite_eq_left ‹Nonempty X›]
  obtain ⟨c,hc⟩ := hb
  exact isGLB_csInf hne ⟨c,fun _ => hc _⟩

/-- What the bridge delivers after accounting for thermal prices.
`F` will typically be a mean of upper bounds for actual warm prices.
The estimate is for each sector and nonzero coefficient; `c` is
a height budget *before* taking powers. -/
def Receipt (v : Profile) (r : J → ℝ) (h t c F : ℝ) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (s : RowSector A n) (a), paper A s a ≠ 0 →
    ∀ (k : ℝ) (d : Plane) (m : ℝ),
      Move t (dock A s h) ((dock A s k).map (· + d)) m →
      2 * weight A v r k s a - weight A v r h s a + m ≤
        n * (F + t*c + (t/2 + 2*h - 2*k) * size X) + loss A h t n

variable {A} {v : Profile} {r : J → ℝ} {h t c F : ℝ}

lemma Receipt.cap (R : Receipt A v r h t c F) :
    Cap A v r h (F + t * (c + size X / 2)) := by
  refine ⟨risk A h t, 0, fun n hn s a ha => ?_⟩
  have hr := R hn s a ha h 0 0 (by
    rw [show (· + 0 : Plane → Plane) = id by ext; simp, Layout.map_id]
    exact Move.refl ..)
  unfold loss at hr
  linear_combination hr

lemma Receipt.bound (R : Receipt A v r h t c F) (P : ProperAt A v r h) :
    price A v r h ≤ F + t * (c + size X / 2) := P.1 R.cap

lemma Receipt.lower (R : Receipt A v r h t c F) (ht : 0 < t)
    (P : ∀ k, ProperAt A v r k)
    {d g : ℝ} (hx : Fintype.card X ≤ d) (hr : A.HasRoom d) (hg : 0 < g) :
    2 * price A v r (h+2*g) - price A v r h - penalty t g c d (Fintype.card X) ≤ F := by
  have hd : 1 ≤ d := le_trans (by exact_mod_cast Fintype.card_pos (α := X)) hx
  have hlog := Real.log_le_log (by positivity) hx
  rw [sub_le_iff_le_add, sub_le_comm]
  refine (P h).2 (fun b hb => ?_)
  rw [sub_le_iff_le_add, ← le_div_iff₀' (by norm_num : (0:ℝ)<2)]
  apply (P _).1
  obtain ⟨K,C,hb⟩ := hb
  refine ⟨(K + risk A h t)/2,
    (C + ((A.portLayout.sites.card : ℝ)+1) * |reward t g|)/2, fun n hn s a ha => ?_⟩
  have hm := R hn s a ha _ _ _ (shift A ha hd hx hr h t hg)
  unfold loss VolumeComparison.rate size at hm
  unfold penalty
  linear_combination (hb n hn s a ha + hm + n*(t/2)*hlog)/2

/-! ## Local estimates -/

/-- A common interface on thermal log-prices for a single sample.
`w` is the measuring place for actual warm prices; `src` is for
local arithmetic costs (before applying `σ`). -/
structure Meter (v : Profile) (t : ℝ) where
  w : Place
  src : Place
  σ : ℂ →+* ℂ
  pos : 0 < t
  tax : ℝ
  log : ∀ {Y : Type} [Finite Y] [Nonempty Y], Layout Plane Y → (Y → ℂ) → ℝ
  cap {Y Z : Type} [Fintype Y] [Nonempty Y] [Fintype Z] [Nonempty Z] [DecidableEq Z]
    (L : Layout Plane (Y × Z)) (M : Matrix Y Z ℂ)
    (hn : vec M ≠ 0) {c} (hc : MatrixHeight.LocalBound src c M) :
    log L (σ ∘ vec M) ≤ ice v L (vec M) + t*c + tax * size Y
  smul {Y : Type} [Finite Y] [Nonempty Y] (L : Layout Plane Y)
    {x} {c : ℂ} (hc : c ≠ 0) (hx : x ≠ 0) :
    log L (c • x) = t * Real.log (w.abv c) + log L x
  pow {Y : Type} [Finite Y] [Nonempty Y] (L : Layout Plane Y) (x) (n : ℕ) :
    log (L.pow n) (tpow x n) = n * log L x
  pull {Y Z : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
    {L : Layout Plane Y} {K : Layout Plane Z} {f : Y → Z}
    (hl : L.Local K f) (hf : Function.Injective f) {x} (hx : x ∘ f ≠ 0) :
    log L (x ∘ f) ≤ log K x
  pull_eq {Y Z : Type} [Finite Y] [Nonempty Y] [Finite Z] [Nonempty Z]
    {L : Layout Plane Y} {K : Layout Plane Z} {f : Y → Z}
    (hl : L.Local K f) (hf : Function.Injective f) (x)
    (hx : ∀ j ∉ Set.range f, x j = 0) :
    log L (x ∘ f) = log K x
  sum {Y I : Type} [Finite Y] [Nonempty Y] [Fintype I] [Nonempty I]
    {L : Layout Plane Y} {S : Finset Plane}
    (hs : S.Nonempty) (hl : L.supp ⊆ S) {x : I → Y → ℂ} (hx : ∑ i, x i ≠ 0)
    {b} (hb : ∀ i, x i ≠ 0 → log L (x i) ≤ b) :
    log L (∑ i, x i) ≤ (width S + t) * Real.log (Fintype.card I) + b

namespace Meter

/-- Current warm price. -/
def value (P : Meter v t) (A : Row J X) (h : ℝ) (z : J → ℂˣ) :=
  P.log (scene A h) (sheet A P.σ z) - (h + P.tax) * size X

variable (P : Meter v t) {Y : Type} [Finite Y] [Nonempty Y]

omit [Nonempty X] in
lemma pay_sum {I : Type} [Fintype I]
    (hi : Fintype.card I ≤ slots A n)
    {L : Layout Plane Y} (hl : L.supp ⊆ sites A h)
    {x : I → Y → ℂ} (hx : ∑ i, x i ≠ 0)
    {b} (hb : ∀ i, x i ≠ 0 → P.log L (x i) ≤ b) :
    P.log L (∑ i, x i) ≤ loss A h t n + b := by
  cases isEmpty_or_nonempty I
  · simp at hx
  refine (P.sum (sites_ne A h) hl hx hb).trans (add_le_add_left ?_ _)
  exact mul_le_mul (add_le_add_left (le_max_right ..) _)
    (Real.log_le_log (by positivity) (Nat.cast_le.mpr hi))
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := I)))
    (add_nonneg (le_max_left ..) P.pos.le)

omit [Finite Y] [Nonempty Y] in
lemma conj_ne {x : Y → ℂ} : P.σ ∘ x ≠ 0 ↔ x ≠ 0 := by
  simp [Function.ne_iff]

variable {z : J → ℂˣ}

lemma scale (L : Layout Plane Y) {x} (hx : x ≠ 0) (a : J → ℤ)
    (hz : ∀ j, P.w.abv (z j) = Real.exp (r j / t)) :
    P.log L ((Laurent.powz z a : ℂ) • x) = credit r a + P.log L x := by
  rw [P.smul L (Units.ne_zero _) hx, Laurent.log_abv_powz, credit, Finset.mul_sum]
  have ht := P.pos
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [hz, Real.log_exp]; field_simp

/-- At a fixed n, the maximum cold weight controls the warm value
at **every** phase. -/
lemma test (hn : 0 < n)
    (hc : Laurent.Pays P.src c A.mat)
    (hz : ∀ j, P.w.abv (z j) = Real.exp (r j / t))
    {b} (hb : ∀ (s : RowSector A n) (a), paper A s a ≠ 0 → weight A v r h s a ≤ b) :
    n * (P.value A h z - t*c) ≤ b + 2 * loss A h t n := by
  let B := b + n*(t*c + (h + P.tax)*size X)
  suffices hm : P.log ((scene A h).pow n) (tpow (sheet A P.σ z) n) ≤
      loss A h t n + (loss A h t n + B) by
    rw [P.pow] at hm
    unfold B at hm
    unfold value
    linear_combination hm
  have hx := sheet_pow_ne A P.σ z n
  rw [cover] at hx ⊢
  refine P.pay_sum (bay_slots A hn) (scene_supp A h n) hx ?_
  intro s hs
  rw [← P.pull_eq (send_local A s h) (send_inj A s)
    (Function.extend _ _ 0) (fun _ h => Function.extend_apply' _ _ _ h),
    Function.extend_comp (send_inj A s)]
  have hl : load A P.σ z s ≠ 0 := by
    intro he
    apply hs
    rw [he]
    funext i
    simp [Function.extend]
  rw [load_sum, ← Finset.sum_attach] at hl ⊢
  refine P.pay_sum (by rw [Fintype.card_coe]; exact box_slots A hn) (dock_supp A s h) hl ?_
  rintro ⟨a,_⟩ hne
  have hσ := (smul_ne_zero_iff.mp hne).2
  have ha := P.conj_ne.mp hσ
  rw [P.scale _ hσ _ hz]
  have hp : P.log (dock A s h) (P.σ ∘ paper A s a) ≤
      ice v (dock A s h) (paper A s a) + t*(n*c) + P.tax * size (Fin n → X) :=
    P.cap _ (cert A s a) ha (pays A s a hc)
  rw [show size (Fin n → X) = n * size X from by simp [size, Real.log_pow]] at hp
  unfold weight at hb
  unfold B
  linear_combination hp + hb s a ha

lemma upper_cap (hc : Laurent.Pays P.src c A.mat)
    (hz : ∀ j, P.w.abv (z j) = Real.exp (r j / t))
    {b} (hb : Cap A v r h b) :
    P.value A h z ≤ b + t*c := by
  obtain ⟨K,C,hb⟩ := hb
  rw [← sub_nonpos]
  apply pay_slots A (a := K + 2 * risk A h t) (b := C)
  intro n hn
  have hm := P.test hn hc hz (hb n hn)
  unfold loss at hm
  linear_combination hm

lemma upper (H : ProperAt A v r h)
    (hc : Laurent.Pays P.src c A.mat)
    (hz : ∀ j, P.w.abv (z j) = Real.exp (r j / t)) :
    P.value A h z ≤ price A v r h + t*c :=
  sub_le_iff_le_add.mp (H.2 (fun _ hb => sub_le_iff_le_add.mpr (P.upper_cap hc hz hb)))

/-- A uniform (in Meter) crude bound using just n=1. -/
lemma crude (A : Row J X) (v : Profile) (r : J → ℝ) (h t : ℝ) :
    ∃ b, ∀ (P : Meter v t) (z : J → ℂˣ), (∀ j, P.w.abv (z j) = Real.exp (r j / t)) →
      ∀ c, Laurent.Pays P.src c A.mat → P.value A h z ≤ b + t*c := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun i : RowSector A 1 × Laurent.box J (1*deg A) =>
    weight A v r h i.1 i.2)).bddAbove
  exact ⟨C + 2 * loss A h t 1, fun P z hz c hc => sub_le_iff_le_add.mp (by
    simpa using P.test Nat.zero_lt_one hc hz (h := h) (b := C)
      (fun s a ha => hC ⟨(s, ⟨a, mem_box A ha⟩), rfl⟩))⟩

/-- Extraction inequality. To get a lower bound on warm values,
assume upper bound f over a grid; then each coefficient price
is bounded in terms of f. Here the price on the left is still thermal. -/
lemma audit (hn : 0 < n)
    (G : Laurent.InterpolationGrid P.w J (n * deg A))
    (hz : ∀ j, P.w.abv (z j) = Real.exp (r j / t))
    {f} (hf : ∀ j, P.value A h (z * G.u j) ≤ f)
    {s : RowSector A n} {a} (ha : paper A s a ≠ 0) :
    P.log (dock A s h) (P.σ ∘ paper A s a) ≤
      n*f + (loss A h t n + n*(h + P.tax)*size X - credit r a) := by
  suffices hm : P.log (dock A s h) ((Laurent.powz z a : ℂ) • (P.σ ∘ paper A s a)) ≤
      loss A h t n + n*(f + (h + P.tax)*size X) by
    rw [P.scale _ (P.conj_ne.mpr ha) _ hz] at hm
    linear_combination hm
  have hx := smul_ne_zero (Laurent.powz z a).ne_zero (P.conj_ne.mpr ha)
  rw [extract A ha G] at hx ⊢
  refine P.pay_sum (G.card.trans (grid_slots A hn)) (dock_supp A s h) hx ?_
  intro j hj
  obtain ⟨hw,hl⟩ := smul_ne_zero_iff.mp hj
  rw [P.smul _ hw hl]
  rw [load_pull] at hl ⊢
  refine le_trans (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos P.pos.le
    (Real.log_nonpos (P.w.abv.nonneg _) (G.w_le_one a j)))) ?_
  refine (P.pull (send_local A s h) (send_inj A s) hl).trans ?_
  rw [P.pow]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (hf j)) (Nat.cast_nonneg _)

end Meter

end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.Power
