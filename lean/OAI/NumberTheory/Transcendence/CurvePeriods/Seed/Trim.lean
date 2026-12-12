module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Start
public import OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Spec
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import OAI.NumberTheory.Transcendence.Tensor.Dual.Symmetric
import Mathlib.NumberTheory.Bertrand

/-!
# Trimming & bypass

The finishing price saving (§i10) concerns the scalar register when
we trim light lanes (truncate the corresponding variables by
weighted degree). This file gives the mechanism, including the parameters.

* Expand trimming in clock terms, and translate to an operator
  restriction: this requires only small derivative overhead.
* Packet bypass for the needed operators. Reconstruct a cell's output
  using jet centers made of active and passive addresses. Active
  addresses go through B; passive addresses ride the direct A–C wire.
  That's where the saving will come from.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

open Pace Shape Filter Topology
open MvPolynomial
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open OAI.NumberTheory.Transcendence.Tensor (bits)

variable {L : ℕ}

namespace Trimming

/-! ## Light-lane shift expansion -/

abbrev Indices (p : Pace L) := Cells L → Monos p.D

def charge (p : Pace L) (e : Indices p) : ℝ :=
  ∑ c, ∑ i, (p.w i : ℝ) * (e c i).val

def Low (p : Pace L) (e : Indices p) : Prop :=
  charge p e < lam L * p.N

variable (p : Pace L) (s : ℕ) (Hvy : Finset (Lane L))
  {T : Type} [CommRing T]

theorem charge_le (e : Indices p) : charge p e ≤ (m L : ℝ)^2 * p.N := by
  have h (c i) : (p.w i : ℝ) * (e c i).val ≤ p.N := by
    rw [← p.wD i]
    gcongr
    exact (e c i).isLt.le
  calc
    charge p e ≤ ∑ _ : Cells L, ∑ _ : Samples L, (p.N : ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => h _ _
    _ = _ := by simp [Cells, Samples, sq, mul_assoc]

theorem Low.le_extra {p : Pace L} {e : Indices p} (h : Low p e) (hr : Rounded p) (c i) :
    (e c i).val ≤ extra p i := by
  have lo : (p.w i : ℝ) * (e c i).val ≤ charge p e := by
    unfold charge
    apply le_trans _ (Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ c))
    exact Finset.single_le_sum (f := fun j => (p.w j : ℝ) * (e c j).val)
      (fun _ _ => by positivity) (Finset.mem_univ i)
  have hw := p.w_pos i
  rw [← Nat.cast_le (α := ℝ), hr.extra_eq,
    ← mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < p.w i), mul_left_comm _ (lam L), p.wD]
  exact lo.trans (le_of_lt h)

def slicing (S : Finset (Lane L)) {s : ℕ} (x : Vars L → T)
    (off : Offset L s) (i : Samples L) : T :=
  ∑ l ∈ S, ((off l).val : T) * x (l,i)

def lightFactor (x : Vars L → T) (co : CellOps p s) (i : Samples L) (t : ℕ) : T :=
  pascal (slicing Hvyᶜ x co.1 i) (co.2 i).deriv ((co.2 i).deriv + t)

def termAt (x : Vars L → T) (e : Indices p) (z : (scalarShape p s).Idx) : T :=
  let co := z.2.2.1
  ∏ c, ∏ i, lightFactor p s Hvy x (co c) i (e c i).val *
    op (slicing Hvy x (co c).1 i)
      (((co c).2 i).deriv + (e c i).val) ((co c).2 i).mul
      (z.2.2.2 c i).val (z.2.1 c i).val

theorem scalar_expand (x : Vars L → T) (z : (scalarShape p s).Idx) :
    scalarAt p s x z = ∑ e, termAt p s Hvy x e z := by
  have hs (off : Offset L s) (i) : step x off i = slicing Hvy x off i + slicing Hvyᶜ x off i :=
    (Finset.sum_add_sum_compl ..).symm
  simp only [scalarAt, hs, op_add _ _ _ _ _ _ (Fin.isLt _),
    ← Fin.sum_univ_eq_sum_range, Fintype.prod_sum]
  simp only [termAt, lightFactor, pascal, Nat.add_sub_cancel_left]

abbrev lowSet (p : Pace L) := {e // Low p e}

open Classical in
def trimAt (x : Vars L → T) (z : (scalarShape p s).Idx) : T :=
  ∑ e : lowSet p, termAt p s Hvy x e.val z

theorem map_trimAt {S : Type} [CommRing S] (f : T →+* S) (x : Vars L → T) (z) :
    f (trimAt p s Hvy x z) = trimAt p s Hvy (f ∘ x) z := by
  simp [trimAt, termAt, lightFactor, slicing, map_op, map_pascal]

def trim : (scalarShape p s).Idx → MvPolynomial (Vars L) ℂ :=
  trimAt p s Hvy X

theorem trim_integer (z) :
    trim p s Hvy z ∈ (MvPolynomial.map (Int.castRingHom ℂ)).range := by
  refine ⟨trimAt p s Hvy X z, ?_⟩
  rw [map_trimAt]
  simp [Function.comp_def, trim]

theorem eval_trim (x : Vars L → ℂ) (z) :
    eval x (trim p s Hvy z) = trimAt p s Hvy x z := by
  rw [trim, map_trimAt]
  simp [Function.comp_def]

/-! ## The expansion factors by light-lane charge -/

def wt (v : Vars L) : ℝ := if v.1 ∈ Hvyᶜ then p.w v.2 else 0

def lightMass (d : Vars L →₀ ℕ) : ℝ :=
  ∑ l ∈ Hvyᶜ, ∑ i, (p.w i : ℝ) * d (l, i)

private theorem wt_mass (d : Vars L →₀ ℕ) :
    Finsupp.weight (wt p Hvy) d = lightMass p Hvy d := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Fintype.sum_prod_type]
  simp only [wt, nsmul_eq_mul, mul_ite, mul_zero, mul_comm _ ((p.w _ : ℝ)),
    ← Finset.ite_sum_zero, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)

private theorem slicing_homog (S : Finset (Lane L)) (off : Offset L s) (i) (r : ℝ)
    (hw : ∀ l ∈ S, wt p Hvy (l, i) = r) :
    IsWeightedHomogeneous (R := ℂ) (wt p Hvy) (slicing S X off i) r := by
  apply IsWeightedHomogeneous.sum
  intro l hl
  rw [← hw l hl, ← map_intCast (MvPolynomial.C (R := ℂ))]
  exact (isWeightedHomogeneous_X ..).C_mul _

private theorem light_homog (co : CellOps p s) (i t) :
    IsWeightedHomogeneous (R := ℂ) (wt p Hvy) (lightFactor p s Hvy X co i t)
      ((p.w i : ℝ)*t) := by
  rw [lightFactor, pascal, Nat.add_sub_cancel_left,
    ← map_natCast (MvPolynomial.C (R := ℂ)),
    mul_comm (p.w i : ℝ), ← nsmul_eq_mul]
  apply IsWeightedHomogeneous.C_mul
  refine (slicing_homog p s Hvy Hvyᶜ _ i (p.w i) ?_).pow _
  exact fun _ h => ite_eq_left h

private theorem heavy_homog (off : Offset L s) (i a b k j) :
    IsWeightedHomogeneous (R := ℂ) (wt p Hvy) (op (slicing Hvy X off i) a b k j) 0 := by
  have h := slicing_homog p s Hvy Hvy off i 0
    (fun _ h => ite_eq_right (fun hn => Finset.mem_compl.mp hn h))
  rw [op]; split
  · rw [← map_natCast (MvPolynomial.C (R := ℂ))]
    apply IsWeightedHomogeneous.C_mul
    rw [pascal, ← map_natCast (MvPolynomial.C (R := ℂ))]
    apply IsWeightedHomogeneous.C_mul
    simpa only [smul_zero] using h.pow (j - (k-b+a))
  · exact isWeightedHomogeneous_zero ..

private theorem term_homog (e z) :
    IsWeightedHomogeneous (R := ℂ) (wt p Hvy) (termAt p s Hvy X e z) (charge p e) := by
  refine IsWeightedHomogeneous.prod _ _ _ (fun c _ =>
    IsWeightedHomogeneous.prod _ _ _ (fun i _ => ?_))
  rw [← add_zero ((p.w i : ℝ) * _)]
  exact (light_homog ..).mul (heavy_homog ..)

theorem mass_eq (e z d)
    (hd : coeff d (termAt (T := MvPolynomial _ ℂ) p s Hvy X e z) ≠ 0) :
    lightMass p Hvy d = charge p e :=
  (wt_mass ..).symm.trans (term_homog _ _ _ _ _ hd)

theorem coeff_trim (d z) :
    coeff d (trim p s Hvy z) = if lightMass p Hvy d < lam L * p.N
      then coeff d (scalar p s z) else 0 := by
  classical
  rw [trim, trimAt, coeff_sum_apply]
  split
  next h =>
    rw [scalar, scalar_expand p s Hvy, coeff_sum_apply,
      ← Fintype.sum_subtype_add_sum_subtype (Low p)]
    refine (add_eq_left.mpr (Finset.sum_eq_zero ?_)).symm
    intro e _
    by_contra hn
    rw [mass_eq _ _ _ _ _ _ hn] at h
    exact e.property h
  next h =>
    refine Finset.sum_eq_zero fun e _ => ?_
    by_contra hn
    rw [mass_eq _ _ _ _ _ _ hn] at h
    exact h e.property

theorem trim_difference (z d)
    (hd : d ∈ (scalar p s z - trim p s Hvy z).support) :
    lam L * p.N ≤ ∑ l ∈ Hvyᶜ, ∑ i, (p.w i : ℝ) * d (l, i) := by
  rw [mem_support_iff] at hd
  change coeff d (scalar p s z - trim p s Hvy z) ≠ 0 at hd
  rw [coeff_sub_apply, coeff_trim] at hd
  exact le_of_not_gt fun h => hd (by rw [lightMass, ite_eq_left h, sub_self])

theorem mass_scalar (z d) (hd : d ∈ (scalar p s z).support) :
    ∑ l, ∑ i, (p.w i : ℝ) * d (l, i) ≤ (m L : ℝ)^2 * p.N := by
  rw [scalar, scalar_expand p s ∅, mem_support_iff, coeff_sum] at hd
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  simpa [lightMass] using (mass_eq _ _ _ _ _ _ he).le.trans (charge_le p e)

theorem trim_controlled (h : Controlled p (scalar p s)) :
    Controlled p (trim p s Hvy) where
  norm z := by
    refine le_trans (norm_le_of_coeff_le ?_) (h.norm z)
    intro d
    rw [coeff_trim]; split
    · exact le_rfl
    · simp
  integer := trim_integer p s Hvy
  mass z d hd := by
    apply h.mass
    rw [mem_support_iff] at hd ⊢
    change coeff d (trim p s Hvy z) ≠ 0 at hd
    change coeff d (scalar p s z) ≠ 0
    rw [coeff_trim] at hd
    split at hd
    · exact hd
    · contradiction

theorem scalar_integer (z) :
    scalar p s z ∈ (MvPolynomial.map (Int.castRingHom ℂ)).range := by
  exact ⟨scalarAt p s X z, by simp [map_scalarAt, Function.comp_def, scalar]⟩

theorem eventually_scalar (L : ℕ) :
    ∀ᶠ p in fast L, ∀ s ≤ depth L,
      (Fintype.card (scalarShape p s).Idx : ℝ) ≤ Real.exp p.light ∧
      Controlled p (scalar p s) := by
  change ∀ᶠ p in fast L, ∀ s ∈ Set.Iic (depth L), _
  rw [eventually_all_finite (Set.finite_Iic _)]
  intro s _
  filter_upwards [(scalar_sublight L s).bound_one,
    (scalarHeight_sublight L s 1).bound_one] with p hc hh
  exact ⟨hc, {
    norm z := le_trans (norm_scalarAt p (by simp [norm_X]) s z) hh
    integer := scalar_integer p s
    mass := mass_scalar p s
  }⟩

/-! ## Reduction to a cell -/

abbrev HeavyOps :=
  Offset L s × (∀ i, Orders (3 * extra p i) (extra p i))

abbrev cell : Shape where
  W := Unit
  A := Monos p.D
  B := HeavyOps p s
  C := Monos (Dplus p)

def cellTensor (x : Vars L → ℂ) (z : (cell p s).Idx) : ℂ :=
  let b := z.2.2.1
  ∏ i, op (slicing Hvy x b.1 i) (b.2 i).deriv (b.2 i).mul
    (z.2.2.2 i).val (z.2.1 i).val

def cells (x : Vars L → ℂ) :=
  tpi (fun _ : Cells L => cellTensor p s Hvy x)

theorem res_trim (x : Vars L → ℂ)
    (hr : Rounded p) (hg : ∀ i, growth p s i ≤ 2 * extra p i) :
    Res (cells p s Hvy x) (eval x ∘ trim p s Hvy) := by
  classical
  let b (co : (scalarShape p s).B) (e : lowSet p) (c : Cells L) : HeavyOps p s :=
    ((co c).1, fun i =>
      ⟨((co c).2 i).deriv + (e.val c i).val, ((co c).2 i).mul,
        (Nat.add_le_add (((co c).2 i).deriv_le.trans (hg i))
          (e.property.le_extra hr c i)).trans (by omega),
        ((co c).2 i).mul_le.trans (by omega)⟩)
  let w (co : (scalarShape p s).B) (e : lowSet p) :=
    ∏ c, ∏ i, lightFactor p s Hvy x (co c) i (e.val c i).val
  choose v hv using fun co => push_weights (b co) (w co)
  refine res_combine_B (fun _ _ => ()) id v id fun z => ?_
  rw [Function.comp_apply, eval_trim, trimAt, hv]
  simp only [termAt, Finset.prod_mul_distrib]
  rfl

theorem price_trim_of_cell (x : Vars L → ℂ)
    (hr : Rounded p) (hg : ∀ i, growth p s i ≤ 2 * extra p i)
    {cost : ℝ} (h : Price L (cellTensor p s Hvy x) cost) :
    Price L (eval x ∘ trim p s Hvy) (m L * cost) := by
  apply Price.res _ (res_trim p s Hvy x hr hg)
  have h' := Price.pi (fun _ : Cells L => h)
  simp only [Finset.sum_const, Finset.card_univ, Cells, Fintype.card_fin, nsmul_eq_mul] at h'
  exact h'

/-! ## Packet bypass -/

/-- If short packets give the right jets for decoding, we can
compose the decoding with jet-reading on short packets to get
a decoder expecting just the short packets. -/
theorem packet_decoder {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    {D J : I → ℕ} {ctr : S → I → ℂ} (h : Reads D J ctr) (U : I → ℕ) :
    ∃ dec : Monos D → S → Monos U → ℂ,
      ∀ (f : Monos D → ℂ) (pkt : S → Monos U → ℂ),
        (∀ s (j : Monos J), boxJet (ctr s) (inds j) f = boxJet (ctr s) (inds j) (pkt s)) →
        ∀ z, f z = ∑ s, ∑ u, dec z s u * pkt s u := by
  obtain ⟨dec,hd⟩ := h.decoder
  refine ⟨fun z s u => ∑ j, dec z (s,j) * jetRow (ctr s) (inds j) u, fun f pkt hp z => ?_⟩
  calc
    f z = ∑ w, dec z w * boxJet (ctr w.1) (inds w.2) f := by
      simp only [boxJet, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, hd]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [hp]
      simp only [boxJet, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

variable (J : Samples L → ℕ)

def shortA (i : Samples L) := J i + 3 * extra p i
def shortC (i : Samples L) := shortA p J i + extra p i

def short_enc (a : Monos p.D) (w : Samples L → ℂ)
    (u : Monos (shortA p J)) : ℂ :=
  ∏ i, packetCode (shortA p J i) (w i) (a i).val (u i).val

def short_mid (x : Vars L → ℂ) (b : HeavyOps p s)
    (k : Monos (shortC p J)) (u : Monos (shortA p J)) : ℂ :=
  ∏ i, op (slicing Hvy x b.1 i) (b.2 i).deriv (b.2 i).mul (k i).val (u i).val

theorem short_packet (x : Vars L → ℂ) (a : Monos p.D) (b : HeavyOps p s)
    (v : Samples L → ℂ) (j : Monos J) :
    boxJet v (inds j) (fun c => cellTensor p s Hvy x ((), a, b, c)) =
    boxJet v (inds j) (fun k =>
      ∑ u, short_mid p s Hvy J x b k u * short_enc p J a (v + slicing Hvy x b.1) u) := by
  have bound (i) : inds j i + (b.2 i).deriv < shortA p J i :=
    Nat.add_lt_add_of_lt_of_le (j i).isLt (b.2 i).deriv_le
  have pkt := Finset.prod_congr (rfl : Finset.univ = _) fun i _ =>
    packet (v i) (slicing Hvy x b.1 i) (b.2 i).mul_le (bound i) (a i)
  simp only [Fintype.prod_sum, Finset.prod_mul_distrib] at pkt
  exact pkt

def cellCost (Pass From To : Type) : ℝ :=
  bits (From × Monos (shortA p J)) + 20 * bits (To × Monos (shortC p J)) +
    (21 - angleBudget L) * bits Pass

/-- Packet bypass for one cell. -/
theorem cell_price {Pass From To : Type} [Fintype Pass] [Fintype From] [Fintype To]
    (x : Vars L → ℂ)
    (fromCtr : Pass × From → Samples L → ℂ)
    (toCtr : Pass × To → Samples L → ℂ)
    (get : Offset L s → To → From)
    (h : Reads (Dplus p) J toCtr)
    (hg : ∀ z i t, fromCtr (i, get z t) = toCtr (i,t) + slicing Hvy x z) :
    Price L (cellTensor p s Hvy x) (cellCost p J Pass From To) := by
  classical
  obtain ⟨dec,hd⟩ := packet_decoder h (shortC p J)
  unfold cellCost
  refine price_bypass L (fun c i y => dec c (i,y.1) y.2)
    (fun b y u => if get b.1 y.1 = u.1 then short_mid p s Hvy J x b y.2 u.2 else 0)
    (fun a i u => short_enc p J a (fromCtr (i,u.1)) u.2) ?_
  rintro ⟨⟨⟩,a,b,c⟩
  have key := hd _ _ (fun r j => short_packet p s Hvy J x a b (toCtr r) j) c
  rw [key]
  simp [Fintype.sum_prod_type, ite_mul, hg]

theorem price_of_nhds {σ : Type} {A : Shape} {t : A.Idx → MvPolynomial σ ℂ}
    {x : σ → ℂ} {cost : ℝ} (h : ∀ᶠ y in 𝓝 x, Price L (eval y ∘ t) cost)
    (y : σ → ℂ) : Price L (eval y ∘ t) cost := by
  rw [nhds_pi] at h
  obtain ⟨_,s,hs,hp⟩ := Filter.mem_pi'.mp h
  exact Tensor.TP.of_mem_zcl (A := {u | Price L u cost}) (fun _ h => h)
    (mem_zcl_of_grid t s (fun i => infinite_of_mem_nhds _ (hs i))
      (fun _ h => hp (fun i _ => h i)) y)

/-! ## Addresses

We make finite active ranges of size B, one per heavy lane.
The input active address uses signed digits on an enlarged
interval of size B+2K, to allow displacement by the offsets.
We also have a passive digit of range P.

For interpolation it helps to work first on a particular
configuration where the address grids hit many diagonal points.
The digits of each address, including the passive digit as
the leading digit, simply give an integer in radix B. Importantly,
the addresses can then move continuously with x, and interpolation
is an open condition.
-/

variable (P B : ℕ)

abbrev Destination := ↥Hvy → Fin B
abbrev Source := ↥Hvy → Fin (B + 2 * K L s)

def toCtr (x : Vars L → ℂ) (r : Fin P × Destination Hvy B) (i : Samples L) : ℂ :=
  r.1.val * (B : ℂ) ^ Hvy.card + ∑ l : ↥Hvy, (r.2 l).val * x (l.val, i)

def fromCtr (x : Vars L → ℂ) (r : Fin P × Source s Hvy B) (i : Samples L) : ℂ :=
  r.1.val * (B : ℂ) ^ Hvy.card + ∑ l : ↥Hvy, ((r.2 l).val - (K L s : ℂ)) * x (l.val, i)

theorem ctr_shift :
    ∃ get : Offset L s → Destination Hvy B → Source s Hvy B,
      ∀ x z a d,
        fromCtr s Hvy P B x (a, get z d) = toCtr Hvy P B x (a, d) + slicing Hvy x z := by
  let get : Offset L s → Destination Hvy B → Source s Hvy B :=
    fun z d l => ⟨(d l).val + (K L s + (z l).val : ℤ).toNat, by
      have hb := (z l).property.2; omega⟩
  refine ⟨get, fun x z a d => funext fun i => ?_⟩
  have eq (l : ↥Hvy) : (get z d l).val - (K L s : ℂ) = (d l).val + ((z l).val : ℂ) := by
    have h : ((get z d l).val : ℤ) - K L s = (d l).val + (z l).val := by
      have hb := (z l).property.1
      dsimp [get]
      omega
    exact_mod_cast h
  simp only [fromCtr, Pi.add_apply, toCtr, eq, add_mul, Finset.sum_add_distrib, add_assoc]
  rw [slicing, ← Finset.sum_attach Hvy]
  rfl

theorem ctr_rich (hB : 0 < B) :
    ∃ x, ∀ t : ℕ, t < P * B^Hvy.card →
      ∃ r, toCtr Hvy P B x r = fun _ => (t : ℂ) := by
  let e : ↥Hvy ≃ Fin Hvy.card := Fintype.equivOfCardEq (by simp)
  let x (v : Vars L) : ℂ := if h : v.1 ∈ Hvy then (B : ℂ)^(e ⟨v.1,h⟩).val else 0
  refine ⟨x, fun t ht => ?_⟩
  obtain ⟨z,hz⟩ := radix (Nat.mod_lt t (pow_pos hB Hvy.card))
  refine ⟨(⟨_, (Nat.div_lt_iff_lt_mul (pow_pos hB Hvy.card)).mpr ht⟩, z ∘ e), funext fun i => ?_⟩
  rw [← e.sum_comp] at hz
  simp only [toCtr, Function.comp_apply, x, dite_eq_left (Subtype.property _), Subtype.coe_eta]
  rw [← hz]
  exact_mod_cast Nat.div_add_mod' t (B^Hvy.card)

def cost : ℝ :=
  m L * cellCost p J (Fin P) (Source s Hvy B) (Destination Hvy B)

/-- Bypass price bound, for any addresses satisfying radix room
and an interpolation condition at the first q^m diagonal points. -/
theorem price_trim
    (hr : Rounded p) (hg : ∀ i, growth p s i ≤ 2 * extra p i)
    (hB : 0 < B) {q : ℕ} (hq : q.Prime)
    (hj : Diagonal.Room q (Dplus p) J)
    (hPB : q ^ m L ≤ P * B ^ Hvy.card) (x : Vars L → ℂ) :
    Price L (eval x ∘ trim p s Hvy) (cost p s Hvy J P B) := by
  obtain ⟨get,hget⟩ := ctr_shift s Hvy P B
  obtain ⟨y,hy⟩ := ctr_rich Hvy P B hB
  have h := Diagonal.interpolate hq hj (toCtr Hvy P B y)
    (fun t ht => hy t (ht.trans_le hPB))
  have hc : Continuous (toCtr Hvy P B) := by unfold toCtr; fun_prop
  refine price_of_nhds (x := y) ?_ x
  filter_upwards [hc.continuousAt.preimage_mem_nhds ((isOpen_reads _ _).mem_nhds h)] with z hz
  exact price_trim_of_cell p s Hvy z hr hg
    (cell_price p s Hvy J z _ _ get hz (hget z))

end Trimming

/-! ## Parameters and paying

We take:

* a prime q costing almost L² bits but with still qλ ≤ 1/m²;
* h chosen so that h powers of q amply pays for a lane displacement,
  but short enough that we can allocate h powers per heavy lane and
  still leave almost m powers for the passive digit.

Thus bits passing between A and C are about H. It remains important
not to lose even a constant per cell, either on widening active-address
ranges or on packet lengths. Our tail margin and jet overhead are of
order λ as a fraction of the original length, so affordable even at
packet lengths which are of order 1/q on the same scale.
-/

namespace Finish

open Trimming

structure Plan (p : Pace L) (q h : ℕ) : Prop where
  qp : q.Prime
  high : 0.95 * (L : ℝ)^2 ≤ bits (Fin q)
  low : q * lam L ≤ 1 / (m L : ℝ)^2
  steps : ∀ s ≤ depth L, K L s * (m L)^2 ≤ q^h
  reserve : 20 * (h * L^3) ≤ m L
  cubic : L^3 ≤ m L
  rounded : Rounded p
  hg : ∀ s ≤ depth L, ∀ i, growth p s i ≤ 2 * extra p i
  tail : ∀ i, 4 * (∑ j, if i < j then p.D j else 0) ≤ extra p i
  half : lam L ≤ 1/2
  dvd : ∀ i, q ∣ p.D i
  angle : bend L ≤ 1
  room : 10000 ≤ R L

theorem choose_q (hL : 100 ≤ L) :
    ∃ q : ℕ, q.Prime ∧ m L ≤ q ∧ 0.95 * (L : ℝ)^2 ≤ bits (Fin q) ∧
      q * lam L ≤ 1 / (m L : ℝ)^2 := by
  let E := L^2 - (1 + L*2)
  obtain ⟨q,hq,qlo,qhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2^E) (by positivity)
  have hE : E + (1 + L*2) = L^2 := Nat.sub_add_cancel (by nlinarith)
  refine ⟨q,hq,(Nat.pow_le_pow_right (by decide) (show L ≤ E by nlinarith)).trans qlo.le, ?_, ?_⟩
  · apply le_trans _ (bits_compare_nat (X := Fin (2^E)) (by simpa using qlo.le))
    rw [bits_pow2]
    have hE' : (E : ℝ) + (1+L*2) = (L : ℝ)^2 := by exact_mod_cast hE
    nlinarith [show (100:ℝ) ≤ L by exact_mod_cast hL]
  · rw [lam, m, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← hE, ← add_assoc,
      pow_add, pow_succ']
    gcongr
    exact_mod_cast qhi

theorem choose_h :
    ∀ᶠ L in atTop, ∃ h : ℕ,
      20 * (h * L^3) ≤ m L ∧ ∀ s ≤ depth L, K L s * (m L)^2 ≤ (m L)^h := by
  filter_upwards [Kbits_upper, pow_le_m_nat 4 3, eventually_ge_atTop 100] with L hk hm hL
  let b := Kbits L (depth L)
  have hb : b * L^3 ≤ 4 * m L := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < L) 2)
    rw [mul_assoc b, ← pow_add]
    exact hk _ le_rfl
  refine ⟨b/L+3, ?_, fun s hs => ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < L)
    linarith only [hb, hm, Nat.mul_le_mul_right (L^3) (Nat.div_mul_le_self b L),
      Nat.mul_le_mul_left (m L) hL]
  · refine le_trans (Nat.mul_le_mul_right _ (K_mono L hs)) ?_
    rw [K_eq, m, ← pow_mul, ← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (show b + L*2 ≤ _ by
      linarith only [Nat.lt_div_mul_add (a := b) (by omega : 0 < L)])

theorem eventually_plan :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∃ q h, Plan p q h := by
  filter_upwards [eventually_ge_atTop 100, choose_h, pow_le_m_nat 3 1,
    eventually_growth, tendsto_lam.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    tendsto_bend.eventually (ge_mem_nhds zero_lt_one), tendsto_R.eventually_ge_atTop 10000]
    with L hL hopt cubic growth half angle room
  obtain ⟨q,hq,mq,high,low⟩ := choose_q hL
  obtain ⟨h,reserve,steps⟩ := hopt
  filter_upwards [growth, rounded L, eventually_tail L, eventually_dvd L hq.pos]
    with p hg hr ht hd
  exact ⟨q,h,hq,high,low,fun s hs => (steps s hs).trans (Nat.pow_le_pow_left mq _),
    reserve, by simpa using cubic, hr,hg,ht,half,hd,angle,room⟩

def jet (p : Pace L) (q : ℕ) (i : Samples L) :=
  p.D i / q + 2 * extra p i

def slots (h : ℕ) (V : Finset (Lane L)) :=
  m L - h * V.card

namespace Plan

variable {p : Pace L} {q h : ℕ} (pl : Plan p q h)
include pl

theorem jetRoom : Diagonal.Room q (Dplus p) (jet p q) := by
  intro i
  refine ⟨p.D i / q + extra p i, ?_, ?_⟩
  · rw [mul_add, Nat.mul_div_cancel' (pl.dvd i)]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ pl.qp.pos) _
  have ht : 2 * (∑ j, if i < j then Dplus p j else 0) ≤ extra p i := by
    refine le_trans ?_ (pl.tail i)
    rw [show 4 = 2 * 2 by rfl, mul_assoc, Finset.mul_sum (a := 2) (f := fun j => if i < j then p.D j else 0)]
    gcongr with j
    split
    · exact Dplus_le ..
    · simp
  apply le_trans (Nat.add_le_add_left ht _)
  rw [jet, two_mul, add_assoc]
  refine le_min le_rfl ?_
  have hd := (Nat.mul_le_mul_right _ pl.qp.two_le).trans (Nat.mul_div_cancel' (pl.dvd i)).le
  have he : 2 * extra p i ≤ p.D i := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_ofNat, pl.rounded.extra_eq]
    linarith only [mul_le_mul_of_nonneg_right pl.half (Nat.cast_nonneg (α := ℝ) (p.D i))]
  rw [Dplus]
  omega

theorem short_ne (i) :
    Nonempty (Fin (shortA p (jet p q) i)) ∧ Nonempty (Fin (shortC p (jet p q) i)) := by
  have h : 0 < p.D i / q := Nat.pos_of_ne_zero fun he =>
    (p.D_pos i).ne' (by rw [← Nat.mul_div_cancel' (pl.dvd i), he, mul_zero])
  rw [← Fin.pos_iff_nonempty, ← Fin.pos_iff_nonempty, shortC, shortA, jet]
  omega

theorem packet_bit (i) :
    bits (Fin q) + bits (Fin (shortC p (jet p q) i)) ≤
      bits (Fin (p.D i)) + 2 * (6 / (m L : ℝ)^2) := by
  have := Fin.pos_iff_nonempty.mp pl.qp.pos
  have := (pl.short_ne i).2
  rw [← Tensor.bits_prod]
  apply bits_compare (by positivity)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  have he : q * shortC p (jet p q) i = p.D i + 6 * q * extra p i := by
    rw [shortC, shortA, jet]
    linear_combination Nat.mul_div_cancel' (pl.dvd i)
  rw [he]
  push_cast
  rw [pl.rounded.extra_eq]
  linear_combination 6 * mul_le_mul_of_nonneg_right pl.low (Nat.cast_nonneg (α := ℝ) (p.D i))

theorem packet_bits :
    m L * bits (Fin q) + bits (Monos (shortC p (jet p q))) ≤
      bits (Monos p.D) + 12 / m L := by
  have := fun i => (pl.short_ne i).2
  have := fun i => Fin.pos_iff_nonempty.mp (p.D_pos i)
  have hm := m_pos L
  have he : 12 / (m L : ℝ) = m L * (2 * (6 / (m L : ℝ)^2)) := by field_simp; ring
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => pl.packet_bit i)
  rw [Tensor.bits_pi, Tensor.bits_pi, he]
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Samples, Fintype.card_fin, nsmul_eq_mul] using h

omit pl in
theorem bits_monos {n n' : Samples L → ℕ} (hn : ∀ i, n i ≤ n' i) :
    bits (Monos n) ≤ bits (Monos n') := by
  apply bits_compare_nat
  simp only [Monos, Fintype.card_pi, Fintype.card_fin]
  gcongr
  exact hn _

variable {V : Finset (Lane L)} (hv : V.card ≤ L^3)
include hv

theorem spare : 20 * (h * V.card) ≤ m L := le_trans (by gcongr) pl.reserve

theorem count : q ^ slots h V * (q^h)^V.card = q ^ m L := by
  rw [← pow_mul, ← pow_add, slots, Nat.sub_add_cancel (by have := pl.spare hv; omega)]

theorem pass_plus_dest :
    bits (Fin (q ^ slots h V)) + bits (Destination V (q^h)) = m L * bits (Fin q) := by
  have hp := pl.qp.pos
  have := Fin.pos_iff_nonempty.mp (pow_pos hp h)
  have := Fin.pos_iff_nonempty.mp (pow_pos hp (slots h V))
  rw [← Tensor.bits_prod, Tensor.bits_eq, Tensor.bits_eq]
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_coe, pl.count hv, Nat.cast_pow, Real.logb_pow, Fintype.card_fin]

theorem saved :
    0.90 * R L ≤ (m L : ℝ) * angleBudget L * bits (Fin (q ^ slots h V)) := by
  have hs : 0.95 * m L ≤ (slots h V : ℝ) := by
    have h' : 19 * (m L : ℝ) ≤ 20 * slots h V := by
      exact_mod_cast (show 19 * m L ≤ 20 * slots h V by
        unfold slots; have := pl.spare hv; omega)
    linarith
  have he : bits (Fin (q ^ slots h V)) = slots h V * bits (Fin q) := by
    simp [Tensor.bits_eq, Real.logb_pow]
  rw [he, angleBudget, min_eq_left pl.angle]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul hs pl.high (by positivity)
    (by positivity)) (mul_nonneg (by positivity) (bend_nonneg L)))
  have br := bend_mul_H L
  simp only [H, Nat.cast_mul, Nat.cast_pow] at br
  linarith only [br, Nat.cast_nonneg (α := ℝ) (R L)]

theorem source_bits {s} (hs : s ≤ depth L) :
    bits (Source s V (q^h)) ≤ bits (Destination V (q^h)) + 4 / m L := by
  have hm := m_pos L
  rw [Source, Destination, bits_on_fun, bits_on_fun, Fintype.card_coe]
  have cmp : bits (Fin (q^h + 2 * K L s)) ≤ bits (Fin (q^h)) + 2 * (2 / (m L : ℝ)^2) := by
    refine bits_compare_fin (by positivity) ?_
    rw [Nat.cast_add, mul_add, mul_one, add_le_add_iff_left, ← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    exact_mod_cast (show 2 * K L s * m L ^ 2 ≤ q ^ h * 2 by
      rw [mul_assoc, mul_comm (q^h)]
      exact Nat.mul_le_mul_left _ (pl.steps s hs))
  apply le_trans (mul_le_mul_of_nonneg_left cmp (by positivity))
  rw [mul_add]
  apply add_le_add le_rfl
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hv.trans pl.cubic))
    (by positivity)) ?_
  apply le_of_eq
  field_simp
  norm_num

omit pl hv in
theorem scalar_gather (p : Pace L) (s : ℕ) :
    (scalarShape p s).gather =
      m L * (bits (Monos p.D) + 20 * bits (Monos (Dplus p))) := by
  rw [gather, scalarShape]
  dsimp only
  rw [Tensor.bits_subsingleton, bits_on_fun, bits_on_fun]
  simp only [Cells, Fintype.card_fin, Monos]
  ring

theorem cost_paid {s} (hs : s ≤ depth L) :
    cost p s V (jet p q) (q ^ slots h V) (q^h) ≤ (scalarShape p s).gather - 0.85 * R L := by
  have hp := pl.qp.pos
  have := Fin.pos_iff_nonempty.mp (pow_pos hp h)
  have := Fin.pos_iff_nonempty.mp (show 0 < q^h + 2 * K L s by positivity)
  have := fun i => (pl.short_ne i).1
  have := fun i => (pl.short_ne i).2
  have bound :
      cellCost p (jet p q) (Fin (q ^ slots h V)) (Source s V (q^h)) (Destination V (q^h)) ≤
        bits (Monos p.D) + 20 * bits (Monos (Dplus p)) +
        (4 / m L + 21 * (12 / m L)) - angleBudget L * bits (Fin (q ^ slots h V)) := by
    have sh : bits (Monos (shortA p (jet p q))) ≤ bits (Monos (shortC p (jet p q))) :=
      bits_monos (fun _ => Nat.le_add_right ..)
    rw [cellCost, Tensor.bits_prod, Tensor.bits_prod]
    linarith only [sh, bits_monos (D_le_Dplus p), pl.packet_bits, pl.pass_plus_dest hv,
      pl.source_bits hv hs]
  rw [cost, scalar_gather]
  apply le_trans (mul_le_mul_of_nonneg_left bound (by positivity))
  have hm := m_pos L
  have mul : (m L : ℝ) * (4 / m L + 21 * (12 / m L)) = 256 := by
    field_simp
    ring
  have hr : (10000:ℝ) ≤ R L := by exact_mod_cast pl.room
  linarith only [pl.saved hv, mul, hr]

theorem finish {s} (hs : s ≤ depth L) (x) :
    Price L (eval x ∘ trim p s V) ((scalarShape p s).gather - 0.85 * R L) :=
  (price_trim p s V (jet p q) _ (q^h)
    pl.rounded (pl.hg s hs) (pow_pos pl.qp.pos _) pl.qp pl.jetRoom
    (pl.count hv).ge x).mono (pl.cost_paid hv hs)

end Plan
end Finish

/-! ## Seed obligations -/

open Trimming in
theorem Results.assemblyStep : Results where
  works d _ := by
    filter_upwards [bundle_starts d, scalar_starts, Finish.eventually_plan] with L hb hs hp
    filter_upwards [bundle_passive d L, hb, eventually_scalar L, hs, hp] with p b bstart c st plan
    obtain ⟨q,h,pl⟩ := plan
    obtain ⟨x,hx⟩ := st
    exact {
      bundle := b
      bundleStart := bstart
      card s hs := (c s hs).1
      controlled s hs := (c s hs).2
      scalarStart := ⟨x, by simpa only [Function.comp_def, eval_scalar]⟩
      finish s hs v hv :=
        ⟨_, trim_controlled p s v (c s hs).2, trim_difference p s v, pl.finish hv hs⟩
    }

end OAI.NumberTheory.Transcendence.CurvePeriods.Seed
