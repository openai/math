module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.QuantitativeShift
public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TaylorBound
public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.JetPullback
import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.GrowthBounds
import OAI.NumberTheory.ABC.Witt.Eval

/-!
# The growth ring for translations

We work with truncated Witt vectors, disk variable Z truncated to
order P = p^m (so we can read Taylor coefficients below P).
Here we set up, inside the ultraproduct of the Witt rings, the
subring of Witt elements with coefficient growth O(p^j + n)
at slot j, degree n in Z. This is with respect to a chart ring R
in the source field. We refer to membership as integrality.
We prove a Henselian property at [Z] for both rings.

We also set up how the lift from Jets fits with this ring,
including log integrality.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Translation

open OAI.NumberTheory.ABC.Witt Filter MvPolynomial Jets
open scoped Disk

variable {k G : Type} [Field k] [Field G] [Algebra k G] {U : UltraDatum k}

@[expose] public section

variable (E : ExtensionDatum U G) (J : Type) (m : ℕ)

/-- Component rings and the ambient Witt ultraproduct. -/
abbrev D (i : U.I) := Disk (Vel E J (m+1) i) (U.p i ^ m)
abbrev WittDisk (i : U.I) := W (U.p i) (m+1) (D E J m i)
abbrev Ambient := Ultrafield U.u (WittDisk E J m)

/-- Budget parameters for growth over R:
a finite set in R and a natural number. -/
abbrev Budget (R : Subalgebra k G) := Finset R × ℕ

variable {R : Subalgebra k G}

def Budget.boxSet (b : Budget R) : Finset G := b.1.map ⟨_, Subtype.val_injective⟩

lemma Budget.subset (b : Budget R) : (b.boxSet : Set G) ⊆ R := by
  intro x hx
  obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx
  exact y.property

/-- Velocity polynomial charge induced by the box filtration. -/
def vcharge (b : Budget R) (i : U.I) : Charge (Vel E J (m+1) i) :=
  (Charge.powers (E.box b.boxSet i)
    (by exact Submodule.subset_span (Set.mem_insert _ _))).mv _

lemma scalar_vcharge (b : Budget R) (i : U.I) (x : U.k' i) :
    (vcharge E J m b i).ok 0 (algebraMap (U.k' i) _ x) := by
  rw [IsScalarTower.algebraMap_apply (U.k' i) (E.G' i)]
  apply Charge.ok.mv_C
  change _ ∈ E.box b.boxSet i ^ 0
  rw [pow_zero]
  exact ⟨x, by simp [Algebra.smul_def]⟩

abbrev wtCharge (b : Budget R) (i : U.I) : Charge (WittDisk E J m i) :=
  (Disk.charge (vcharge E J m b i) b.2 _).w _ _

end

variable {J : Type} {E : ExtensionDatum U G} {m : ℕ} {R : Subalgebra k G}

private lemma mono_charge {b c : Budget R} (h : b ≤ c) (i : U.I)
    {x : WittDisk E J m i} {d : ℕ} (hx : (wtCharge E J m b i).ok d x) :
    (wtCharge E J m c i).ok d x := by
  intro j
  refine Disk.charge_mono (fun d y hy e => ?_) h.2 (hx j)
  exact E.box_pow_mono (Finset.map_subset_map.mpr h.1) i le_rfl (hy e)

-- First impose the growth condition before taking the ultraproduct.
private def HasBoundedGrowth (R : Subalgebra k G) (x : ∀ i, WittDisk E J m i) : Prop :=
  ∀ᶠ b : Budget R in atTop, ∀ᶠ i in U.u, (wtCharge E J m b i).ok b.2 (x i)

private lemma of_budget {x : ∀ i, WittDisk E J m i} (b : Budget R) {d : ℕ}
    (h : ∀ᶠ i in U.u, (wtCharge E J m b i).ok d (x i)) : HasBoundedGrowth R x := by
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop ((b.1, d) : Budget R)]
    with c hc hd
  exact h.mono fun i hi => (mono_charge hc i hi).mono hd.2

private def restricted (E : ExtensionDatum U G) (J : Type) (m : ℕ)
    (R : Subalgebra k G) : Subring (∀ i, WittDisk E J m i) where
  carrier := {x | HasBoundedGrowth R x}
  zero_mem' := .of_forall (fun _ => .of_forall (fun _ => Charge.zero _))
  one_mem' := .of_forall (fun _ => .of_forall (fun _ => (Charge.one _).mono (Nat.zero_le _)))
  neg_mem' hx := hx.mono fun _ h => h.mono fun _ => Charge.ok.neg
  add_mem' hx hy := (hx.and hy).mono fun _ h =>
    (h.1.and h.2).mono fun _ hh => hh.1.add hh.2
  mul_mem' hx hy := by
    classical
    obtain ⟨b, h, g⟩ := (hx.and hy).exists
    exact of_budget b ((h.and g).mono fun _ hh => hh.1.mul hh.2)

/-- Growth ring over R. -/
public def growth (R : Subalgebra k G) : Subring (Ambient E J m) :=
  (restricted E J m R).map Ultrafield.mk

public lemma growth_iff {x : ∀ i, WittDisk E J m i} :
    Ultrafield.mk x ∈ growth R ↔
    ∀ᶠ b : Budget R in atTop, ∀ᶠ i in U.u, (wtCharge E J m b i).ok b.2 (x i) := by
  constructor
  · rintro ⟨y, hy, h⟩
    change HasBoundedGrowth R y at hy
    exact hy.mono fun _ g => (g.and (Ultrafield.mk_eq_mk.mp h)).mono fun _ hh =>
      by rw [← hh.2]; exact hh.1
  · exact fun h => ⟨x, h, rfl⟩

private lemma growth_rep {x : Ambient E J m} (hx : x ∈ growth R) :
    HasBoundedGrowth R x.rep :=
  growth_iff.mp (by rwa [Ultrafield.mk_rep])

@[expose] public def τ : Ambient E J m :=
  Ultrafield.mk fun _ => W.teich Disk.Z

public lemma τ_mem : (τ : Ambient E J m) ∈ growth R :=
  growth_iff.mpr (.of_forall fun _ => .of_forall fun _ =>
    Disk.ok_Z.teich.mono (Nat.zero_le _))

public lemma scalar_mem (δ : ∀ i, W (U.p i) (m+1) (U.k' i)) :
    Ultrafield.mk (fun i => W.map (algebraMap (U.k' i) (D E J m i)) (δ i)) ∈ growth R := by
  refine growth_iff.mpr (.of_forall fun b => .of_forall fun i j => ?_)
  rw [W.slot_map, ← Disk.scalars (R := Vel E J (m+1) i) ((δ i).slot j)]
  exact (Disk.ok_embed (scalar_vcharge E J m b i _)).mono (Nat.zero_le _)

/-! ## Henselian property by internal iteration -/

/-- In one component, finite iteration solves the equation by
nilpotence and preserves any subring containing all the coefficients
τ times c. -/
private lemma iterate {R ι : Type} [CommRing R] [Fintype ι] (t : R)
    (d : ι → ℕ) (c : ι → R) (h : IsNilpotent t) :
    ∃ z, (∀ S : Subring R, (∀ j, t * c j ∈ S) → z ∈ S) ∧
      z = 1 + t * ∑ j, c j * z ^ d j := by
  let f (z : R) := 1 + t * ∑ j, c j * z ^ d j
  have ex (n : ℕ) : ∃ z : R,
      (∀ S : Subring R, (∀ j, t * c j ∈ S) → z ∈ S) ∧
      t^n ∣ z - f z := by
    induction n with
    | zero => exact ⟨0, fun _ _ => zero_mem _, by simp⟩
    | succ n ih =>
      obtain ⟨z, hz, dvd⟩ := ih
      refine ⟨f z, fun S h => add_mem (one_mem _) ?_, ?_⟩
      · rw [Finset.mul_sum]
        exact sum_mem (fun j _ => by rw [← mul_assoc]; exact mul_mem (h _) (pow_mem (hz S h) _))
      · unfold f
        rw [add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, pow_succ']
        refine mul_dvd_mul_left _ (Finset.dvd_sum fun j _ => ?_)
        rw [← mul_sub]
        exact dvd_mul_of_dvd_right (dvd.trans (sub_dvd_pow_sub_pow ..)) _
  obtain ⟨n, hn⟩ := h
  obtain ⟨z, hz, dvd⟩ := ex n
  rw [hn, zero_dvd_iff, sub_eq_zero] at dvd
  exact ⟨z, hz, dvd⟩

private lemma solve {ι : Type} [Fintype ι] (d : ι → ℕ) (c : ι → Ambient E J m) :
    ∃ z,
      (∀ R : Subalgebra k G, (∀ j, c j ∈ growth R) → z ∈ growth R) ∧
      z = 1 + τ * ∑ j, c j * z ^ d j := by
  choose w good eq using fun i =>
    iterate (W.teich Disk.Z) d (fun j => (c j).rep i) ⟨_, Disk.nil_teich⟩
  refine ⟨Ultrafield.mk w, fun R h => growth_iff.mpr ?_, ?_⟩
  · filter_upwards [eventually_all.mpr (fun j => growth_rep (h j))] with b hb
    filter_upwards [eventually_all.mpr hb] with i hi
    have : (wtCharge E J m b i).ok 0 (w i) :=
      good i (wtCharge E J m b i).free (fun j => Disk.pays (hi j))
    exact this.mono (Nat.zero_le _)
  · have he : w = 1 + (fun _ => W.teich Disk.Z) * ∑ j, (c j).rep * w ^ d j :=
      funext fun i => by
        simp only [Pi.add_apply, Pi.one_apply, Pi.mul_apply, Finset.sum_apply, Pi.pow_apply]
        exact eq i
    simpa only [map_add, map_one, map_mul, map_sum, Ultrafield.mk_rep, map_pow, τ] using
      congrArg (Ultrafield.mk (u := U.u)) he

public lemma solves_growth : QuantitativeShift.Solves (growth R) (τ : Ambient E J m) := by
  intro _ _ d c hc
  obtain ⟨z, hz, eq⟩ := solve d c
  exact ⟨z, hz R hc, eq⟩

public lemma solves_top : QuantitativeShift.Solves ⊤ (τ : Ambient E J m) := by
  intro _ _ d c _
  obtain ⟨z, -, eq⟩ := solve d c
  exact ⟨z, trivial, eq⟩

/-! ## Teichmüller of base -/

/-- The Teichmüller-of-base operation. -/
public def tb (x : Ambient E J m) : Ambient E J m :=
  Ultrafield.mk fun i => W.teich (W.base (x.rep i))

public lemma tb_mk (x : ∀ i, WittDisk E J m i) :
    tb (Ultrafield.mk x) = Ultrafield.mk (fun i => W.teich (W.base (x i))) :=
  Ultrafield.mk_eq_mk.mpr ((Ultrafield.eventually_rep_mk U.u x).mono fun i h =>
    by rw [h])

public lemma tb_mul (x y : Ambient E J m) : tb (x * y) = tb x * tb y := by
  obtain ⟨x, rfl⟩ := Ultrafield.mk_surjective x
  obtain ⟨y, rfl⟩ := Ultrafield.mk_surjective y
  rw [← map_mul, tb_mk, tb_mk, tb_mk, ← map_mul]
  exact congrArg Ultrafield.mk (funext fun i => by rw [Pi.mul_apply, map_mul, map_mul]; rfl)

public lemma tb_mem {x : Ambient E J m} (hx : x ∈ growth R) : tb x ∈ growth R :=
  growth_iff.mpr ((growth_rep hx).mono fun _ h => h.mono fun _ hi =>
    Charge.ok.teich (by simpa [W.base_apply] using hi 0))

private lemma tb_pow (x : Ambient E J m) : (tb x - x)^(m+1) = 0 := by
  obtain ⟨x, rfl⟩ := Ultrafield.mk_surjective x
  rw [tb_mk, ← map_sub, ← map_pow, Ultrafield.mk_eq_zero]
  refine .of_forall fun i => ?_
  rw [Pi.pow_apply, Pi.sub_apply]
  cases subsingleton_or_nontrivial (D E J m i) with
  | inl h =>
    exact W.ext (fun _ => Subsingleton.elim ..)
  | inr h =>
    have := charP_of_injective_ringHom (algebraMap (U.k' i) (D E J m i)).injective (U.p i)
    exact W.pow_s_eq_zero (by rw [map_sub, W.base_teich, sub_self])

/-- Inside growth, the Teichmüller of base to power 2(m+1) is divisible by
the square of the original vector. -/
public lemma tb_div {x : Ambient E J m} (hx : x ∈ growth R) :
    ∃ z ∈ growth R, tb x ^ ((m+1)*2) = x^2 * z := by
  let a : growth R := ⟨x, hx⟩
  let b : growth R := ⟨tb x, tb_mem hx⟩
  have nil : (b - a)^(m+1) = 0 := Subtype.ext (tb_pow x)
  have dvd := sub_dvd_pow_sub_pow b (b - a) (m+1)
  rw [sub_sub_cancel, nil, sub_zero] at dvd
  obtain ⟨z, hz⟩ := dvd
  refine ⟨z^2, pow_mem z.property _, ?_⟩
  rw [pow_mul, ← mul_pow]
  exact congrArg (fun t => (t.val)^2) hz

/-! ## Jets inclusion -/

private lemma of_good {x : ∀ i, W (U.p i) (m+1) (Vel E J (m+1) i)}
    (hx : Good R x) :
    Ultrafield.mk (fun i => W.map Disk.embed (x i) : ∀ i, WittDisk E J m i) ∈ growth R := by
  classical
  unfold Good at hx
  obtain ⟨s, hs, d, hd⟩ := ExtensionDatum.CostAll.uniform hx
  let b : Budget R := ⟨s.subtype (· ∈ R), d⟩
  have sub : s ⊆ b.boxSet := fun y hy => Finset.mem_map.mpr
    ⟨⟨y, hs hy⟩, Finset.mem_subtype.mpr hy, rfl⟩
  apply growth_iff.mpr
  refine of_budget b (d := d) (hd.mono fun i hi j => ?_)
  rw [W.slot_map]
  refine Disk.ok_embed (fun e => ?_)
  exact E.box_pow_mono sub i le_rfl (hi j _ ⟨e, rfl⟩)

variable {B : Type} [Fintype J] {chart : B → Chart k G J}
variable {κ : k →+* Ultrafield U.u (fun i => W (U.p i) (m+1) (U.k' i))}
variable (H : Lifts E chart κ) (b : B)

/-- The jet, embedded as constant functions on disks. -/
public def jet : G →+* Ambient E J m :=
  (Ultrafield.map fun _ => W.map Disk.embed).comp (H.lift b)

public lemma jet_eq (g : G) :
    jet H b g = Ultrafield.mk (fun i => W.map Disk.embed ((H.lift b g).rep i)) := by
  rw [jet, RingHom.comp_apply]
  conv_lhs => rw [← Ultrafield.mk_rep (H.lift b g)]
  rw [Ultrafield.map_mk]

public lemma jet_base {g : G} {x : ∀ i, WittDisk E J m i} (hx : Ultrafield.mk x = jet H b g) :
    ∀ᶠ i in U.u, W.base (x i) = Disk.embed (C (E.red i g)) := by
  rw [jet_eq] at hx
  filter_upwards [Ultrafield.mk_eq_mk.mp hx, H.base b g] with i e₁ e₂
  rw [e₁, W.base_map, e₂]

public lemma jet_mem {g : G} (hg : g ∈ (chart b).R) :
    jet H b g ∈ growth (chart b).R := by
  rw [jet_eq]
  exact of_good (H.good b g hg)

public lemma jet_scalars (a : k) :
    jet H b (algebraMap k G a) =
      Ultrafield.map (fun i => W.map (algebraMap (U.k' i) (D E J m i))) (κ a) := by
  rw [jet_eq, ← Ultrafield.mk_rep (κ a), Ultrafield.map_mk]
  apply Ultrafield.mk_eq_mk.mpr
  filter_upwards [H.comm b a] with i h
  apply W.ext
  intro j
  rw [h, W.slot_map, W.slot_map, W.slot_map, Disk.scalars]

/-- Log integrality, embedding the bound for jets of monomials. -/
public lemma jet_log {g g' : G} (h : g * g' = 1)
    (hg : ∃ u : G, u ≠ 0 ∧ u ∈ (chart b).R ∧ u⁻¹ ∈ (chart b).R ∧
      ∃ e : J → ℕ, g = u * ∏ j, (chart b).x j ^ e j) :
    tb (jet H b g') * jet H b g ∈ growth (chart b).R := by
  have red : ∀ᶠ i in U.u, (E.red i g)⁻¹ = E.red i g' := by
    rw [eq_inv_of_mul_eq_one_right h]
    refine (Ultrafield.mk_eq_mk (x := (fun i => E.red i g)⁻¹)).mp ?_
    rw [Ultrafield.mk_inv, E.mk_red, E.mk_red, map_inv₀]
  rw [jet_eq, jet_eq, tb_mk, ← map_mul]
  refine Set.mem_of_eq_of_mem ?_ (of_good (H.log b g hg))
  apply Ultrafield.mk_eq_mk.mpr
  filter_upwards [red, H.base b g'] with i hi hb
  rw [Pi.mul_apply, W.base_map, hb, map_mul, W.map_teich, hi]

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.Translation
