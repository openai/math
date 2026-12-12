module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.Boundary
public import OAI.NumberTheory.Transcendence.Shared.ModPower
public import OAI.NumberTheory.Transcendence.Arith.Local.Adic

/-!
# Slope criterion and evaluation

Characterizing integral Laurent series in the pole slope algebra by
a degree bound on their reduction modulo each pⁿ. In particular, it
suffices to construct functions on the punctured line at each such
precision satisfying pole budgets away from zero and expanding to
the target reduction at zero.

In the other direction there is a unique function reducing to a given
integral slope series modulo pⁿ. Evaluation at ordinary points can be
defined on integral slope series just by evaluating these functions,
then on arbitrary slope series by inverting p. Teichmüller detection.

Finally construct the slope kit for the log operations and prove `KitClaim`.
The key pole bound uses naturality along a small subring of Laurent series.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

open L Deep Arith.Local LaurentSeries HahnSeries
open scoped Polynomial

variable (B : Base) (p : ℕ) [Fact p.Prime]

abbrev Red (n : ℕ) := ModPower p (Integers p) n

/-- Coercion of integral Laurent series to Cp. -/
def includeLS : (Integers p)⸨X⸩ →+* ℂ_[p]⸨X⸩ :=
  mapHom (algebraMap (Integers p) ℂ_[p])

/-- Reduction of integral Laurent series. -/
def reduceLS (n : ℕ) : (Integers p)⸨X⸩ →+* (Red p n)⸨X⸩ :=
  mapHom (ModPower.mk p n)

variable {p}

section Reduction

variable (x : (Integers p)⸨X⸩)

@[simp] lemma coeff_includeLS (i : ℤ) :
    (includeLS p x).coeff i = x.coeff i := rfl

lemma includeLS_injective : Function.Injective (includeLS p) :=
  mapHom_injective Subtype.val_injective

lemma gaussLE_includeLS : GaussLE (includeLS p x) 1 :=
  fun _ => norm_coe_le_one _

lemma exists_includeLS (z : ℂ_[p]⸨X⸩) (h : GaussLE z 1) :
    ∃ y, includeLS p y = z :=
  mem_range_mapHom.mpr fun i => ⟨⟨_, h i⟩, rfl⟩

@[simp] lemma coeff_reduceLS (n : ℕ) (i : ℤ) :
    (reduceLS p n x).coeff i = ModPower.mk p n (x.coeff i) := rfl

lemma coeff_reduceLS_eq_zero (n : ℕ) (i : ℤ) :
    (reduceLS p n x).coeff i = 0 ↔
      ‖(includeLS p x).coeff i‖ ≤ ((p : ℝ)⁻¹)^n := by
  rw [coeff_reduceLS, coeff_includeLS, ModPower.mk_eq_zero, dvd_iff_norm_le]
  change ‖(x.coeff i : ℂ_[p])‖ ≤ ‖((p : ℂ_[p])^n)‖ ↔ _
  rw [norm_pow, norm_p]

lemma reduceLS_eq (y : (Integers p)⸨X⸩) (n : ℕ) :
    reduceLS p n x = reduceLS p n y ↔
      GaussLE (includeLS p x - includeLS p y) (((p : ℝ)⁻¹)^n) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, HahnSeries.ext_iff, funext_iff]
  simp only [coeff_zero, coeff_reduceLS_eq_zero, GaussLE]

lemma ext_reduceLS {x y : (Integers p)⸨X⸩}
    (h : ∀ n, reduceLS p n x = reduceLS p n y) : x = y := by
  rw [HahnSeries.ext_iff, funext_iff]
  intro i
  exact ModPower.ext p fun n => by rw [← coeff_reduceLS, ← coeff_reduceLS, h]

lemma down_reduceLS {m n : ℕ} (h : m ≤ n) :
    mapHom (ModPower.down p h) (reduceLS p n x) = reduceLS p m x := rfl

lemma includeLS_Q :
    includeLS p (B.qval (Base.param _)) =
      algebraMap ℂ_[p][X] ℂ_[p]⸨X⸩ (B.QOver ℂ_[p]) := by
  rw [includeLS, B.map_qval, Base.map_param, B.qval_param]

lemma reduceLS_Q (n : ℕ) :
    reduceLS p n (B.qval (Base.param _)) = B.qval (Base.param _) := by
  rw [reduceLS, B.map_qval, Base.map_param]

variable (p) in
lemma norm_coeff_Q_le_one (i : ℕ) : ‖(B.QOver ℂ_[p]).coeff i‖ ≤ 1 := by
  rw [← B.map_QOver (algebraMap (Integers p) ℂ_[p]), Polynomial.coeff_map]
  exact norm_coe_le_one _

/-- Lower a degree bound to one that's true mod pⁿ. -/
lemma trim_degree {n : ℕ} {d : ℤ} (h : DegreeLE (reduceLS p n x) d) :
    ∃ y, reduceLS p n y = reduceLS p n x ∧ DegreeLE (includeLS p y) d := by
  refine ⟨mkOfBound (fun i => if d < i then 0 else x.coeff i) x.order (fun i hi =>
    by rw [coeff_eq_zero_of_lt_order hi, ite_self]), ?_, ?_⟩
  · rw [HahnSeries.ext_iff, funext_iff]; intro i
    rw [coeff_reduceLS, coeff_mkOfBound]; split
    · rw [map_zero, h i ‹_›]
    · rfl
  · intro i hi; rw [coeff_includeLS, coeff_mkOfBound, ite_eq_left hi]; rfl

lemma slope_includeLS_iff :
    Slope (B.QOver ℂ_[p]) (includeLS p x) ↔
      ∃ c : ℕ, ∀ n : ℕ, let d := c + 2 * p * n
        DegreeLE (B.qval (Base.param _) ^ d * reduceLS p n x)
          (((B.Q.natDegree : ℤ) + 1) * d) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := h.tail (norm_coeff_Q_le_one B p)
    refine ⟨c, ?_⟩
    intro n d i hi
    rw [← reduceLS_Q, ← map_pow, ← map_mul, coeff_reduceLS_eq_zero, map_mul, map_pow,
      includeLS_Q]
    exact hc n d le_rfl i (by rwa [B.natDegree_QOver])
  · rintro ⟨c, hc⟩
    refine ⟨c, 1, gaussLE_includeLS x, fun n => ?_⟩
    let d := c + 2*p*n
    let v : (Integers p)⸨X⸩ := (B.qval (Base.param _)) ^ d
    have hu : IsUnit v := B.unit_qval_param.pow d
    obtain ⟨z, hz, hdeg⟩ := trim_degree (p := p) (n := n) (d := ((B.Q.natDegree : ℤ)+1)*d)
      (v*x) (by rw [map_mul, show v = _ from rfl, map_pow, reduceLS_Q]; exact hc n)
    obtain ⟨y, rfl⟩ : v ∣ z := hu.dvd
    refine ⟨includeLS p y, ?_, ?_⟩
    · rw [PoleLE, ← includeLS_Q, ← map_pow, ← map_mul, B.natDegree_QOver]
      exact hdeg
    · rw [one_mul, ← reduceLS_eq]
      apply (hu.map (reduceLS p n)).mul_right_inj.mp
      rw [← map_mul, ← map_mul, hz]

/-- Criterion with local budgets on the precision representatives. -/
lemma slope_of_budget (D : B.Boundary (Integers p)) (c : ℕ)
    (h : ∀ n, ∃ y : B.Coord (Red p n), B.atCusp _ y = reduceLS p n x ∧
      (D.map (ModPower.mk p n)).Budget y (c+2*p*n)) :
    Slope (B.QOver ℂ_[p]) (includeLS p x) := by
  rw [slope_includeLS_iff]
  refine ⟨c, ?_⟩
  intro n d
  obtain ⟨y, hy, hb⟩ := h n
  rw [← hy]
  exact Base.Boundary.degree_cleared _ _ _ hb

end Reduction

namespace SlopeAux

section Range

lemma mem_of_mul_unit {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {u : R} (hu : IsUnit u) {x : S} (h : f u * x ∈ f.range) :
    x ∈ f.range := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨z, rfl⟩ : u ∣ y := hu.dvd
  exact ⟨z, (hu.map f).mul_right_inj.mp (by rw [← map_mul, hy])⟩

variable {R : Type*} [CommRing R]

lemma single_mem (i : ℤ) (r : R) : single i r ∈ (B.atCusp R).range := by
  induction i using Int.induction_on with
  | zero => exact ⟨algebraMap R _ r, B.atCusp_algebraMap _⟩
  | succ n ih =>
    simpa [Base.param] using (B.atCusp R).range.mul_mem ih ((B.atCusp R).mem_range_self (B.t R))
  | pred n ih =>
    apply mem_of_mul_unit _ (((B.ordinary_iff _).mp (B.ordinary_t R)).1)
    rwa [B.atCusp_t, Base.param, single_mul_single, add_sub_cancel, one_mul]

lemma mem_of_degreeLE {x : R⸨X⸩} {d : ℤ} (h : DegreeLE x d) :
    x ∈ (B.atCusp R).range := by
  have hx : x = ∑ i ∈ Finset.Icc x.order d, single i (x.coeff i) := by
    ext i; rw [coeff_sum]
    rw [Finset.sum_eq_single i]
    · rw [coeff_single, ite_eq_left rfl]
    · intro j _ hj
      rw [coeff_single, ite_eq_right (Ne.symm hj)]
    · intro hi
      rw [Finset.mem_Icc] at hi
      rw [coeff_single, ite_eq_left rfl]
      by_cases hd : d < i
      · exact h _ hd
      · exact coeff_eq_zero_of_lt_order (by omega)
  rw [hx]
  exact (B.atCusp R).range.sum_mem (fun i _ => single_mem ..)

lemma reduceLS_mem {x : (Integers p)⸨X⸩}
    (h : Slope (B.QOver ℂ_[p]) (includeLS p x)) (n : ℕ) :
    reduceLS p n x ∈ (B.atCusp _).range := by
  obtain ⟨c, hc⟩ := (slope_includeLS_iff B x).mp h
  apply mem_of_mul_unit _ ((B.ordinary_t _).qval.pow (c+2*p*n))
  rw [map_pow, B.map_qval, B.atCusp_t]
  exact mem_of_degreeLE B (hc n)

end Range

section Lift

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

lemma exists_comp (f : S →+* T) (hf : Function.Injective f) (g : R →+* T)
    (h : ∀ x, g x ∈ f.range) :
    ∃ g' : R →+* S, ∀ x, f (g' x) = g x := by
  choose k hk using h
  exact ⟨{ toFun := k
           map_add' := fun x y => hf (by rw [hk, map_add, map_add, hk, hk])
           map_mul' := fun x y => hf (by rw [hk, map_mul, map_mul, hk, hk])
           map_zero' := hf (by rw [hk, map_zero, map_zero])
           map_one' := hf (by rw [hk, map_one, map_one]) }, hk⟩

lemma exists_away_lift (i : R →+* S) (r : R) (hi : Function.Injective i)
    (hr : IsUnit (i r))
    (hs : ∀ y : S, ∃ (n : ℕ) (x : R), y * i r ^ n = i x)
    (f : R →+* T) (hf : IsUnit (f r)) :
    ∃ g : S →+* T, ∀ x, g (i x) = f x := by
  let := i.toAlgebra
  have : IsLocalization.Away r S :=
    IsLocalization.Away.mk r hr hs fun a b h => ⟨0, by rw [hi h]⟩
  exact ⟨IsLocalization.Away.lift r hf, IsLocalization.Away.lift_eq r hf⟩

end Lift

variable (p)

/-- Integral slope series. -/
def integralSlope : Subring (Integers p)⸨X⸩ :=
  (slopeAlgebra (B.QOver ℂ_[p])).toSubring.comap (includeLS p)

def promote : integralSlope B p →+* SlopeRing B p :=
  ((includeLS p).comp (integralSlope B p).subtype).codRestrict _ fun x => x.property

variable {p}

lemma promote_injective : Function.Injective (promote B p) :=
  fun _ _ h => Subtype.ext (includeLS_injective (congrArg Subtype.val h))

section Scale

variable (p) in
lemma p_cp_unit : IsUnit (p : ℂ_[p]) :=
  isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

variable (p) in
lemma p_slope_unit : IsUnit (p : SlopeRing B p) := by
  rw [← map_natCast (algebraMap ℂ_[p] (SlopeRing B p))]
  exact (p_cp_unit p).map _

lemma exists_promote (x : SlopeRing B p) :
    ∃ (n : ℕ) (y : integralSlope B p), x * (p : SlopeRing B p)^n = promote B p y := by
  obtain ⟨M, hM⟩ := Slope.bounded x.property
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M hp
  have hpn : M * ‖(p : ℂ_[p]) ^ n‖ ≤ 1 := by
    rw [norm_pow, norm_p, inv_pow, ← div_eq_mul_inv]
    exact (div_le_one (pow_pos (lt_trans zero_lt_one hp) _)).mpr hn.le
  let z := x * (p : SlopeRing B p)^n
  have hz : GaussLE z.val 1 := by
    unfold z
    rw [← map_natCast (algebraMap ℂ_[p] (SlopeRing B p)), ← map_pow]
    exact (hM.mul (GaussLE.single 0 le_rfl)).mono hpn
  obtain ⟨y, hy⟩ := exists_includeLS _ hz
  refine ⟨n, ⟨y, ?_⟩, Subtype.ext hy.symm⟩
  change Slope _ (includeLS p y)
  rw [hy]
  exact z.property

end Scale

section Render

variable (p)

lemma render_exists (n : ℕ) :
    ∃ f : integralSlope B p →+* B.Coord (Red p n), ∀ x, B.atCusp _ (f x) = reduceLS p n x :=
  exists_comp _ B.atCusp_injective ((reduceLS p n).comp (integralSlope B p).subtype)
    (fun x => reduceLS_mem B x.property n)

/-- Unique expression of a reduction as a function on the punctured line. -/
def render (n : ℕ) : integralSlope B p →+* B.Coord (Red p n) :=
  (render_exists B p n).choose

variable {p}

lemma atCusp_render (n : ℕ) (x : integralSlope B p) :
    B.atCusp _ (render B p n x) = reduceLS p n x :=
  (render_exists B p n).choose_spec x

lemma down_render {m n : ℕ} (h : m ≤ n) (x : integralSlope B p) :
    B.map (ModPower.down p h) (render B p n x) = render B p m x := by
  apply B.atCusp_injective
  rw [← B.atCusp_map, atCusp_render, down_reduceLS, atCusp_render]

end Render

section Point

variable (a : Integers p) (ha : B.Ordinary a)

def evalRed (n : ℕ) : B.Coord (Red p n) →+* Red p n :=
  B.eval (RingHom.id _) (ModPower.mk p n a) (ha.map _)

lemma render_compatible (x : integralSlope B p) :
    ModPower.Compatible fun n => evalRed B a ha n (render B p n x) := by
  intro m n h
  dsimp only
  rw [← down_render B h x]
  refine DFunLike.congr_fun
    (f := (ModPower.down p h).comp (evalRed B a ha n))
    (g := (evalRed B a ha m).comp (B.map (ModPower.down p h))) ?_ _
  apply B.coord_ext <;> simp [evalRed]

def evalIntegral : integralSlope B p →+* Integers p :=
  ModPower.limitHom (fun n => (evalRed B a ha n).comp (render B p n))
    (render_compatible B a ha)

lemma mk_evalIntegral (x : integralSlope B p) (n : ℕ) :
    ModPower.mk p n (evalIntegral B a ha x) = evalRed B a ha n (render B p n x) := by
  rw [evalIntegral, ModPower.mk_limitHom]; rfl

lemma evalIntegral_eq (x : integralSlope B p) (c : Integers p)
    (h : ∀ n, ∃ y : B.Coord (Red p n), B.atCusp _ y = reduceLS p n x ∧
      evalRed B a ha n y = ModPower.mk p n c) :
    evalIntegral B a ha x = c := by
  refine ModPower.ext p fun n => ?_
  obtain ⟨y, hy, e⟩ := h n
  rw [mk_evalIntegral, B.atCusp_injective ((atCusp_render B n x).trans hy.symm), e]

lemma point_exists :
    ∃ f : SlopeRing B p →ₐ[ℂ_[p]] ℂ_[p], ∀ x, f (promote B p x) = evalIntegral B a ha x := by
  obtain ⟨g, hg⟩ := exists_away_lift (S := SlopeRing B p)
    (promote B p) (p : integralSlope B p)
    (promote_injective (p := p) B)
    (by rw [map_natCast]; exact p_slope_unit B p)
    (fun y => by rw [map_natCast]; exact exists_promote B y)
    ((algebraMap (Integers p) ℂ_[p]).comp (evalIntegral B a ha))
    (by rw [map_natCast]; exact p_cp_unit p)
  have hc : g.comp (algebraMap ℂ_[p] _) = RingHom.id _ := by
    refine IsFractionRing.ringHom_ext fun c : Integers p => ?_
    let x := algebraMap ℂ_[p] (SlopeRing B p) c
    let y : integralSlope B p := ⟨C c, by
      change Slope _ (includeLS p (C c))
      rw [includeLS, mapHom_C]
      exact Slope.C _⟩
    have hp : promote B p y = x :=
      Subtype.ext (mapHom_C (algebraMap (Integers p) ℂ_[p]) c)
    have hy : evalIntegral B a ha y = c := by
      apply evalIntegral_eq
      intro n
      refine ⟨algebraMap _ _ (ModPower.mk p n c), ?_, ?_⟩
      · rw [B.atCusp_algebraMap]
        exact (mapHom_C ..).symm
      · simp [evalRed]
    change g x = c
    rw [← hp, hg, RingHom.comp_apply, hy]; rfl
  exact ⟨{ g with commutes' := fun c => DFunLike.congr_fun hc c }, hg⟩

/-- Evaluation of slope series at ordinary points. -/
def evalSlope : SlopeRing B p →ₐ[ℂ_[p]] ℂ_[p] :=
  (point_exists B a ha).choose

lemma evalSlope_promote (x : integralSlope B p) :
    evalSlope B a ha (promote B p x) = evalIntegral B a ha x :=
  (point_exists B a ha).choose_spec x

lemma evalSlope_eq (x : SlopeRing B p) (y : (Integers p)⸨X⸩)
    (hy : includeLS p y = x) (c : Integers p)
    (h : ∀ n, ∃ z : B.Coord (Red p n), B.atCusp _ z = reduceLS p n y ∧
      evalRed B a ha n z = ModPower.mk p n c) :
    evalSlope B a ha x = c := by
  let z : integralSlope B p := ⟨y, by change Slope _ (includeLS p y); rw [hy]; exact x.property⟩
  have : promote B p z = x := Subtype.ext hy
  rw [← this, evalSlope_promote, evalIntegral_eq B a ha z c h]

lemma evalSlope_param (x : SlopeRing B p) (hx : x.val = Base.param _) :
    evalSlope B a ha x = a := by
  refine evalSlope_eq B a ha x (Base.param _) ?_ a ?_
  · rw [hx, includeLS, Base.map_param]
  · intro n
    exact ⟨B.t _, by rw [B.atCusp_t, reduceLS, Base.map_param],
      by rw [evalRed, B.eval_t]⟩

end Point

section Detection

open IsLocalRing

variable (p) in
lemma teich_family :
    ∃ (ι : Type) (_ : Infinite ι) (a : ι → Integers p),
      (∀ i, IsTeich (a i)) ∧ (∀ i, B.Ordinary (a i)) ∧
      Pairwise fun i j => IsUnit (a i - a j) := by
  classical
  let s : Set (res ℂ_[p]) := {i | B.dval i ≠ 0}
  have hs : s.Infinite := by
    rw [show s = {i | B.dval i = 0}ᶜ from rfl]
    apply Set.Finite.infinite_compl
    refine ((B.dOver (res ℂ_[p])).roots.toFinset.finite_toSet).subset (fun i hi => ?_)
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots]
    · exact hi
    · exact mul_ne_zero Polynomial.X_ne_zero (B.QOver_ne_zero _)
  have nz (i : s) : (i.val : res ℂ_[p]) ≠ 0 := fun h =>
    i.property (by rw [h, B.dval_eq, zero_mul])
  choose n a hn ha he using fun i => exists_teich_res p (nz i)
  refine ⟨s, hs.to_subtype, a, fun i => ⟨n i,
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (hn i), ha i⟩, ?_, ?_⟩
  · intro i
    rw [B.ordinary_iff_dval, ← notMem_maximalIdeal, ← residue_eq_zero_iff,
        B.map_dval, he]
    exact i.property
  · intro i j h
    rw [← notMem_maximalIdeal, ← residue_eq_zero_iff, map_sub, he, he, sub_eq_zero]
    exact Subtype.val_injective.ne h

lemma detectIntegral (x : integralSlope B p)
    (h : ∀ a, IsTeich a → ∀ ha, evalIntegral B a ha x = 0) :
    x = 0 := by
  obtain ⟨ι, inst, a, ht, ho, hd⟩ := teich_family B p
  apply Subtype.ext
  refine ext_reduceLS fun n => ?_
  change reduceLS p n x.val = reduceLS p n 0
  have he : render B p n x = 0 := by
    refine B.detect_points (fun i => ModPower.mk p n (a i)) ?_
      (fun i => (ho i).map _) _ ?_
    · intro i j hij
      rw [← map_sub]
      exact (hd hij).map _
    · intro i
      change evalRed B _ (ho i) n (render B p n x) = 0
      rw [← mk_evalIntegral, h _ (ht i), map_zero]
  rw [← atCusp_render B, he, map_zero, map_zero]

lemma detectSlope (x y : SlopeRing B p)
    (h : ∀ a, IsTeich a → ∀ ha, evalSlope B a ha x = evalSlope B a ha y) :
    x = y := by
  obtain ⟨n, z, hz⟩ := exists_promote B (x - y)
  have h0 : z = 0 := by
    refine detectIntegral B z fun a ht ha => Subtype.ext ?_
    change (evalIntegral B a ha z : ℂ_[p]) = 0
    rw [← evalSlope_promote, ← hz, map_mul, map_sub (evalSlope B a ha) x y, h _ ht, sub_self, zero_mul]
  rw [← sub_eq_zero]
  apply ((p_slope_unit B p).pow n).mul_left_inj.mp
  rw [hz, h0, map_zero, zero_mul]

end Detection

section Coordinate

open L.Base

variable {R : Type*} [CommRing R]

lemma degreeLE_pow {x : R⸨X⸩} {d : ℤ} (hx : DegreeLE x d) (n : ℕ) :
    DegreeLE (x^n) (d*n) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, mul_zero]
    exact DegreeLE.single 0 1
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact ih.mul hx

lemma degree_ratio {u v z : R⸨X⸩} {d : ℤ} (hd : 0 ≤ d)
    (hu : DegreeLE u d) (hv : DegreeLE v d) (hz : v*z = 1)
    (n : ℕ) (hn : (u-v)^n = 0) :
    DegreeLE (u^n * z) (d*n) := by
  rw [← sub_zero (u^n), ← hn]
  clear hn
  have he : DegreeLE (u-v) d := by rw [sub_eq_add_neg]; exact hu.add hv.neg
  induction n with
  | zero => rw [pow_zero, pow_zero, sub_self, zero_mul]; exact .zero _
  | succ n ih =>
    rw [pow_succ', pow_succ',
      show (u * u^n - (u-v) * (u-v)^n) * z =
        u * ((u^n - (u-v)^n)*z) + (v*z) * (u-v)^n by ring,
      hz, one_mul, Nat.cast_succ, mul_add, mul_one, add_comm (d*_)]
    exact (hu.mul ih).add ((degreeLE_pow he n).mono (by omega))

lemma degree_q :
    DegreeLE (B.qval (param R)) ((B.Q.natDegree : ℤ) + 1) := by
  rw [B.qval_param]
  exact (DegreeLE.poly _).mono (by have := B.natDegree_QOver_le R; omega)

lemma degree_q_pow (k : ℕ) :
    DegreeLE (B.qval (param R ^ k)) (((B.Q.natDegree : ℤ) + 1)*k) := by
  let P := (B.QOver R).comp (Polynomial.X ^ k)
  have he : algebraMap R[X] R⸨X⸩ P = B.qval (param R ^ k) := by
    rw [← eval_param]
    unfold P
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        ← Polynomial.eval_map, B.map_QOver, Base.qval]
  rw [← he]
  refine (DegreeLE.poly _).mono ?_
  exact_mod_cast Polynomial.natDegree_comp_le.trans
    (Nat.mul_le_mul ((B.natDegree_QOver_le R).trans (Nat.le_succ _))
      (Polynomial.natDegree_X_pow_le k))

variable (p)

lemma q_pow_unit {k : ℕ} (hk : k ≠ 0) :
    IsUnit (B.qval (param R ^ k)) := by
  rw [← coe_X, ← map_pow, ← B.map_qval]
  refine IsUnit.map _ ?_
  rw [PowerSeries.isUnit_iff_constantCoeff, B.map_qval, map_pow, PowerSeries.constantCoeff_X,
      zero_pow hk, B.qval_zero]
  exact isUnit_one

lemma q_congr (x : R) {k : ℕ} (hk : k = 1 ∨ k = p) :
    (p : R) ∣ B.qval x ^ k - B.qval (x^k) := by
  rcases hk with h | h
  · simp [h]
  · rw [h, dvd_sub_iff_mod, map_pow, B.map_qval, B.map_qval, map_pow]
    exact B.map_qval (frob p (cast_quot_eq_zero p dvd_rfl)) _

lemma slope_inverse_q {k : ℕ} (hk : k = 1 ∨ k = p)
    (z : (Integers p)⸨X⸩)
    (hz : B.qval (param _ ^ k) * z = 1) :
    Slope (B.QOver ℂ_[p]) (includeLS p z) := by
  rw [slope_includeLS_iff]
  refine ⟨0, ?_⟩
  intro n
  dsimp only
  obtain ⟨m, hm, e⟩ : ∃ m, n ≤ m ∧ 0 + 2*p*n = k*m := by
    have hp := (Fact.out : p.Prime).pos
    rcases hk with h | h
    · exact ⟨2*p*n, Nat.le_mul_of_pos_left _ (by omega), by rw [h]; ring⟩
    · exact ⟨2*n, by omega, by rw [h]; ring⟩
  rw [e, pow_mul, Nat.cast_mul, ← mul_assoc]
  apply degree_ratio (by positivity) (degreeLE_pow (degree_q B) k) (degree_q_pow B k)
  · rw [reduceLS, ← map_param (ModPower.mk p n), ← map_pow, ← B.map_qval, ← map_mul, hz, map_one]
  · have h := pow_dvd_pow_of_dvd (q_congr B p (param (Red p n)) hk) m
    have hp := ModPower.nil_of_hom (algebraMap (Red p n) (Red p n)⸨X⸩)
    rwa [pow_eq_zero_of_le hm hp, zero_dvd_iff] at h

/-- Parameter in the slope ring. -/
def T : SlopeRing B p := ⟨param ℂ_[p], Slope.single _ _⟩

lemma isUnit_T : IsUnit (T B p) := by
  apply IsUnit.of_mul_eq_one ⟨single (-1) 1, Slope.single _ _⟩
  apply Subtype.ext
  change single (1 : ℤ) (1 : ℂ_[p]) * single (-1) 1 = 1
  simp

lemma ordinary_T_pow {k : ℕ} (hk : k = 1 ∨ k = p) :
    B.Ordinary (T B p ^ k) := by
  have hk' : k ≠ 0 := by have := (Fact.out : p.Prime).pos; omega
  rw [B.ordinary_iff_dval, B.dval_eq]
  apply ((isUnit_T B p).pow k).mul
  obtain ⟨z, hz⟩ := (q_pow_unit B (R := Integers p) hk').exists_right_inv
  apply IsUnit.of_mul_eq_one ⟨includeLS p z, slope_inverse_q B p hk z hz⟩
  let f : SlopeRing B p →+* ℂ_[p]⸨X⸩ := (slopeAlgebra (B.QOver ℂ_[p])).val.toRingHom
  exact Subtype.ext (show f (B.qval (T B p ^ k)) * includeLS p z = 1 by
    rw [B.map_qval f (T B p ^ k), map_pow f (T B p)]
    have h : f (T B p) = includeLS p (param _) := (map_param _).symm
    rw [h, ← map_pow, ← B.map_qval, ← map_mul, hz, map_one])

lemma ordinary_T : B.Ordinary (T B p) := by
  simpa using ordinary_T_pow B p (Or.inl rfl)

end Coordinate

end SlopeAux

open SlopeAux

namespace LogOp

open L.Base
open scoped PowerSeries ModPower

variable {B} {π : Integers p} (L : LogOp B π)

/-- Naturality along a subring containing x and with the right ratio. -/
lemma power_mem {S : Type} [CommRing S]
    (g : Integers p →+* S) (x : S) (hx : IsUnit (B.qval x)) (hn : IsNilpotent (p : S))
    (R : Subring S) (hg : ∀ a, g a ∈ R) (hxr : x ∈ R)
    (z : S) (hz : z ∈ R)
    (hu : B.qval x ^ p * (g π * z + 1) = B.qval (x^p)) :
    L.power g x hx hn ∈ R := by
  let f := g.codRestrict R hg
  let y : R := ⟨x, hxr⟩
  let u := f π * ⟨z, hz⟩ + 1
  have h : Matches B π f y (y^p) u :=
    { nil := by
        obtain ⟨n, he⟩ := hn
        exact ⟨n, R.subtype_injective (by rw [map_pow, map_natCast, map_zero, he])⟩
      congr := by simp
      congrD := by simp [u]
      ratio := by
        rw [B.dval_eq, B.dval_eq, mul_pow, mul_assoc]
        congr 1
        apply R.subtype_injective
        rw [B.map_qval, map_pow, map_mul, map_pow, B.map_qval]
        exact hu.symm }
  have e : R.subtype (L.val _ _ _ _ h) = L.power g x hx hn := by
    rw [L.natural, power]
    refine L.val_congr rfl rfl (map_pow ..) ?_
    apply (hx.pow p).mul_right_inj.mp
    rw [B.powerRatio_eq p hx]
    exact hu
  rw [← e]
  exact Subtype.property _

section FinitePoleEstimate

variable {S : Type} [CommRing S]

lemma power_order (g : Integers p →+* S)
    (x : S⟦X⟧) (hx : IsUnit (B.qval (x : S⸨X⸩))) (hn : IsNilpotent (p : S⸨X⸩))
    (z : S⸨X⸩) (hz : HasOrder z (-p)) (n : ℕ) (hz0 : z^(2*n) = 0)
    (hu : B.qval (x : S⸨X⸩) ^ p * (C (g π) * z + 1) = B.qval ((x : S⸨X⸩)^p)) :
    HasOrder (L.power ((algebraMap S _).comp g) x hx hn) (-(2*(p : ℤ)*n)) := by
  let f := Polynomial.eval₂RingHom (ofPowerSeries ℤ S) z
  have hr (y : S⟦X⟧) : (y : S⸨X⸩) ∈ f.range :=
    ⟨Polynomial.C y, Polynomial.eval₂_C ..⟩
  have hm := L.power_mem ((algebraMap S _).comp g) (x : S⸨X⸩) hx hn f.range
    (fun a => by
      change C (g a) ∈ f.range
      rw [← ofPowerSeries_C]; exact hr _)
    (hr x) z ⟨Polynomial.X, Polynomial.eval₂_X ..⟩ hu
  obtain ⟨P, hP⟩ := hm
  rw [← hP]
  clear hP
  change HasOrder (P.eval₂ _ z) _
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    rw [Polynomial.eval₂_add]
    exact ihP.add ihQ
  | monomial k y =>
    rw [Polynomial.eval₂_monomial]
    by_cases hk : 2*n ≤ k
    · rw [pow_eq_zero_of_le hk hz0, mul_zero]; exact hasOrder_zero _
    apply ((hasOrder_coe y).mul (hz.pow k)).mono
    rw [zero_add, mul_neg, neg_le_neg_iff, mul_right_comm 2]
    exact mul_le_mul_of_nonneg_right (by omega) (by omega)

lemma power_order_factor (g : Integers p →+* S)
    (x : S⟦X⟧) (hx : IsUnit (B.qval (x : S⸨X⸩))) (hn : IsNilpotent (p : S⸨X⸩))
    (n : ℕ) (hp : (p : S⸨X⸩)^n = 0)
    (hq : ∃ v : S⟦X⟧, IsUnit v ∧ B.qval x = PowerSeries.X * v) :
    HasOrder (L.power ((algebraMap S _).comp g) x hx hn) (-(2*(p : ℤ)*n)) := by
  obtain ⟨v, hv, he⟩ := hq
  obtain ⟨r, hr⟩ := (dvd_sub_comm.mp (q_congr B p x (Or.inr rfl)))
  obtain ⟨s, rfl⟩ : v^p ∣ r := (hv.pow p).dvd
  have hπ : C (g π) ^ 2 = (p : S⸨X⸩) := sq_map L.sq ((algebraMap S _).comp g)
  apply L.power_order (z := C (g π) * (single (-(p : ℤ)) 1 * (s : S⸨X⸩)))
  · simpa using (hasOrder_C (g π)).mul
      ((hasOrder_single (-(p : ℤ)) 1).mul (hasOrder_coe s))
  · rw [mul_pow, pow_mul, hπ, hp, zero_mul]
  · rw [mul_add, mul_one, ← eq_sub_iff_add_eq]
    rw [← map_pow, ← B.map_qval, ← B.map_qval, ← map_pow, ← map_sub, hr,
      he, map_pow, map_mul, coe_X, mul_pow, param_pow, map_mul, map_natCast, map_mul, map_pow,
      ← mul_assoc (C _), ← pow_two, hπ]
    have hmono : single (p : ℤ) 1 * single (-(p : ℤ)) 1 = (1 : S⸨X⸩) := by simp
    conv_rhs => rw [← one_mul ((p : S⸨X⸩) * _), ← hmono]
    ring

end FinitePoleEstimate

section Integrate

variable {R : Type} [CommRing R] [IsPrecomplete (powerIdeal p R) R]
    (g : Integers p →+* R) (x : R) (hx : IsUnit (B.qval x))

lemma exists_integral :
    ∃ y : R, ∀ {S : Type} [CommRing S] (f : R →+* S) hn,
      f y = L.power (f.comp g) (f x) (B.isUnit_qval_map hx f) hn :=
  ModPower.exists_test p _ (by
    intro S U _ _ i j h k
    exact L.map_power j (i.comp g) (i x) (B.isUnit_qval_map hx i) h)

/-- Integrated value on an adically (pre-)complete ring. -/
def integrate : R :=
  (L.exists_integral g x hx).choose

lemma map_integrate {S : Type} [CommRing S] (f : R →+* S) hn :
    f (L.integrate g x hx) =
      L.power (f.comp g) (f x) (B.isUnit_qval_map hx f) hn :=
  (L.exists_integral g x hx).choose_spec f hn

end Integrate

/-- Integrated series. -/
def cuspValue : (Integers p)⟦X⟧ :=
  L.integrate PowerSeries.C _ B.isUnit_qval_X

/-- Integrated value at an ordinary point. -/
def pointValue (a : Integers p) (ha : B.Ordinary a) : Integers p :=
  L.integrate (RingHom.id _) a ha.qval

section Precision

variable (n : ℕ)

def expression : B.Coord (Red p n) :=
  L.power ((algebraMap (Red p n) _).comp (ModPower.mk p n)) (B.t _) (B.ordinary_t _).qval
    ⟨n, ModPower.nil_of_hom (algebraMap (Red p n) _)⟩

lemma eval_expression {S : Type} [CommRing S] (g : Red p n →+* S) (x : S) (hx : B.Ordinary x)
    (hn : IsNilpotent (p : S)) :
    B.eval g x hx (L.expression n) =
      L.power (g.comp (ModPower.mk p n)) x hx.qval hn := by
  erw [expression, L.map_power]
  exact L.power_congr (RingHom.ext fun _ => B.eval_algebraMap g x hx _) (B.eval_t ..)

lemma point_expression (a : Integers p) (ha : B.Ordinary a) :
    evalRed B a ha n (L.expression n) = ModPower.mk p n (L.pointValue a ha) := by
  rw [evalRed, pointValue, L.map_integrate _ _ _ _ (ModPower.isNilpotent ..)]
  exact L.eval_expression n _ _ _ _

set_option backward.isDefEq.respectTransparency false in
lemma cusp_expression :
    B.atCusp _ (L.expression n) = reduceLS p n L.cuspValue := by
  let f := (reduceLS p n).comp (ofPowerSeries ℤ _)
  let hn : IsNilpotent (p : (Red p n)⸨X⸩) :=
    isNilpotent_laurent (ModPower.isNilpotent ..)
  rw [atCusp, series, L.eval_expression n _ _ _ hn]
  change _ = f L.cuspValue
  rw [cuspValue, L.map_integrate _ _ _ _ hn]
  symm
  apply L.power_congr
  · refine RingHom.ext fun x => ?_
    unfold f
    rw [RingHom.comp_apply, RingHom.comp_apply, ofPowerSeries_C, reduceLS, mapHom_C]; rfl
  · unfold f
    rw [RingHom.comp_apply, coe_X, reduceLS, map_param]

lemma root_expression (D : B.Boundary (Red p n)) (i) :
    HasOrder (D.atRoot i (L.expression n)) (-(2*(p : ℤ)*n)) := by
  have hp := ModPower.nil_of_hom (algebraMap (Red p n) (Red p n)⸨X⸩)
  rw [Boundary.atRoot, series, L.eval_expression n _ _ _ ⟨n, hp⟩]
  exact L.power_order_factor (ModPower.mk p n) (nearPS (D.root i))
    (D.ordinary_near i).qval _ _ hp (D.nearPS_factor i)

lemma infinity_expression (D : B.Boundary (Red p n)) :
    D.atInfinity (L.expression n) =
      L.atInfinity (ModPower.mk p n) D.ordinary_infinity (ModPower.isNilpotent ..) :=
  L.eval_expression n _ _ D.ordinary_infinity (isNilpotent_laurent (ModPower.isNilpotent ..))

end Precision

lemma slope_cuspValue (D : B.Boundary (Integers p)) (h : L.FinitePole) :
    Slope (B.QOver ℂ_[p]) (includeLS p L.cuspValue) := by
  obtain ⟨c, hc⟩ := h
  refine slope_of_budget B _ D (-c).toNat fun n =>
    ⟨L.expression n, L.cusp_expression n, fun i => (L.root_expression n _ i).mono ?_, ?_⟩
  · push_cast; omega
  · rw [L.infinity_expression]
    exact (hc _ _ _ _).mono (by omega)

end LogOp

section Kit

def sendLine (x : SlopeRing B p) (hx : B.Ordinary x) :
    B.line.R →+* SlopeRing B p :=
  (B.eval ((algebraMap ℂ_[p] _).comp (algebraMap ℚ _)) x hx).comp
    B.lineEqv.symm.toAlgHom.toRingHom

lemma sendLine_t (x : SlopeRing B p) (hx : B.Ordinary x) :
    sendLine B x hx B.line.t = x := by
  change B.eval _ _ hx (B.lineEqv.symm B.line.t) = _
  rw [B.lineEqv_symm_t, B.eval_t]

open scoped ModPower

/-- Kit over a separated boundary. -/
def slopeKit (D : B.Boundary (Integers p)) : SlopeKit B p where
  here := sendLine B _ (ordinary_T B p)
  there := sendLine B _ (ordinary_T_pow B p (Or.inr rfl))
  coe_here_t := by rw [sendLine_t]; rfl
  coe_there_t := by rw [sendLine_t, sendLine_t]; rfl
  point := evalSlope B
  point_here_t a ha := evalSlope_param B a ha _ (by rw [sendLine_t]; rfl)
  detect := detectSlope B
  cusp L := L.cuspValue
  map_cusp L _ _ g hn := L.map_integrate PowerSeries.C _ B.isUnit_qval_X g hn
  specialize L := L.pointValue
  map_specialize L a ha _ _ g hn :=
    L.map_integrate (RingHom.id _) a ha.qval g hn
  realize L h := ⟨_, L.slope_cuspValue D h⟩
  coe_realize L _ := mapHom_coe _ L.cuspValue
  point_realize L h a ha := evalSlope_eq B a ha _ L.cuspValue rfl _ (fun n =>
    ⟨L.expression n, L.cusp_expression n, L.point_expression n _ ha⟩)

theorem KitClaim.assemblyStep : KitClaim := by
  intro b
  filter_upwards [b.eventually_boundary] with l hl h
  exact ⟨slopeKit b (Classical.choice hl)⟩

end Kit

end OAI.NumberTheory.Transcendence.MumfordTate.F
