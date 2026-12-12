module

public import OAI.NumberTheory.Transcendence.Exponential.Peak.Defs

/-!
# Peak division coordinates and grid

The concrete `Rep` predicate realizes reduced Λ as pairs (a,u) with
n·a = j(u), modulo lattice translates. The principal lemmas are:
* `rep_coord`, `Rep.equation`, `Rep.coord_eq`: pair determines a class;
* `rep_grid`, `smallTag_tag`, `Rep.unique_small`: bijective if using only
  normalized tags;
* `Rep.eq_iff`: equality of classes iff translation by lattice;
* `Rep.add`, `Rep.cast`: addition and transition maps;
* `IsLambda.grid`, `IsLambda.tag`: equivariance;
* `cube_grid`, `int_of_cube_eq_zero`: analytic expression and injectivity
  on the unit cell.

The group geometry needed here is isolated in `PeakGeometry`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential
open CategoryTheory AlgebraicGeometry Matrix Module Drive
open Function (Bijective Injective Surjective)
open Peak

/-- Geometric prerequisites on G. -/
structure PeakGeometryFor (K : IntermediateField ℚ ℂ) [NumberField K]
    (G : AGp (Sp K)) : Prop where
  isExp : AGp.IsExp (G.exp (fiber K))
  exp_surj : Surjective (G.exp (fiber K))
  free : Module.Free ℤ (G.lattice (fiber K))
  finite : Module.Finite ℤ (G.lattice (fiber K))
  division {n : ℕ} [NeZero n] (a : G.pt (fiber K)) (b : G.pt (bar K)) :
    n • a = G.includeBar b → ∃ c : G.pt (bar K), G.includeBar c = a
  geom_good : (G.baseChange (geomBase K)).Good
  geom_exp (v : (G.baseChange (geomBase K)).Lie (fiber qbar)) :
    (G.cart (geomBase K)).pt geom_fiber ((G.baseChange _).exp _ v) =
      G.exp (fiber K) ((G.cart _).d geom_fiber v)

class PeakGeometry : Prop where
  of_good {K : IntermediateField ℚ ℂ} [NumberField K]
    {G : AGp (Sp K)} (h : G.Good) : PeakGeometryFor K G

namespace Peak

variable {K : IntermediateField ℚ ℂ} {ι : Type}
  (P : Peak K ι)

/-! ## Reduction and division -/

section

variable {n : ℕ}

lemma residue_apply (v : P.Lambda) (i) :
    P.residue n v i = P.b.repr v i := rfl

def box [Finite ι] (x : ι → ZMod n) : P.Lambda :=
  P.b.equivFun.symm (fun i => (x i).val)

@[simp] lemma repr_box [Finite ι] (x : ι → ZMod n) (i) :
    P.b.repr (P.box x) i = (x i).val :=
  congrFun (P.b.equivFun.apply_symm_apply _) i

@[simp] lemma residue_box [Finite ι] [NeZero n] (x : ι → ZMod n) :
    P.residue n (P.box x) = x := by ext; simp [residue_apply]

@[simp] lemma residue_nsmul_self (n : ℕ) (v : P.Lambda) :
    P.residue n (n • v) = 0 := by
  rw [map_nsmul]
  ext; simp [nsmul_eq_mul]

lemma residue_eq_iff [Finite ι] {v w : P.Lambda} :
    P.residue n v = P.residue n w ↔ ∃ z, w = v + n • z := by
  constructor
  · intro h
    have d (i : ι) : ∃ z : ℤ, P.b.repr w i - P.b.repr v i = n * z :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).mp (congrFun h i)
    choose z hz using d
    refine ⟨P.b.equivFun.symm z, P.b.equivFun.injective ?_⟩
    rw [map_add, map_nsmul, LinearEquiv.apply_symm_apply]
    ext i
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    exact sub_eq_iff_eq_add'.mp (hz i)
  · rintro ⟨z, rfl⟩
    rw [map_add, residue_nsmul_self, add_zero]

def divisionC (n : ℕ) : P.Lambda →+ P.G.pt (fiber K) :=
  .mk' (fun v => P.G.exp _ ((n : ℂ)⁻¹ • v.log))
    (by intros; rw [AGp.Lambda.log_add, smul_add, map_add])

@[simp] lemma nsmul_divisionC [NeZero n] (v : P.Lambda) :
    n • P.divisionC n v = P.G.ratMap (fiber K) (P.j v.u) := by
  change n • P.G.exp _ ((n : ℂ)⁻¹ • v.log) = _
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)),
    AGp.Lambda.exp_log]

end

variable [NumberField K]

lemma geometry [PeakGeometry] : PeakGeometryFor K P.G :=
  PeakGeometry.of_good P.good

lemma geom_good [PeakGeometry] : P.geom.Good := P.geometry.geom_good

lemma rep_iff {n : ℕ} {x : ι → ZMod n} {a u} : P.Rep x a u ↔
    ∃ v : P.Lambda, P.residue n v = x ∧ P.divisionC n v = P.G.includeBar a ∧ v.u = u :=
  Iff.rfl

lemma rep_zero {n : ℕ} : P.Rep (0 : ι → ZMod n) 0 0 :=
  (rep_iff P).mpr ⟨0, map_zero _, by simp, rfl⟩

variable {P} {n : ℕ} {x y : ι → ZMod n} {a b : P.Points} {u v : P.L}

lemma Rep.add (hx : P.Rep x a u) (hy : P.Rep y b v) :
    P.Rep (x + y) (a + b) (u + v) := by
  rw [rep_iff] at hx hy ⊢
  obtain ⟨p, rfl, hp, rfl⟩ := hx
  obtain ⟨q, rfl, hq, rfl⟩ := hy
  exact ⟨p + q, map_add .., by rw [map_add, map_add, hp, hq], rfl⟩

lemma Rep.neg (hx : P.Rep x a u) : P.Rep (-x) (-a) (-u) := by
  rw [rep_iff] at hx ⊢
  obtain ⟨p, rfl, hp, rfl⟩ := hx
  exact ⟨-p, map_neg .., by rw [map_neg, map_neg, hp], rfl⟩

lemma Rep.sub (hx : P.Rep x a u) (hy : P.Rep y b v) :
    P.Rep (x - y) (a - b) (u - v) := by
  simpa only [← sub_eq_add_neg] using hx.add hy.neg

variable [NeZero n]

lemma Rep.equation (hx : P.Rep x a u) : n • a = P.jBar u := by
  obtain ⟨p, -, hp, rfl⟩ := (rep_iff P).mp hx
  apply P.G.includeBar_injective
  rw [map_nsmul, ← hp, nsmul_divisionC, includeBar_jBar]

lemma eq_zero_of_rep (hx : P.Rep x 0 0) : x = 0 := by
  obtain ⟨p, rfl, hp, hu⟩ := hx
  let z : P.Lambda := ⟨(n : ℂ)⁻¹ • p.log, 0, by rw [hp]; simp⟩
  have hz : n • z = p := by
    refine AGp.Lambda.ext ?_ ?_
    · change n • (n : ℂ)⁻¹ • p.log = _
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
    · rw [hu]
      exact smul_zero _
  rw [← hz, residue_nsmul_self]

lemma Rep.unique (hx : P.Rep x a u) (hy : P.Rep y a u) : x = y :=
  sub_eq_zero.mp (eq_zero_of_rep (by simpa only [sub_self] using hx.sub hy))

lemma Rep.coord_eq (hx : P.Rep x a u) : P.coord n a u = x :=
  Rep.unique (Classical.epsilon_spec (p := fun y => P.Rep y a u) ⟨_, hx⟩) hx

lemma Rep.cast (hx : P.Rep x a u) {m : ℕ} (d : m ∣ n) :
    P.Rep (ZMod.castHom d (ZMod m) ∘ x) ((n / m) • a) u := by
  obtain ⟨p, rfl, hp, rfl⟩ := hx
  refine ⟨p, ?_, ?_, rfl⟩
  · ext
    simp [residue_apply]
  · rw [map_nsmul, ← hp, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hm : (m : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_zero_of_dvd_ne_zero (NeZero.ne n) d)
    have hc : (m : ℂ)⁻¹ = ((n / m : ℕ) : ℂ) * (n : ℂ)⁻¹ := by
      rw [Nat.cast_div d hm]
      field_simp
    rw [hc]

section
variable [PeakGeometry]

lemma rep_coord (h : n • a = P.jBar u) : P.Rep (P.coord n a u) a u := by
  obtain ⟨z, hz⟩ := P.geometry.exp_surj (P.G.includeBar a)
  let v : P.Lambda := ⟨n • z, u, by
    rw [map_nsmul, hz, ← map_nsmul, h, includeBar_jBar]⟩
  refine Classical.epsilon_spec (p := fun x => P.Rep x a u) ⟨_, v, rfl, ?_, rfl⟩
  change P.G.exp _ ((n : ℂ)⁻¹ • n • z) = _
  rw [← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)), hz]

lemma Rep.shift (hx : P.Rep x a u) (w : P.L) :
    P.Rep x (a + P.jBar w) (u + n • w) := by
  obtain ⟨z, hz⟩ :=
    AGp.Lambda.u_surjective P.G P.j (fiber K) P.geometry.exp_surj w
  change z.u = w at hz
  subst w
  suffices hp : P.Rep (0 : ι → ZMod n) (P.jBar z.u) (n • z.u) by
    simpa only [add_zero] using hx.add hp
  rw [rep_iff]
  exact ⟨n • z, residue_nsmul_self .., by simp, rfl⟩

lemma exists_division (v : P.Lambda) (n : ℕ) [NeZero n] :
    ∃ a : P.Points, P.G.includeBar a = P.divisionC n v :=
  P.geometry.division _ (P.jBar v.u) (n := n) (by simp)

variable [Finite ι]

lemma Rep.eq_iff (hx : P.Rep x a u) (hy : P.Rep y b v) :
    x = y ↔ ∃ w, b = a + P.jBar w ∧ v = u + n • w := by
  constructor
  · obtain ⟨p, rfl, hp, rfl⟩ := (rep_iff P).mp hx
    obtain ⟨q, rfl, hq, rfl⟩ := (rep_iff P).mp hy
    rw [residue_eq_iff]
    rintro ⟨z, rfl⟩
    refine ⟨z.u, P.G.includeBar_injective ?_, rfl⟩
    rw [← hq, map_add, map_nsmul, nsmul_divisionC, hp, map_add, includeBar_jBar]
  · rintro ⟨w, rfl, rfl⟩
    exact (hx.shift w).unique hy

lemma Rep.unique_of_u (hx : P.Rep x a u) (hy : P.Rep x b u) : a = b := by
  obtain ⟨w, rfl, hw⟩ := (hx.eq_iff hy).mp rfl
  have hz : n • w = 0 := add_left_cancel (hw.symm.trans (add_zero u).symm)
  obtain rfl : w = 0 := (smul_eq_zero.mp hz).resolve_left (NeZero.ne n)
  simp

/-! ## Grid -/

lemma Rep.unique_small (hx : P.Rep x a u) (hy : P.Rep x b v)
    (hu : P.smallTag n u) (hv : P.smallTag n v) : a = b ∧ u = v := by
  obtain ⟨w, -, hw⟩ := (hx.eq_iff hy).mp rfl
  have : u = v := by
    funext i
    calc u i
      _ = u i % n := (Int.emod_eq_of_lt (hu i).1 (hu i).2).symm
      _ = v i % n := by rw [hw]; simp [nsmul_eq_mul]
      _ = v i := Int.emod_eq_of_lt (hv i).1 (hv i).2
  rw [← this] at hy ⊢
  exact ⟨hx.unique_of_u hy, rfl⟩

lemma grid_spec (P : Peak K ι) (x : ι → ZMod n) :
    P.Rep x (P.grid x) (P.tag x) ∧ P.smallTag n (P.tag x) := by
  obtain ⟨a, ha⟩ := exists_division (P.box x) n
  let u := (P.box x).u
  have hx : P.Rep x a u := (rep_iff P).mpr ⟨P.box x, residue_box .., ha.symm, rfl⟩
  let w : P.L := fun i => -(u i / n)
  refine Classical.epsilon_spec (p := fun a : P.Points × P.L =>
    P.Rep x a.1 a.2 ∧ P.smallTag n a.2) ⟨(_, _), hx.shift w, ?_⟩
  have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  intro i
  have e : (u + n • w) i = u i % n := by
    simp [w, nsmul_eq_mul]
    exact (Int.emod_def ..).symm
  change 0 ≤ (u + n • w) i ∧ (u + n • w) i < n
  rw [e]
  exact ⟨Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩

lemma rep_grid (P : Peak K ι) (x : ι → ZMod n) : P.Rep x (P.grid x) (P.tag x) :=
  (P.grid_spec x).1

lemma smallTag_tag (P : Peak K ι) (x : ι → ZMod n) : P.smallTag n (P.tag x) :=
  (P.grid_spec x).2

lemma Rep.grid_tag (hx : P.Rep x a u) (hu : P.smallTag n u) :
    P.grid x = a ∧ P.tag x = u :=
  (P.rep_grid x).unique_small hx (P.smallTag_tag x) hu

lemma Rep.grid (hx : P.Rep x a u) (hu : P.smallTag n u) :
    P.grid x = a := (hx.grid_tag hu).1

lemma Rep.tag (hx : P.Rep x a u) (hu : P.smallTag n u) :
    P.tag x = u := (hx.grid_tag hu).2

@[simp] lemma coord_grid (P : Peak K ι) (x : ι → ZMod n) :
    P.coord n (P.grid x) (P.tag x) = x :=
  (P.rep_grid x).coord_eq

lemma grid_division (P : Peak K ι) (x : ι → ZMod n) :
    n • P.grid x = P.jBar (P.tag x) :=
  (P.rep_grid x).equation

/-- Coordinates on the grid. -/
def gridEquiv (P : Peak K ι) (n : ℕ) [NeZero n] :
    (ι → ZMod n) ≃ { au : P.Points × P.L //
      n • au.1 = P.jBar au.2 ∧ P.smallTag n au.2 } where
  toFun x := ⟨(P.grid x, P.tag x), P.grid_division x, P.smallTag_tag x⟩
  invFun au := P.coord n au.val.1 au.val.2
  left_inv := P.coord_grid
  right_inv au := by
    obtain ⟨h₁,h₂⟩ := (rep_coord au.property.1).grid_tag au.property.2
    exact Subtype.ext (Prod.ext h₁ h₂)

@[simp] lemma gridEquiv_val (P : Peak K ι) (x : ι → ZMod n) :
    (P.gridEquiv n x).val = (P.grid x, P.tag x) := rfl

lemma gridGeom_division (P : Peak K ι) (x : ι → ZMod n) :
    n • P.gridGeom x = P.jGeom (P.tag x) :=
  P.geomPt.injective (by rw [map_nsmul, geomPt_gridGeom, geomPt_jGeom, grid_division])

end

variable (P)

omit [NumberField K] in
lemma bC_symm_log [Finite ι] (x : P.Lambda) :
    P.bC.equivFun.symm (fun i => P.b.repr x i) = x.log := by
  cases nonempty_fintype ι
  rw [Basis.equivFun_symm_apply]
  simp only [bC_apply, Int.cast_smul_eq_zsmul]
  rw [show (∑ i, P.b.repr x i • (P.b i).log) = (∑ i, P.b.repr x i • P.b i).log by
    simp only [AGp.Lambda.log_sum, AGp.Lambda.log_zsmul],
    P.b.sum_repr]

omit [NumberField K] in
lemma bC_repr_log [Finite ι] (x : P.Lambda) (i : ι) :
    P.bC.repr x.log i = P.b.repr x i := by
  rw [← bC_symm_log]
  exact congrFun (P.bC.equivFun.apply_symm_apply _) i

omit [NumberField K] in
lemma log_injective [Finite ι] : Injective (fun x : P.Lambda => x.log) := by
  intro x y (h : x.log = y.log)
  apply P.b.repr.injective
  ext i
  apply_fun (fun z => P.bC.repr z i) at h
  rw [bC_repr_log, bC_repr_log] at h
  exact_mod_cast h

omit [NumberField K] in
lemma j_fiber_injective [Finite ι] :
    Injective ((P.G.ratMap (fiber K)).comp P.j) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  let x : P.Lambda := ⟨0, u, (map_zero _).trans hu.symm⟩
  have : x = 0 := P.log_injective rfl
  exact congrArg AGp.Lambda.u this

lemma jBar_injective [Finite ι] : Injective P.jBar := by
  intro u v h
  apply_fun P.G.includeBar at h
  rw [includeBar_jBar, includeBar_jBar] at h
  exact P.j_fiber_injective h

variable [PeakGeometry]

lemma grid_injective [Finite ι] : Injective (P.grid (n := n)) := by
  intro x y h
  have hu : P.tag x = P.tag y :=
    P.jBar_injective (by rw [← grid_division, ← grid_division, h])
  exact (P.rep_grid x).unique (by rw [h, hu]; exact P.rep_grid y)

lemma gridGeom_injective [Finite ι] : Injective (P.gridGeom (n := n)) :=
  P.geomPt.symm.injective.comp P.grid_injective

section
variable {P} [DecidableEq ι] [Fintype ι] {V : Vertex K ι}

lemma IsLambda.grid (h : P.IsLambda V) (σ : GK K) (x : ι → ZMod n) :
    P.grid ((V.galMod n σ).val *ᵥ x) = P.G.galPt σ (P.grid x) :=
  (h.gal σ (P.rep_grid x)).grid (P.smallTag_tag x)

lemma IsLambda.tag (h : P.IsLambda V) (σ : GK K) (x : ι → ZMod n) :
    P.tag ((V.galMod n σ).val *ᵥ x) = P.tag x :=
  (h.gal σ (P.rep_grid x)).tag (P.smallTag_tag x)

end

/-! ## The cube formula -/

section

lemma exists_adapted : ∃ b' : Basis ι ℤ P.Lambda, ( { P with b := b' } : Peak K ι).Adapted := by
  let := P.geometry.free
  exact AGp.Lambda.exists_adapted P.G (fiber K) P.j P.geometry.exp_surj P.b

variable [Finite ι] {P}

omit [PeakGeometry] [NumberField K] in
lemma smallTag_box (h : P.Adapted) (x : ι → ZMod n) :
    P.smallTag n (P.box x).u := by
  obtain ⟨e, he⟩ := h
  intro i
  rw [← he, repr_box]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

lemma Adapted.box_tag (h : P.Adapted) (x : ι → ZMod n) :
    (P.box x).u = P.tag x := by
  obtain ⟨a, ha⟩ := exists_division (P.box x) n
  have hx : P.Rep x a (P.box x).u :=
    (rep_iff P).mpr ⟨_, residue_box .., ha.symm, rfl⟩
  exact (hx.tag (smallTag_box h x)).symm

lemma Adapted.grid_box (h : P.Adapted) (x : ι → ZMod n) :
    P.G.includeBar (P.grid x) = P.divisionC n (P.box x) := by
  obtain ⟨a, ha⟩ := exists_division (P.box x) n
  have hx : P.Rep x a (P.box x).u :=
    (rep_iff P).mpr ⟨_, residue_box .., ha.symm, rfl⟩
  rw [hx.grid (smallTag_box h x), ha]

end

omit [PeakGeometry] in
lemma geomCart_extend_dGeom (i : ι) :
    P.geomCart.d geom_fiber (P.geom.extend (fiber qbar) (P.dGeom i)) = P.dC i := by
  rw [AGp.extend_sp, P.geomCart.d_lieMap geom_rat geom_fiber _ _ bar_complex,
    geomCart_dGeom, AGp.lieMap_extend, dC_apply]

omit [PeakGeometry] in
lemma geomCart_ratMap (a : P.geom.ratPt) :
    P.geomCart.pt geom_fiber (P.geom.ratMap (fiber qbar) a) =
      P.G.includeBar (P.geomPt a) := by
  rw [AGp.ratMap_sp]
  exact P.geomCart.pt_map geom_rat geom_fiber _ _ bar_complex _

variable [DecidableEq ι] [Fintype ι]

lemma geomCart_cube (z : ι → ℂ) :
    P.geomCart.pt geom_fiber (P.cube z) =
      P.G.exp (fiber K) (P.bC.equivFun.symm z) := by
  rw [cube_apply]
  have e (v : P.geom.Lie (fiber qbar)) :
      P.geomCart.pt geom_fiber (P.geom.exp _ v) =
        P.G.exp _ (P.geomCart.d geom_fiber v) :=
    P.geometry.geom_exp v
  refine (e _).trans (congrArg (P.G.exp _) ?_)
  have transport {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
      [Module ℂ N] (u : M ≃ₗ[ℂ] N) (d : Basis ι ℂ M) (b : Basis ι ℂ N)
      (h : ∀ i, u (d i) = b i) (w : ι → ℂ) :
      u (d.equivFun.symm w) = b.equivFun.symm w := by
    simp [h]
  refine (transport _ _ P.dC (fun i => ?_) _).trans ?_
  · rw [AGp.extendBasis_apply, geomCart_extend_dGeom]
  · rw [Ω_mulVec, LinearEquiv.symm_apply_apply]

lemma int_of_cube_eq_zero {z : ι → ℂ} (h : P.cube z = 0) :
    ∃ m : ι → ℤ, z = fun i => (m i : ℂ) := by
  let x : P.Lambda := ⟨P.bC.equivFun.symm z, 0, by rw [← geomCart_cube, h]; simp⟩
  exact ⟨_, P.bC.equivFun.symm.injective (P.bC_symm_log x).symm⟩

lemma cube_grid (h : P.Adapted) (x : ι → ZMod n) :
    P.cube (fun i => ((x i).val : ℂ) / n) =
      P.geom.ratMap (fiber qbar) (P.gridGeom x) := by
  apply (P.geomCart.pt geom_fiber).injective
  rw [geomCart_cube, geomCart_ratMap, geomPt_gridGeom, h.grid_box]
  have e : (fun i => ((x i).val : ℂ) / n) =
      (n : ℂ)⁻¹ • (fun i => (P.b.repr (P.box x) i : ℂ)) := by
    ext i
    simp [div_eq_inv_mul]
  rw [e, map_smul, bC_symm_log]
  rfl

lemma cube_int (x : P.Lambda) :
    P.cube (fun i => P.b.repr x i) =
      P.geom.ratMap (fiber qbar) (P.jGeom x.u) := by
  apply (P.geomCart.pt geom_fiber).injective
  rw [geomCart_cube, geomCart_ratMap, geomPt_jGeom, includeBar_jBar,
    bC_symm_log, AGp.Lambda.exp_log]

end Peak
end OAI.NumberTheory.Transcendence.Exponential
