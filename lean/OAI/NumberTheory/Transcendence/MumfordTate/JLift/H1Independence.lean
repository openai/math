module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.H1Jets
public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.FFCompleted

import OAI.NumberTheory.Transcendence.MumfordTate.JLift.PmtFrame
import Mathlib.LinearAlgebra.Matrix.Rank
import OAI.NumberTheory.Transcendence.Deep.Fontaine.Invariants

/-!
# Independence for the positive slope argument

Using completed unramified frames:

* each active jet's invariants permit at least a column over the fixed field;
* in nonzero degree, cycle invariants vanish;
* in degree h, a Kummer term coboundary is zero.

For cycle invariants, each entry at each leg is integral over completed
unramified constants (by the frame and de Rham invariant theorem). Thus
unit if nonzero, impossible everywhere by pivot.

For Kummer the argument uses a log period not rational over crystalline
periods. Even after subtracting fractions it cannot become
invariant in the sense that there's no crystalline fraction z with
log − z invariant: sum over cosets to reduce to the full group.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF.H1

open Arith.Local Deep Matrix Model

variable {p : ℕ} [Fact p.Prime] {M : Model p} {h : ℕ}

variable {w : Type} [Fintype w] [DecidableEq w]
variable {G : Subgroup (GQp p)} {d : ℤ}

variable (G) in
abbrev K := IntermediateField.fixedField G

lemma K_fixing (hG : IsOpen (G : Set (GQp p))) : (K G).fixingSubgroup = G :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨G, G.isClosed_of_isOpen hG⟩

lemma K_finite (hG : IsOpen (G : Set (GQp p))) : FiniteDimensional ℚ_[p] (K G) :=
  (InfiniteGalois.isOpen_iff_finite _).mp (by rw [K_fixing hG]; exact hG)

lemma K_dim (hG : IsOpen (G : Set (GQp p))) : Module.finrank ℚ_[p] (K G) = G.index := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, K_fixing hG]

namespace Rep

variable (W : Rep M h G w)

local notation "F" => completedUnram p

variable (M) in
def completed (i : ZMod h) : M.E h →ₐ[ℚ_[p]] F :=
  (IsScalarTower.toAlgHom ..).comp (M.emb i)

lemma completed_incl (i : ZMod h) (x) :
    M.ofCompleted (completed M i x) = M.incl h x i := M.ofCompleted_unram _

def matF (i : ZMod h) : G →* Matrix w w F :=
  (completed M i).mapMatrix.toMonoidHom.comp W.mat

lemma matF_eq (i g) : W.matF i g = (W.mat g).map (completed M i) := rfl

/-- A completed-unramified frame, assembled as a matrix over the
ambient cycle ring (not required to satisfy any cycle condition). -/
structure Frame where
  Y : (Matrix w w (M.C h))ˣ
  eqn (g : G) :
    (W.mat g).map (M.incl h) * Y.val.map (galC M h g.val) = Y.val
  entry (i j k) : Y.val j k i ∈ M.ofCompleted.range
  inv (i j k) : Y⁻¹.val j k i ∈ M.ofCompleted.range

private lemma leg (hu : W.Unram) (i : ZMod h) :
    ∃ U : (Matrix w w F)ˣ, ∀ g : G, W.matF i g * (g.val • U.val) = U.val := by
  have c : Continuous (completed M i) :=
    (algebraMap_isometry (unram p) F).continuous.comp (M.isometry_emb i).continuous
  have cm : Continuous (W.matF i) := W.cont.matrix_map c
  have hur (g : G) (hg : g.val ∈ inertia p) : W.matF i g = 1 :=
    (congrArg (completed M i).mapMatrix (hu _ hg)).trans (map_one _)
  have fixed (g : G) (x) : g.val • completed M i x = completed M i x := by
    apply M.ofCompleted_isometry.injective
    rw [M.ofCompleted_act, completed_incl]
    exact congrFun (W.fixes g _) i
  obtain ⟨U, un, spec⟩ := Pmt.unram_frame ⟨G, W.isOpen⟩ (W.matF i) cm hur
    (fun _ g _ _ => fixed g _)
  exact ⟨un.unit, spec⟩

lemma frame (hu : W.Unram) : Nonempty (Frame W) := by
  choose U eq using W.leg hu
  let f (V : ZMod h → Matrix w w F) : Matrix w w (M.C h) :=
    of (fun j k i => M.ofCompleted (V i j k))
  let e (i : ZMod h) : M.C h →ₐ[ℚ_[p]] M.A := Pi.evalAlgHom _ _ i
  have ext {x y : Matrix w w (M.C h)}
      (he : ∀ i, (e i).mapMatrix x = (e i).mapMatrix y) : x = y :=
    Matrix.ext fun j k => funext fun i => congrArg (fun A => A j k) (he i)
  have inv (V V' : ZMod h → Matrix w w F) (hi : ∀ i, V i * V' i = 1) :
      f V * f V' = 1 := by
    refine ext (fun i => ?_)
    rw [map_mul, map_one]
    change M.ofCompleted.mapMatrix (V i) * M.ofCompleted.mapMatrix (V' i) = _
    rw [← map_mul, hi, map_one]
  let Y : (Matrix w w (M.C h))ˣ := {
    val := f (fun i => (U i).val)
    inv := f (fun i => (U i)⁻¹.val)
    val_inv := inv _ _ (fun i => (U i).mul_inv)
    inv_val := inv _ _ (fun i => (U i).inv_mul) }
  refine ⟨Y, fun g => ext (fun i => ?_), fun _ _ _ => ⟨_,rfl⟩, fun _ _ _ => ⟨_,rfl⟩⟩

  have w : (e i).mapMatrix ((W.mat g).map (M.incl h)) =
      M.ofCompleted.mapMatrix (W.matF i g) :=
    Matrix.ext fun j k => (completed_incl i (W.mat g j k)).symm
  have y : (e i).mapMatrix (Y.val.map (galC M h g.val)) =
      M.ofCompleted.mapMatrix (g.val • (U i).val) :=
    Matrix.ext fun j k => (M.ofCompleted_act _ ((U i).val j k)).symm
  rw [map_mul, w, y, ← map_mul, eq]
  rfl

namespace Frame
variable {W} (A : Frame W)

/-- Express in frame coordinates. -/
def coord : (w → M.C h) →ₗ[ℚ_[p]] (w → M.C h) :=
  A.Y⁻¹.val.mulVecLin.restrictScalars _

lemma coord_apply (x) : A.coord x = A.Y⁻¹.val *ᵥ x := rfl

lemma coord_scale (a : M.C h) (x) : A.coord (a • x) = a • A.coord x :=
  mulVec_smul ..

lemma from_coord (x) : A.Y.val *ᵥ A.coord x = x := by
  rw [coord_apply, mulVec_mulVec, A.Y.mul_inv, one_mulVec]

lemma coord_act (g x) : A.coord (W.act g x) = g.val • A.coord x := by
  apply mulVec_injective_of_isUnit A.Y.isUnit
  rw [from_coord]
  change (W.mat g).map (M.incl h) *ᵥ vec (galC M h g.val) x = _
  conv_lhs => rw [← A.from_coord x, vec_mul, mulVec_mulVec, A.eqn]
  rfl

variable (G) in
private def constJ (n : ℕ) : K G →ₐ[ℚ_[p]] Jet p n :=
  (BPos.proj n).comp ((IsScalarTower.toAlgHom ..).comp (K G).val)

private lemma constJ_fixed (n : ℕ) (g : G) (a : K G) :
    BT.act g.val (constJ G n a) = constJ G n a := by
  change BT.act g.val (BPos.proj n (algebraMap (Qpbar p) _ a.val)) = _
  rw [← Jet.proj_act, BDPlus.act_alg,
    (IntermediateField.mem_fixedField_iff ..).mp a.prop _ g.prop]
  rfl

end Frame

open _root_.OAI.NumberTheory.Transcendence.FF.H1.Rep.Frame in
/-- A copy of the fixed field column in every active jet. -/
lemma jet_inv (hu : W.Unram) (i : ZMod h) (n : ℕ) :
    ∃ f : (w → K G) →ₗ[ℚ_[p]] (w → Jet p n),
      (0 < n → Function.Injective f) ∧ (∀ g x, W.actJ i n g (f x) = f x) := by
  obtain ⟨A⟩ := W.frame hu
  let Y := (jet M i n).mapMatrix A.Y.val
  let f := vec (w:=w) (constJ G n)
  refine ⟨(Y.mulVecLin.restrictScalars _).comp f, fun hn => ?_, fun g x => ?_⟩
  · have u : IsUnit Y := A.Y.isUnit.map (jet M i n).mapMatrix
    have := Jet.nontrivial p hn
    exact (mulVec_injective_of_isUnit u).comp (vec_injective _ (constJ G n).injective)
  let σ := (BT.act (L := n) g.val).toAlgHom
  have hx : vec σ (f x) = f x := funext fun j => constJ_fixed n g (x j)
  have y : Y.map σ = (jet M i n).mapMatrix (A.Y.val.map (galC M h g.val)) :=
    Matrix.ext fun j k => (jet_act _ _ _ _ (A.Y.val j k)).symm
  change (jet M i n).mapMatrix ((W.mat g).map (M.incl h)) *ᵥ
    vec σ (Y *ᵥ f x) = Y *ᵥ f x
  rw [vec_mul, hx, mulVec_mulVec, y, ← map_mul, A.eqn]

end Rep

/-! ## Cycle invariants -/

private lemma nonzero_all [NeZero h] (x : M.C h) (hx : M.Homogeneous d x) (hne : x ≠ 0)
    (i) : x i ≠ 0 := by
  intro hi
  have hn (n : ℕ) : x (i+n) = 0 := by
    induction n with
    | zero => simpa
    | succ n ih =>
      have eq := hx (i+n)
      rw [ih, map_zero, eq_comm, mul_eq_zero] at eq
      have hp : (p : M.L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      rw [Nat.cast_succ, ← add_assoc]
      exact (map_eq_zero_iff _ M.lo_injective).mp (eq.resolve_left (zpow_ne_zero _ hp))
  apply hne
  exact funext fun j => by simpa using hn (j-i).val

private lemma unit_contradiction [NeZero h] (x : M.C h) (hx : M.Homogeneous d x) (hd : d ≠ 0)
    (hu : ∀ i, x i ≠ 0 → IsUnit (x i)) : x = 0 := by
  by_contra hne
  have ne := nonzero_all x hx hne
  let a i := M.pivot (M.lo (x i))
  have e (i) : (if i+1=0 then d else 0) = a i - a (i+1) := by
    have hp : (p : M.L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    unfold a
    rw [(M.unit_iff (ne i)).mp (hu i (ne i)), hx i, M.pivot_mul (zpow_ne_zero _ hp)
      ((map_ne_zero_iff _ M.lo_injective).mpr (ne _)), M.pivot_p_zpow, add_sub_cancel_right]

  have shift : ∑ i, a (i+1) = ∑ i, a i := Equiv.sum_comp (Equiv.addRight 1) a
  apply hd
  rw [← Period.wrap_sum h d, Finset.sum_congr rfl (fun i _ => e i),
    Finset.sum_sub_distrib, shift, sub_self]

private lemma integral_fixed (hG : IsOpen (G : Set (GQp p))) (x : M.A)
    (hx : ∀ g : G, g.val • x = x) : IsIntegral ℚ_[p] x := by
  rw [← isIntegral_algHom_iff M.toBD M.toBD_injective]
  have := K_finite hG
  have hfix (g) (hg : g ∈ (K G).fixingSubgroup) : BD.act g (M.toBD x) = M.toBD x := by
    rw [K_fixing hG] at hg
    exact (M.toBD_act g x).symm.trans (congrArg M.toBD (hx ⟨g,hg⟩))
  obtain ⟨a, ha⟩ := BD.mem_of_fixed (K G) _ hfix
  rw [← ha]
  exact (Algebra.IsIntegral.isIntegral a.val).map (IsScalarTower.toAlgHom ℚ_[p] _ _)

/-- Nonzero-degree cycles have no G-invariants. -/
lemma Rep.vanish [NeZero h] (W : Rep M h G w) (hu : W.Unram)
    (x) (hx : Sect d x) (hd : d ≠ 0) (hfix : ∀ g, W.act g x = x) : x = 0 := by
  obtain ⟨A⟩ := W.frame hu
  have hcoord (k i) : IsIntegral ℚ_[p] (A.coord x k i) := by
    apply integral_fixed W.isOpen
    intro g
    have eq := A.coord_act g x
    rw [hfix] at eq
    exact congrFun (congrFun eq.symm k) i
  let : Algebra (completedUnram p) M.A := M.ofCompleted.toAlgebra
  have : IsScalarTower ℚ_[p] (completedUnram p) M.A :=
    IsScalarTower.of_algebraMap_eq (fun _ => (M.ofCompleted.commutes _).symm)

  have hint (j i) : IsIntegral (completedUnram p) (x j i) := by
    rw [← A.from_coord x]
    change IsIntegral _ ((∑ k, A.Y.val j k * A.coord x k) i)
    rw [Finset.sum_apply]
    apply IsIntegral.sum
    intro k _
    apply IsIntegral.mul _ (hcoord k i).tower_top
    obtain ⟨a, ha⟩ := A.entry i j k
    rw [← ha]
    exact isIntegral_algebraMap
  exact funext fun j => unit_contradiction _ (hx j) hd (fun i => (hint j i).isUnit)

/-! ## Detecting Kummer -/

variable (p) in
/-- The log increment law, with t-normalized coefficients. -/
structure Log where
  κ : GQp p → ℚ_[p]
  ℓ : BD p
  cont : Continuous κ
  transform (g) : BD.act g ℓ = ℓ + κ g • BD.t (eps p)
  outside : ℓ ∉ IntermediateField.adjoin ℚ_[p] (BC p : Set (BD p))

namespace Log

variable (l : Log p)

lemma cocycle (g k) :
    l.κ (g*k) = l.κ g + l.κ k * ((cyc p g).val : ℚ_[p]) := by
  have eq := BD.act_mul g k l.ℓ
  have smul (a : ℚ_[p]) (x : BD p) : BD.act g (a • x) = a • BD.act g x :=
    by rw [Algebra.smul_def, Algebra.smul_def, map_mul, AlgEquiv.commutes]
  rw [l.transform, l.transform k, map_add, smul, l.transform, BD.act_t_qp,
    ← Algebra.smul_def, smul_smul, add_assoc, add_right_inj, ← add_smul] at eq
  exact smul_left_injective ℚ_[p] (BD.t_ne _) eq

local notation "Frac" => IntermediateField.adjoin ℚ_[p] (BC p : Set (BD p))

private lemma subset {x} (hx : x ∈ BC p) : x ∈ Frac :=
  IntermediateField.subset_adjoin _ _ hx

private lemma act_frac (g) {x} (hx : x ∈ Frac) : BD.act g x ∈ Frac := by
  have le : Frac ≤ (Frac).comap (BD.act g).toAlgHom := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    suffices BD.act g (⟨y, hy⟩ : BC p) ∈ Frac from this
    rw [← BC.coe_act]
    exact subset (BC.act g _).prop
  exact le hx

private lemma obstruction (hG : IsOpen (G : Set (GQp p))) (y : BD p)
    (hy : y ∈ Frac) (he : ∀ g : G, BD.act g.val y = y + l.κ g • BD.t (eps p)) :
    False := by
  let x := l.ℓ - y
  have hx (g : G) : BD.act g.val x = x := by
    unfold x
    rw [map_sub, l.transform, he, add_sub_add_right_eq_sub]
  let f : GQp p ⧸ G → BD p := Quotient.lift (fun g => BD.act g x) (by
    intro g k h
    rw [← mul_inv_cancel_left g k, BD.act_mul]
    exact congrArg _ (hx ⟨_, QuotientGroup.leftRel_apply.mp h⟩).symm)

  have eq (g : GQp p) (s : GQp p ⧸ G) : BD.act g (f s) = f (g • s) := by
    induction s using Quotient.inductionOn with
    | _ k => exact (BD.act_mul g k x).symm
  have := G.quotient_finite_of_isOpen hG
  let := Fintype.ofFinite (GQp p ⧸ G)
  obtain ⟨c, hc⟩ := BD.mem_qp_of_fixed (∑ s, f s) (fun g => by
    rw [map_sum]
    simp_rw [eq]
    exact Equiv.sum_comp (MulAction.toPerm g) f)
  have hf (s) : l.ℓ - f s ∈ Frac := by
    induction s using Quotient.inductionOn with
    | _ g =>
      change l.ℓ - BD.act g (l.ℓ - y) ∈ _
      rw [map_sub, l.transform, add_sub_assoc, sub_add_cancel_left, neg_sub]
      refine (Frac).sub_mem (act_frac g hy) ?_
      rw [← BC.coe_t]
      exact subset ((BC p).smul_mem (BC.t _).prop _)

  have hs : ∑ s, (l.ℓ - f s) ∈ Frac := (Frac).sum_mem (fun s _ => hf s)
  rw [Finset.sum_sub_distrib, ← hc, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hs
  have hn := Nat.cast_ne_zero (R := BD p) |>.mpr (Fintype.card_ne_zero (α := GQp p ⧸ G))
  apply l.outside
  have h := (Frac).div_mem ((Frac).add_mem hs ((Frac).algebraMap_mem c))
    ((Frac).natCast_mem (Fintype.card (GQp p ⧸ G)))
  rwa [sub_add_cancel, mul_div_cancel_left₀ _ hn] at h

/-- No nonzero invariant scalar can turn the Kummer term into a
coboundary in crystalline entries. -/
lemma detect (hG : IsOpen (G : Set (GQp p))) (x v : BD p)
    (hx : x ∈ BC p) (hv : v ∈ BC p)
    (hf : ∀ g : G, BD.act g.val v = v)
    (he : ∀ g : G, BD.act g.val x - x = l.κ g • (BD.t (eps p) * v)) :
    v = 0 := by
  by_contra hn
  refine l.obstruction hG (x/v) ((Frac).div_mem (subset hx) (subset hv)) (fun g => ?_)
  rw [map_div₀, hf, ← sub_eq_iff_eq_add', ← sub_div, he, smul_div_assoc,
    mul_div_cancel_right₀ _ hn]

end Log

namespace Rep

variable (W : Rep M h G w) (l : Log p) [NeZero h]

omit [NeZero h] in
/-- Constant embedding intertwining W (as opposed to period
embedding intertwining its twist). -/
lemma act_incl (g x) :
    W.act g (vec (M.incl h) x) = vec (M.incl h) (W.op g x) := by
  have hv : g.val • vec (M.incl h) x = vec (M.incl h) x :=
    funext fun _ => W.fixes g _
  rw [act_apply, hv, op_apply, vec_mul]

variable {W} in
private lemma Frame.coord_mem (A : Frame W) {x} (hx : Sect d x) (j i) :
    M.toBD (A.coord x j i) ∈ BC p := by
  change M.toBD ((∑ k, A.Y⁻¹.val j k * x k) i) ∈ _
  rw [Finset.sum_apply, map_sum]
  refine (BC p).sum_mem (fun k _ => ?_)
  obtain ⟨a, ha⟩ := A.inv i j k
  change M.ofCompleted a = _ at ha
  rw [Pi.mul_apply, map_mul, ← ha, M.toBD_ofCompleted]
  exact (BC p).mul_mem (BC.ofCompleted p a).prop ((hx k).toBD_mem i)

lemma detect (hu : W.Unram) (x) (hx : Sect d x) (v) (hv : v ∈ W.fixed)
    (he : ∀ g, W.act g x - x = l.κ g.val • (Period.T M h).V v) :
    v = 0 := by
  obtain ⟨A⟩ := W.frame hu
  let u := vec (M.incl h) v
  have hs : Sect 0 u := fun _ => M.incl_homogeneous _
  have hfix (g : G) : g.val • A.coord u = A.coord u := by
    rw [← A.coord_act]
    unfold u
    rw [W.act_incl, hv g]
  have eq (g : G) :
      g.val • A.coord x - A.coord x = l.κ g.val • (M.tCycle h • A.coord u) := by
    rw [← A.coord_act, ← map_sub, he, map_smul, Period.V_eq, A.coord_scale]
    rfl

  have hz (j) : A.coord u j 0 = 0 := by
    apply M.toBD_injective
    rw [map_zero]
    refine l.detect W.isOpen _ _ (A.coord_mem hx j 0) (A.coord_mem hs j 0)
      (fun g => ?_) (fun g => ?_)
    · rw [← M.toBD_act]
      exact congrArg _ (congrFun (congrFun (hfix g) j) 0)
    · rw [← M.toBD_act, ← map_sub]
      have e : g.val • A.coord x j 0 - A.coord x j 0 =
          l.κ g.val • (M.tCycle h 0 * A.coord u j 0) :=
        congrFun (congrFun (eq g) j) 0
      rw [e, map_smul, map_mul, tCycle, ZMod.val_zero, pow_zero, one_mul, M.toBD_t]
  funext j
  have hj : u j 0 = 0 := by
    rw [← A.from_coord u]
    change (∑ k, A.Y.val j k * A.coord u k) 0 = 0
    simp [Finset.sum_apply, hz]
  change M.incl h (v j) 0 = 0 at hj
  simpa only [Pi.zero_apply, incl_apply, map_eq_zero] using hj

end Rep

/-! ## Frobenius and invariant dimensions -/

private lemma period_subgroup {A : Type} [Group A] (H : Subgroup A) (x : A) :
    ∃ d : ℕ, ∀ n : ℕ, x ^ n ∈ H ↔ d ∣ n := by
  refine ⟨Function.minimalPeriod (fun y => x • y) ((1:A) : A ⧸ H), fun n => ?_⟩
  rw [← MulAction.pow_smul_eq_iff_minimalPeriod_dvd, eq_comm]
  change _ ↔ ((1:A) : A ⧸ H) = (↑(x^n * 1) : A ⧸ H)
  rw [QuotientGroup.eq, inv_one, mul_one, one_mul]

private lemma power_dense (hG : IsOpen (G : Set (GQp p))) :
    ∃ g : G, Dense {x : G | ∃ m : ℕ, ((g^m)⁻¹ * x).val ∈ inertia p} := by
  obtain ⟨u, hu⟩ := exists_geoFrob p
  let f := residueAction p
  have one {x} : x ∈ inertia p ↔ f x = 1 := by rw [← ker_residueAction]; rfl
  obtain ⟨d, hd⟩ := period_subgroup (G.map f) (f u)
  obtain ⟨b, hb, he⟩ := (hd d).mpr dvd_rfl
  refine ⟨⟨b,hb⟩, ((unram_factor_dense hu).preimage hG.isOpenMap_subtype_val).mono ?_⟩
  rintro x ⟨n, i, hi, hxi⟩
  have hx : f x.val = f u ^ n := by rw [← hxi, map_mul, map_pow, one.mp hi, mul_one]

  obtain ⟨m,rfl⟩ := (hd n).mp ⟨_, x.prop, hx⟩
  refine ⟨m, one.mpr ?_⟩
  change f ((b ^ m)⁻¹ * x.val) = 1
  rw [map_mul, map_inv, map_pow, he, hx, pow_mul, inv_mul_cancel]

namespace Rep
variable (W : Rep M h G w)

private lemma fixed_single (hu : W.Unram) (g)
    (hg : Dense {x : G | ∃ m : ℕ, ((g^m)⁻¹ * x).val ∈ inertia p})
    (x) : x ∈ W.fixed ↔ W.mat g *ᵥ x = x := by
  rw [mem_fixed, ← op_apply]
  refine ⟨fun h => h g, fun e k => closure_minimal (t := {k | W.op k x = x}) ?_ ?closed (hg k)⟩
  case closed =>
    have hc : Continuous (fun k => W.op k x) := W.cont.matrix_mulVec continuous_const
    exact isClosed_eq hc continuous_const
  rintro k ⟨m, hm⟩
  change W.op k x = x
  have hi : W.op ((g^m)⁻¹ * k) x = x := by rw [op_apply, hu _ hm, one_mulVec]
  rw [← mul_inv_cancel_left (g^m) k, op_mul, hi]
  clear hi hm
  induction m with
  | zero => rw [pow_zero, op_one]
  | succ m ih => rw [pow_succ, op_mul, e, ih]

private lemma inv_iff (g x) : W.mat g *ᵥ x = x ↔ W.mat g⁻¹ *ᵥ x = x := by
  rw [← op_apply, ← op_apply]
  constructor <;> intro e
  · conv_lhs => rw [← e, ← op_mul, inv_mul_cancel, op_one]
  · conv_lhs => rw [← e, ← op_mul, mul_inv_cancel, op_one]

open Module in
private lemma fixed_dim (D : Matrix w w (M.E h))
    (hD : ∀ x, x ∈ W.fixed ↔ D *ᵥ x = x) :
    finrank ℚ_[p] W.fixed =
      finrank ℚ_[p] (M.E h) * (Fintype.card w - (D-1).rank) := by
  let f := (D-1).mulVecLin
  have ker : W.fixed = f.ker.restrictScalars ℚ_[p] := by
    refine Submodule.ext (fun x => (hD x).trans ?_)
    change _ ↔ (D-1) *ᵥ x = 0
    rw [sub_mulVec, one_mulVec, sub_eq_zero]
  rw [ker]
  change finrank ℚ_[p] f.ker = _
  rw [← Module.finrank_mul_finrank _ (M.E h)]
  congr 1
  have eq := f.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card] at eq
  change (D-1).rank + _ = _ at eq
  rw [← eq, Nat.add_sub_cancel_left]

lemma dual_fixed (hu : W.Unram) :
    Module.finrank ℚ_[p] W.dual.fixed = Module.finrank ℚ_[p] W.fixed := by
  obtain ⟨g, hg⟩ := power_dense W.isOpen
  rw [W.dual.fixed_dim _ (W.dual.fixed_single hu.dual g hg),
    W.fixed_dim _ (fun x => (W.fixed_single hu g hg x).trans (W.inv_iff g x)),
    dual_mat]
  conv_lhs => rw [← transpose_one, ← transpose_sub, rank_transpose]

variable [NeZero h]

private lemma plus_fixed (S : Period M h d) (hd : d ≠ 0) (hu : W.Unram) :
    (W.plus S).fixed = ⊥ := by
  refine le_bot_iff.mp (fun x hx => ?_)
  change x = 0
  apply S.V_injective
  rw [map_zero]
  exact W.vanish hu _ (S.V_sect _) hd (fun g => by rw [W.period_equiv, hx g])

private lemma plus_unram_of_dual (S : Period M h d) (hu : W.Unram)
    (hne : (W.plus S).dual.fixed ≠ ⊥) :
    (W.plus S).Unram := by
  obtain ⟨x, hx, nx⟩ := (Submodule.exists_mem_ne_zero_of_ne_bot hne)
  intro g hg
  have eq := hx g⁻¹
  rw [op_apply, dual_mat, inv_inv, plus_mat, hu g hg, transpose_smul, transpose_one,
    smul_mulVec, one_mulVec] at eq
  have he : S.alpha g.val = 1 := smul_left_injective _ nx (eq.trans (one_smul _ _).symm)
  rw [plus_mat, hu g hg, he, one_smul]

lemma dual_plus_dim (S : Period M h d) (hd : d ≠ 0) (hu : W.Unram) :
    Module.finrank ℚ_[p] (W.plus S).dual.fixed = 0 := by
  by_cases h : (W.plus S).dual.fixed = ⊥
  · rw [h, finrank_bot]
  · rw [(W.plus S).dual_fixed (W.plus_unram_of_dual S hu h),
      W.plus_fixed S hd hu, finrank_bot]

end Rep
end OAI.NumberTheory.Transcendence.FF.H1
