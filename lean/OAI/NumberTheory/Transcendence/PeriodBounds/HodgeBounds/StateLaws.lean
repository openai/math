module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArithmeticLayout
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.ProductStates

/-!
# State layout laws

Packing together the blocks, for *Arithmetic estimates* §H/§K archimedean experiments.

Building on Schanuel.Circuit.Bundle and PeriodBounds.LimitStates.ProductStates; in particular
compare their bundle-label identity proofs, and the formula
`Arena.displacement_packPi_sq` similar to how we compare packed shears.
Also includes a modified lemma from Schanuel.Microstates.Convexity.
See project credits; earlier notices apply here too.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArithmeticLayout

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Arena

variable [Digit] {ι : Type} {Tag : ι → Type} {X Y C : Type}
    [∀ i, AddCommGroup (Tag i)] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup C]
    {A : Arena}
    (e : ArithmeticLayout Tag X Y C)

section
variable [Finite ι]

/-- Block states packed on the main register with an extra (normally cold) state. -/
def body (x : ∀ i, A (Tag i)) (c : A C) : A X :=
  run e.full.symm.toEquiv (packPi x ⊠ c)

/-- Block states packed on the external register. -/
def echo (x : ∀ i, A (Tag i)) : A Y :=
  run e.unpack.symm.toEquiv (packPi x)

lemma body_anchor [∀ i, Alphabet (Tag i)] [Alphabet C] [Alphabet X] (t : ℝ) :
    e.body (fun i => A.anchor (Tag i) t) (A.anchor C t) = A.anchor X t := by
  rw [body, ← A.anchor_pi, ← A.anchor_prod, A.run_anchor]

lemma echo_anchor [∀ i, Alphabet (Tag i)] [Alphabet Y] (t : ℝ) :
    e.echo (fun i => A.anchor (Tag i) t) = A.anchor Y t := by
  rw [echo, ← A.anchor_pi, A.run_anchor]

lemma shift_body (x : ∀ i, A (Tag i)) (c : A C) (t : ℝ) :
    A.shift (e.body x c) t = e.body (fun i => A.shift (x i) t) (A.shift c t) := by
  rw [body, ← run_shift, shift_pack, shift_packPi, body]

lemma shift_echo (x : ∀ i, A (Tag i)) (t : ℝ) :
    A.shift (e.echo x) t = e.echo (fun i => A.shift (x i) t) := by
  rw [echo, ← run_shift, shift_packPi, echo]

lemma caps_body [Facts] {l u : ℝ} {x : ∀ i, A (Tag i)} {c : A C}
    (hx : ∀ i, Caps l u (x i)) (hc : Caps l u c) :
    Caps l u (e.body x c) :=
  ((Caps.packPi hc.1 hx).pack hc).run _

lemma caps_echo [Facts] {l u : ℝ} {x : ∀ i, A (Tag i)}
    (hle : l ≤ u) (hx : ∀ i, Caps l u (x i)) : Caps l u (e.echo x) :=
  (Caps.packPi hle hx).run _

end

lemma sq_body [Fintype ι] (x y : ∀ i, A (Tag i)) (c d : A C) :
    dist (e.body x c) (e.body y d) ^ 2 =
      (∑ i, dist (x i) (y i) ^ 2) + dist c d ^ 2 := by
  rw [body, body, dist_run, sq_pack, sq_packPi]

lemma sq_echo [Fintype ι] (x y : ∀ i, A (Tag i)) :
    dist (e.echo x) (e.echo y) ^ 2 = ∑ i, dist (x i) (y i) ^ 2 := by
  rw [echo, echo, dist_run, sq_packPi]

section
open BundleLabels

variable {D : Type} [AddCommGroup D]

@[simp] lemma solo_body (x : Unit → A D) (c : A Unit) : (solo D).body x c = x () := by
  apply label_injective
  rw [body, label_run, label_pack, label_packPi, Fintype.prod_unique,
    Subsingleton.elim c (vac (X := A.S)), label_vac, mul_one]
  rfl

@[simp] lemma solo_echo (x : Unit → A D) : (solo D).echo x = x () := by
  apply label_injective
  rw [echo, label_run, label_packPi, Fintype.prod_unique]
  rfl
end

variable [Finite ι]

lemma run_perm_body (x : ∀ i, A (Tag i)) (c : A C) (p : Lists Tag C) :
    run (e.perm p) (e.body x c) =
      e.body (fun i => run (p.1 i) (x i)) (run p.2 c) := by
  have h : GateSystem.seq e.full.symm.toEquiv (e.perm p) =
      GateSystem.seq (GateSystem.par (R := Type) (Equiv.piCongrRight p.1) p.2)
        e.full.symm.toEquiv := by
    apply Equiv.ext
    intro z
    exact e.full.injective (by
      change e.full (e.perm p (e.full.symm z)) = e.full (e.full.symm _)
      rw [full_perm, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]; rfl)
  rw [body, body, ← run_seq, h, run_seq, run_par, packPi_run]

lemma run_permAt_body [DecidableEq ι] (x : ∀ i, A (Tag i)) (c : A C)
    (i : ι) (p : Equiv.Perm (Tag i)) :
    run (e.permAt i p) (e.body x c) =
      e.body (Function.update x i (run p (x i))) c := by
  rw [permAt_eq, run_perm_body]
  refine congrArg₂ _ (funext fun j => ?_) (run_id c)
  dsimp only
  by_cases h : j = i
  · subst j; rw [Pi.mulSingle_eq_same, Function.update_self]
  rw [Pi.mulSingle_eq_of_ne h, Function.update_of_ne h]
  exact run_id _

lemma run_permAt_body_of_eq [DecidableEq ι] {x y : ∀ i, A (Tag i)} (c : A C)
    {i : ι} {p : Equiv.Perm (Tag i)} (hi : run p (x i) = y i)
    (h : ∀ j ≠ i, x j = y j) : run (e.permAt i p) (e.body x c) = e.body y c := by
  rw [run_permAt_body]
  refine congrArg (e.body · c) (funext fun j => ?_)
  by_cases hji : j = i
  · subst j; rw [Function.update_self, hi]
  rw [Function.update_of_ne hji, h j hji]

-- Modified port of Schanuel.Microstates.Convexity.
lemma wMap_a_side {a b : Type} (z : A b) : WMap (fun x : A a => x ⊠ z) where
  continuous := (isometry_pack_right _).continuous
  map u v h := by
    simpa only [wCenter_const] using PreservesInterpolation.wMap_pack.map u (ContinuousMap.const _ z) v h

lemma slot [DecidableEq ι] (x : ∀ i, A (Tag i)) (c : A C) (i : ι) :
    Isometry (fun z => e.body (Function.update x i z) c) ∧
    WMap (fun z => e.body (Function.update x i z) c) := by
  let b := packPi (fun j : {j // j ≠ i} => x j)
  have s : ∀ z, packPi (Function.update x i z) =
      run (Equiv.piSplitAt i Tag).symm (z ⊠ b) := by
    intro z
    rw [packPi_splitAt _ i, Function.update_self]
    rw [show (fun j : {j // j ≠ i} => Function.update x i z j) =
      (fun j : {j // j ≠ i} => x j) from funext fun j => Function.update_of_ne j.prop ..]
  simp only [body, s]
  exact ⟨(isometry_run _).comp ((isometry_pack_right _).comp
      ((isometry_run _).comp (isometry_pack_right _))),
    (PreservesInterpolation.wMap_run _).comp ((wMap_a_side _).comp ((PreservesInterpolation.wMap_run _).comp (wMap_a_side _)))⟩

section Diagonal
open BundleLabels

/-- MeshGluing main and external labels together per block. -/
def retune : X × Y ≃ (∀ i, Tag i × Tag i) × C where
  toFun z := (fun i => ((e.full z.1).1 i, e.unpack z.2 i), (e.full z.1).2)
  invFun z := (e.full.symm (fun i => (z.1 i).1, z.2), e.unpack.symm fun i => (z.1 i).2)
  left_inv _ := by simp
  right_inv _ := by simp

lemma retune_body_echo (x y : ∀ i, A (Tag i)) (c : A C) :
    run e.retune (e.body x c ⊠ e.echo y) = packPi (fun i => x i ⊠ y i) ⊠ c := by
  cases nonempty_fintype ι
  apply label_injective
  simp only [retune, body, AddEquiv.toEquiv_eq_coe, AddEquiv.toEquiv_symm, echo,
    label_run, Equiv.symm_mk, id_eq, Equiv.coe_fn_mk, label_pack, Equiv.symm_symm,
    EquivLike.coe_coe, AddEquiv.apply_symm_apply, label_packPi, Finset.prod_mul_distrib]
  rw [mul_right_comm]

/-- Label shear on one pair, involving no packing. -/
def duet {D : Type} [AddCommGroup D] (hot : Bool) (f : D → D) : Equiv.Perm (D × D) :=
  (solo D).shear hot (fun _ => f)

omit [Digit] in
theorem duet_apply {D : Type} [AddCommGroup D] (hot : Bool) (f : D → D) (z : D × D) :
    duet hot f z =
      if hot then (z.1 - f z.2, z.2) else (z.1, z.2 - f z.1) := by
  cases hot <;> rfl

omit [Digit] [Finite ι] in
lemma shear_retune (hot : Bool) (f : Cross Tag) :
    GateSystem.seq (e.shear hot f) e.retune =
      GateSystem.seq e.retune
        (GateSystem.par (R := Type) (Equiv.piCongrRight fun i => duet hot (f i)) idG) := by
  apply Equiv.ext
  intro z
  change e.retune (e.shear hot f z) =
    (fun i => duet hot (f i) ((e.retune z).1 i), _)
  simp only [retune, Equiv.coe_fn_mk, block_shear, unpack_shear, extra_shear, duet_apply]
  cases hot <;> rfl

lemma dist_shearAt [DecidableEq ι] (hot : Bool) (x y : ∀ i, A (Tag i)) (c : A C)
    (i : ι) (f : Tag i → Tag i) :
    dist (run (e.shearAt hot i f) (e.body x c ⊠ e.echo y))
        (e.body x c ⊠ e.echo y) =
      dist (run (duet hot f) (x i ⊠ y i)) (x i ⊠ y i) := by
  cases nonempty_fintype ι
  rw [← dist_run e.retune, shearAt, ← run_seq, shear_retune,
    run_seq, retune_body_echo, run_par, run_id, ← packPi_run, dist_pack_right]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [sq_packPi, Finset.sum_eq_single_of_mem i (Finset.mem_univ i), Pi.single_eq_same]
  intro j _ h
  have hz : duet hot (D := Tag j) 0 = GateSystem.idG (R := Type) :=
    (solo _).shear_zero hot
  rw [Pi.single_eq_of_ne h, hz,
    run_id, dist_self, zero_pow (by decide)]

end Diagonal
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArithmeticLayout
