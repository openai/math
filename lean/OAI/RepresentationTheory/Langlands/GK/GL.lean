module

public import OAI.RepresentationTheory.Langlands.GK.API
public import OAI.RepresentationTheory.Langlands.GK.Diagonal
import OAI.RepresentationTheory.Langlands.GK.Permutation
import OAI.RepresentationTheory.Langlands.GK.Symmetric
import OAI.MeasureTheory.Langlands.MatrixGroupMeasurable
import OAI.Topology.Langlands.TotallyDisconnected
import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# GK for GL

Diagonal criterion via symmetric conjugator.
Whittaker criterion via Bruhat; unless some root gives a bad stabilizer,
monomial representative is symmetric by the permutation lemma.
-/

noncomputable section

open TopologicalSpace

namespace OAI.RepresentationTheory.Langlands.GK

open NumberTheory.Langlands

open MGL

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}

private theorem symm (x y : MGL n K) :
    ∃ t, theta (t*x) = (t*x)⁻¹ ∧ theta (t*y) = (t*y)⁻¹ := by
  obtain ⟨B,hs,hu,h⟩ := exists_symmetric_conjugator (x⁻¹ * y).val
  let b : MGL n K := Matrix.GeneralLinearGroup.mkOfDetNeZero B hu
  have hb : transpose b = b := Units.ext hs
  use b * x⁻¹
  change (transpose _)⁻¹ = _ ∧ (transpose _)⁻¹ = _
  rw [inv_mul_cancel_right, hb, mul_assoc, transpose_mul, hb]
  exact ⟨rfl, congrArg Inv.inv (Units.ext h)⟩

local notation "w" => long n K

private def tau : MGL n K →ₜ* MGL n K where
  toMonoidHom := (MulAut.conj w).toMonoidHom.comp theta.toMonoidHom
  continuous_toFun := (continuous_const.mul (map_continuous theta)).mul continuous_const

private theorem wθ : theta w = w⁻¹ := by
  change (transpose _)⁻¹ = _
  congr 1
  ext i j
  simp only [val_transpose, Matrix.transpose_apply, long_apply]
  have h : j = i.rev ↔ i = j.rev := by constructor <;> rintro rfl <;> rw [Fin.rev_rev]
  simp only [h]

private theorem tau_invol : Function.Involutive (tau (n := n) (K := K)) := by
  intro x
  change w * theta (w * theta x * w⁻¹) * w⁻¹ = _
  rw [map_mul, map_mul, map_inv, wθ, inv_inv, mul_assoc, mul_inv_cancel_right,
    mul_inv_cancel_left]
  rfl

private theorem tau_fixed {x : MGL n K} (h : theta (w⁻¹*x) = (w⁻¹*x)⁻¹) :
    tau x = x⁻¹ := by
  rw [map_mul, map_inv, wθ, inv_inv, mul_inv_rev, inv_inv] at h
  change w * theta x * w⁻¹ = _
  rw [h, mul_inv_cancel_right]

private theorem symm_tau (x y : MGL n K) :
    ∃ t, tau (t*x) = (t*x)⁻¹ ∧ tau (t*y) = (t*y)⁻¹ := by
  obtain ⟨t,tx,ty⟩ := symm x y
  exact ⟨w*t, tau_fixed (by rwa [mul_assoc, inv_mul_cancel_left]),
    tau_fixed (by rwa [mul_assoc, inv_mul_cancel_left])⟩

private theorem tau_monomial (p : Equiv.Perm (Fin n)) (d : Fin n → Kˣ)
    (rise : ∀ i j, i.val + 1 = j.val → p i < p j →
      (p i).val + 1 = (p j).val ∧ d i = d j) :
    tau (weyl K p * diag d) = (weyl K p * diag d)⁻¹ := by
  apply tau_fixed
  rw [← mul_assoc, long, ← map_inv, ← map_mul]
  change (transpose _)⁻¹ = _
  congr 1
  ext i j
  simp only [val_transpose, Matrix.transpose_apply, Units.val_mul, val_diag,
    Matrix.mul_diagonal, weyl_apply]
  change (if j = (p i).rev then _ else _) * _ = (if i = (p j).rev then _ else _) * _
  split
  · next h =>
    subst j
    obtain ⟨h₁,h₂⟩ := permutation p d rise i
    rw [h₁,h₂,Fin.rev_rev,ite_eq_left rfl]
  · next h =>
    rw [ite_eq_right, zero_mul, zero_mul]
    rintro rfl
    rw [(permutation p d rise j).1, Fin.rev_rev] at h
    exact h rfl

variable [LocallyCompactSpace K] [IsUltrametricDist K]

private theorem compact_root {i j : Fin n} (h : i ≠ j) (x : K) :
    ∃ H : Subgroup (MGL n K), root h x ∈ H ∧ IsCompact (H : Set (MGL n K)) := by
  have := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  let H : Subgroup (MGL n K) := {
    carrier := root h '' {y | ‖y‖ ≤ ‖x‖}
    mul_mem' := by
      rintro _ _ ⟨y,hy,rfl⟩ ⟨z,hz,rfl⟩
      exact ⟨y+z, (IsUltrametricDist.norm_add_le_max y z).trans (max_le hy hz),
        root_add ..⟩
    one_mem' := ⟨0, by simp, root_zero h⟩
    inv_mem' := by
      rintro _ ⟨y,hy,rfl⟩
      exact ⟨-y, show ‖-y‖ ≤ ‖x‖ by rwa [norm_neg], root_neg ..⟩ }
  have hc : IsCompact {y : K | ‖y‖ ≤ ‖x‖} := by
    simpa [Metric.closedBall] using isCompact_closedBall (0 : K) ‖x‖
  exact ⟨H,⟨x,le_refl ‖x‖,rfl⟩,hc.image (continuous_root h)⟩

local notation "N" => unip n K

-- Local interface for upstream matrix identities.
variable (K n) in
public structure BruhatInput : Prop where
  bruhat (x : MGL n K) : ∃ a ∈ N, ∃ b ∈ N, ∃ p d, x = a * (weyl K p * diag d) * b
  root_mem (i j : Fin n) (h : i < j) (z : K) : root h.ne z ∈ N
  root_sum (i j : Fin n) (h : i < j) (z : K) :
    simpleSum (root h.ne z) = if i.val + 1 = j.val then z else 0
  move (p : Equiv.Perm (Fin n)) (d : Fin n → Kˣ) (i j : Fin n) (h : i ≠ j) (z : K) :
    root (p.injective.ne h) ((d i : K) / d j * z) * (weyl K p * diag d) =
      weyl K p * diag d * root h z
  opp (x : MGL n K) (hx : x ∈ N) :
    w * transpose x * w⁻¹ ∈ N ∧ simpleSum (w * transpose x * w⁻¹) = simpleSum x

omit [LocallyCompactSpace K] [IsUltrametricDist K] in
private theorem conj_sum {x y} (hx : x ∈ N) (hy : y ∈ N) :
    simpleSum (x * y * x⁻¹) = simpleSum y := by
  rw [simpleSum_mul ((N).mul_mem hx hy) ((N).inv_mem hx), simpleSum_mul hx hy, add_comm _ (simpleSum y),
    add_assoc, ← simpleSum_mul hx ((N).inv_mem hx), mul_inv_cancel, simpleSum_one, add_zero]

omit [LocallyCompactSpace K] [IsUltrametricDist K] in
private theorem eq_of_char {ψ : AddCharacter K} (hne : ψ ≠ 1) (a : K)
    (eq : ∀ z, ψ (a*z) = ψ z) : a = 1 := by
  by_contra h
  apply hne
  ext z
  have t : ψ z = 1 := by
    rw [← mul_div_cancel₀ z (sub_ne_zero.mpr h)]
    rw [sub_mul, one_mul, ψ.map_sub, eq, div_self']
  rw [t, AddCharacter.one_apply]

private theorem criterion (I : BruhatInput K n) (ψ : AddCharacter K) (hne : ψ ≠ 1) :
    Criterion tau (N : Set (MGL n K)) (fun x => ψ (simpleSum x)) := by
  have op (x : MGL n K) (hx : x ∈ N) : (tau x)⁻¹ ∈ N ∧ simpleSum (tau x)⁻¹ = simpleSum x := by
    rw [show (tau x)⁻¹ = w * transpose x * w⁻¹ by
      change (w * (transpose x)⁻¹ * w⁻¹)⁻¹ = _
      rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, mul_assoc]]
    exact I.opp x hx
  refine ⟨tau_invol, fun _ _ => by simp, fun x hx => ⟨(op x hx).1, by rw [(op x hx).2]⟩, ?_⟩
  intro x
  apply or_iff_not_imp_right.mpr
  intro noBad
  obtain ⟨a,ha,b,hb,p,d,eq⟩ := I.bruhat x
  let m := weyl K p * diag d
  have stab (u v : MGL n K) (hu : u ∈ N) (hv : v ∈ N) (rel : u*m = m*v)
      (bdd : ∃ H : Subgroup (MGL n K), v ∈ H ∧ IsCompact (H : Set (MGL n K))) :
      ψ (simpleSum u) = ψ (simpleSum v) := by
    by_contra ne
    have hbi := (N).inv_mem hb
    apply noBad
    refine ⟨a*u*a⁻¹, (N).mul_mem ((N).mul_mem ha hu) ((N).inv_mem ha), b⁻¹*v*b,
      (N).mul_mem ((N).mul_mem hbi hv) hb, ?_, ?_, ?_⟩
    · rw [eq]
      change _ * (a*m*b) = a*m*b * _
      simp only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
      rw [← mul_assoc u, rel, mul_assoc]
    · rw [conj_sum ha hu, show simpleSum (b⁻¹*v*b) = _ from by
        simpa using conj_sum hbi hv]
      exact fun e => ne (Subtype.ext e)
    · obtain ⟨H,hv,hH⟩ := bdd
      refine ⟨H.map (MulAut.conj b⁻¹).toMonoidHom, ⟨v,hv,?_⟩, hH.image ?_⟩
      · change b⁻¹ * v * b⁻¹⁻¹ = _
        rw [inv_inv]
      · exact (continuous_const.mul continuous_id).mul continuous_const
  have fix : tau m = m⁻¹ := by
    apply tau_monomial
    intro i j e lt
    have ij : i < j := by omega
    let c := (d i : K) / d j
    have h (z) : ψ (if (p i).val + 1 = (p j).val then c*z else 0) = ψ z := by
      simpa only [I.root_sum _ _ lt, I.root_sum _ _ ij, ite_eq_left e] using
        stab _ _ (I.root_mem _ _ lt (c*z)) (I.root_mem _ _ ij z)
          (I.move p d i j _ z) (compact_root _ z)
    by_cases e' : (p i).val + 1 = (p j).val
    · simp only [ite_eq_left e'] at h
      exact ⟨e', Units.ext ((div_eq_one_iff_eq (d j).ne_zero).mp (eq_of_char hne c h))⟩
    · exact (zero_ne_one (eq_of_char hne 0 (by simpa only [ite_eq_right e', zero_mul] using h))).elim
  refine ⟨(tau b)⁻¹ * a⁻¹, (N).mul_mem (op b hb).1 ((N).inv_mem ha), ?_⟩
  rw [eq]
  change tau (_ * (a*m*b)) = (_ * (a*m*b))⁻¹
  rw [mul_assoc, mul_assoc a, inv_mul_cancel_left, map_mul, map_inv, tau_invol,
    map_mul, fix, mul_inv_rev _ (m*b), mul_inv_rev m b, inv_inv, mul_assoc]

public theorem proveTheory
    (aux : ∀ (K : Type) [NontriviallyNormedField K] [LocallyCompactSpace K]
      [IsUltrametricDist K] (n : ℕ), Aux (MGL n K))
    (bruhat : ∀ (K : Type) [NontriviallyNormedField K] [LocallyCompactSpace K]
      [IsUltrametricDist K] (n : ℕ), BruhatInput K n) : Theory := by
  constructor
  · intro K _ _ _ n π hi ha
    have := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
    exact duality (aux K n) (fun _ => rfl) symm hi ha
  · intro K _ _ _ n π hi ha ψ ne f hf hn l hl
    have := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
    exact unique (aux K n) symm_tau (criterion (bruhat K n) ψ ne) hi ha hf hn hl

end OAI.RepresentationTheory.Langlands.GK
