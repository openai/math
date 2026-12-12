module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact

/-!
# A residue argument

A finite ℂ[X]-module with logarithmic connection for reduced d is free
and its residues at roots of d have eigenvalues with real part ∈ [0,1),
provided a square-lifting condition there holds (`LogConnection.lift_root`).
For Gauss-Manin connections this condition is accessible at stalks.

Proof of freeness: Show K = ker •t vanishes for t=X-z. At a root z of d,
reflection on the square lift with y=0 shows that on K every eigenvalue
of N, normalized by d'(z), has real part in [-1,0). The lift, applied
repeatedly now with zero in the other slot, shows an eigenvector is
infinitely divisible by t. This is impossible by noetherianness.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Katz

open Polynomial

variable {M : Type*} [AddCommGroup M] [Module ℂ[X] M]

structure LogConnection (d : ℂ[X]) (N : M →+ M) : Prop where
  leibniz : ∀ (r : ℂ[X]) x,
    N (r • x) = r • N x + (derivative r * d) • x
  reduced : ∀ z, d.eval z = 0 → (derivative d).eval z ≠ 0
  lift_root : ∀ (z : ℂ) (p : ℂ[X]), d = (X - C z) * p →
    ∀ s : ℂ, (s / p.eval z).re ∉ Set.Ico 0 1 →
      ∀ y t, N y - C s • y = (X - C z) • t →
        ∃ x, (X - C z) • x = y ∧ N x - (C s - p) • x = t

namespace LogConnection
variable {d : ℂ[X]} {N : M →+ M}

private structure Local (N : M →+ M) (z : ℂ) (p : ℂ[X]) : Prop where
  lin (s : ℂ) (x : M) : N (C s • x) = C s • N x
  t_mul (x : M) :
    N ((X - C z) • x) = (X - C z) • (N x + p • x)
  nz : p.eval z ≠ 0
  lift (s : ℂ) : (s / p.eval z).re ∉ Set.Ico 0 1 →
    ∀ y t, N y - C s • y = (X - C z) • t →
      ∃ x, (X - C z) • x = y ∧ N x - (C s - p) • x = t

variable {z : ℂ} {p : ℂ[X]}

private lemma Local.divide (h : Local N z p)
    (q : ℂ[X]) (hq : (q.eval z / p.eval z).re < 0)
    (y : M) (hy : N y = q • y) :
    ∀ n : ℕ, ∃ x, (X - C z) ^ n • x = y := by
  intro n
  induction n generalizing q y with
  | zero => exact ⟨y, by simp⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ : X - C z ∣ q - C (q.eval z) :=
      dvd_iff_isRoot.mpr (by simp [IsRoot])
    obtain ⟨x, hx, hx'⟩ := h.lift _ (fun h => hq.not_ge h.1) y (u • y)
      (by rw [hy, ← sub_smul, hu, mul_smul])
    have hx'' : N x = (q - p) • x := by
      rw [sub_eq_iff_eq_add.mp hx', ← hx, ← mul_smul, mul_comm u, ← hu,
        ← add_smul, sub_add_sub_cancel]
    obtain ⟨w, hw⟩ := ih _ (by
      rw [eval_sub, sub_div, div_self h.nz, Complex.sub_re, Complex.one_re]
      exact sub_neg.mpr (hq.trans zero_lt_one)) x hx''
    exact ⟨w, by rw [pow_succ', mul_smul, hw, hx]⟩

private lemma Local.inj [Module.Finite ℂ[X] M] (h : Local N z p)
    (a : M) (ha : (X - C z) • a = 0) : a = 0 := by
  by_contra hne
  let K := LinearMap.ker (LinearMap.lsmul ℂ[X] M (X - C z))
  have : Nontrivial K := ⟨⟨⟨a, ha⟩, 0, fun e => hne (congrArg Subtype.val e)⟩⟩
  let : Module ℂ K := Module.compHom K C
  have : Module.Finite ℂ K := by
    have : RingHomSurjective (evalRingHom z) := ⟨fun x => ⟨C x, eval_C⟩⟩
    let f : K →ₛₗ[evalRingHom z] K :=
      { toFun := id
        map_add' := fun _ _ => rfl
        map_smul' := fun q x => Subtype.ext (show q • x.val = C (q.eval z) • x.val from by
          obtain ⟨u, hu⟩ : X - C z ∣ q - C (q.eval z) :=
            dvd_iff_isRoot.mpr (by simp [IsRoot])
          rw [← sub_eq_zero, ← sub_smul, hu, mul_comm, mul_smul,
            show (X - C z) • x.val = 0 from x.2, smul_zero]) }
    exact Module.Finite.of_surjective f Function.surjective_id
  let W : Module.End ℂ K :=
    { toFun := fun x => ⟨N x.val + p • x.val, by
        change (X - C z) • (_ : M) = 0
        rw [← h.t_mul, show (X - C z) • x.val = 0 from x.2, map_zero]⟩
      map_add' := by intros; apply Subtype.ext; simp [smul_add]; abel
      map_smul' := by
        intro s x
        apply Subtype.ext
        change N (C s • x.val) + p • (C s • x.val) = C s • (_ : M)
        rw [h.lin, smul_comm p, ← smul_add] }
  obtain ⟨s, hs⟩ := Module.End.exists_eigenvalue W
  obtain ⟨y, hy⟩ := hs.exists_hasEigenvector
  have hs' : (s / p.eval z).re ∈ Set.Ico 0 1 := by
    by_contra hbad
    have hsurj : Function.Surjective ⇑(W - s • (LinearMap.id : K →ₗ[ℂ] K)) := by
      intro u
      obtain ⟨x, hx, hx'⟩ := h.lift s hbad 0 u.val (by
        rw [map_zero, smul_zero, sub_zero]
        exact (show (X - C z) • u.val = 0 from u.2).symm)
      refine ⟨⟨x,hx⟩, Subtype.ext ?_⟩
      change N x + p • x - C s • x = u.val
      rw [← hx', sub_smul]
      abel
    apply hy.2 (LinearMap.injective_iff_surjective.mpr hsurj ?_)
    simp [hy.apply_eq_smul]
  have hdiv := h.divide (C s - p) (by
    rw [eval_sub, eval_C, sub_div, div_self h.nz, Complex.sub_re, Complex.one_re]
    exact sub_neg.mpr hs'.2) y.val (by
      rw [sub_smul, eq_sub_iff_add_eq]
      exact congrArg Subtype.val hy.apply_eq_smul)
  let L (n : ℕ) := LinearMap.ker (LinearMap.lsmul ℂ[X] M ((X - C z) ^ n))
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := wellFounded_gt.has_min (Set.range L) (Set.range_nonempty _)
  apply hn _ ⟨n + 1, rfl⟩
  obtain ⟨w, hw⟩ := hdiv n
  rw [lt_iff_le_not_ge]
  constructor
  · intro x hx
    change (X - C z) ^ (n + 1) • x = 0
    rw [pow_succ', mul_smul, show (X - C z) ^ n • x = 0 from hx, smul_zero]
  · intro he
    have : w ∈ L n := he (by
      change (X - C z) ^ (n + 1) • w = 0
      rw [pow_succ', mul_smul, hw]
      exact y.2)
    exact hy.2 (Subtype.ext <| hw.symm.trans this)

variable (h : LogConnection d N)
include h

lemma lin (s : ℂ) (x : M) : N (C s • x) = C s • N x := by simp [h.leibniz]

lemma inj [Module.Finite ℂ[X] M] (a : M) (ha : (X - C z) • a = 0) : a = 0 := by
  by_cases hz : d.eval z = 0
  · obtain ⟨p, rfl⟩ := dvd_iff_isRoot.mpr hz
    refine Local.inj (N := N) (p := p) ⟨h.lin, ?_, ?_, h.lift_root _ _ rfl⟩ a ha
    · simp [h.leibniz, mul_smul, smul_add]
    · simpa [derivative_mul] using h.reduced z hz
  · refine Local.inj (N := (X - C z) • N) (p := d) ⟨?_, ?_, hz, ?_⟩ a ha
    · intro s x
      simp only [AddMonoidHom.smul_apply, h.lin]
      rw [smul_comm]
    · simp [h.leibniz]
    intro s hs y t hy
    change (X - C z) • N y - _ = _ at hy
    have hs' : s ≠ 0 := by rintro rfl; simp at hs
    let x := C (s⁻¹) • (N y - t)
    have hxy : (X - C z) • x = y := by
      dsimp [x]
      rw [smul_comm, smul_sub, ← hy,
        sub_sub_cancel, ← mul_smul, ← map_mul, inv_mul_cancel₀ hs', map_one, one_smul]
    refine ⟨x, hxy, ?_⟩
    have hx : C s • x = N y - t := by
      dsimp [x]
      rw [← mul_smul, ← map_mul, mul_inv_cancel₀ hs', map_one, one_smul]
    rw [AddMonoidHom.smul_apply, sub_smul (C s), hx, ← hxy, h.leibniz (X - C z)]
    simp
    abel

theorem free [Module.Finite ℂ[X] M] : Module.Free ℂ[X] M := by
  rw [Module.free_iff_isTorsionFree, Module.isTorsionFree_iff_smul_eq_zero]
  intro r
  induction IsAlgClosed.splits r using Submonoid.closure_induction with
  | mem _ hr =>
    intro x hx
    rcases hr with (⟨s,rfl⟩ | ⟨s,rfl⟩)
    · by_cases e : s = 0
      · left; simp [e]
      · right
        have : C s⁻¹ • C s • x = 0 := by rw [hx, smul_zero]
        rwa [← mul_smul, ← map_mul, inv_mul_cancel₀ e, map_one, one_smul] at this
    · exact Or.inr (h.inj (z := -s) x (by simpa using hx))
  | one => simp
  | mul u v _ _ iu iv =>
    intro x hx
    rw [mul_smul] at hx
    rw [mul_eq_zero, or_assoc]
    exact (iu _ hx).imp_right (iv _)

end LogConnection

variable {ι : Type*}

section matrix

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Column convention: connection in the basis reads `D + matrix`. -/
def matrix (b : Module.Basis ι R V) (N : V → V) : Matrix ι ι R :=
  Matrix.of fun i j => b.repr (N (b j)) i

lemma matrix_apply (b : Module.Basis ι R V) (N : V → V) (i j : ι) :
    matrix b N i j = b.repr (N (b j)) i := rfl

lemma repr_conn (b : Module.Basis ι R V) (N : V →+ V) (D : R → R)
    (h : ∀ r x, N (r • x) = r • N x + D r • x)
    [Fintype ι] (x : V) (i : ι) :
    b.repr (N x) i =
      D (b.repr x i) + (matrix b N).mulVec (b.repr x) i := by
  classical
  conv_lhs => rw [← b.sum_repr x, map_sum]
  simp [h, Finset.sum_add_distrib, Matrix.mulVec, dotProduct, matrix_apply,
    Finsupp.single_apply]
  simp only [mul_comm, add_comm]

variable {S W : Type*} [CommRing S] [AddCommGroup W] [Module S W]
  {σ : R →+* S} {f : V → W}

lemma repr_bc (hf : IsBC σ f) (b : Module.Basis ι R V) (x : V) (i : ι) :
    (hf.basis b).repr (f x) i = σ (b.repr x i) := by
  classical
  have hx : x ∈ Submodule.span R (Set.range b) := by rw [b.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [← hf.basis_apply, Module.Basis.repr_self, Module.Basis.repr_self]
    by_cases he : j = i <;> simp [he]
  | zero => simp [hf.map_zero]
  | add _ _ _ _ h h' => simp [hf.map_add, h, h']
  | smul _ _ _ h => simp [hf.map_smul, h]

lemma matrix_bc (hf : IsBC σ f) (b : Module.Basis ι R V) {N : V → V} {N' : W → W}
    (h : ∀ x, N' (f x) = f (N x)) :
    matrix (hf.basis b) N' = (matrix b N).map σ := by
  ext i j
  rw [matrix_apply, hf.basis_apply, h, repr_bc, Matrix.map_apply, matrix_apply]

end matrix

namespace LogConnection
variable {d : ℂ[X]} {N : M →+ M}
  (h : LogConnection d N) [Fintype ι] [DecidableEq ι]
include h

theorem residue (b : Module.Basis ι ℂ[X] M) (z : ℂ) (hz : d.eval z = 0)
    (s : ℂ)
    (hs : ((matrix b N).map (eval z) -
      ((derivative d).eval z * s) • 1).det = 0) :
    s.re ∈ Set.Ico 0 1 := by
  let r := (derivative d).eval z * s
  obtain ⟨v, hv, e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at e
  obtain ⟨y, hy⟩ := b.equivFun.surjective (fun i => C (v i))
  change ⇑(b.repr y) = _ at hy
  have hd (i : ι) : X - C z ∣ b.repr (N y - C r • y) i := by
    rw [dvd_iff_isRoot, IsRoot, map_sub, Finsupp.sub_apply,
      repr_conn b N (fun q => derivative q * d) h.leibniz]
    simpa [hy, Matrix.mulVec, dotProduct, eval_finsetSum, sub_eq_zero, r] using congrFun e i
  choose u hu using hd
  obtain ⟨t, ht⟩ := b.equivFun.surjective u
  change ⇑(b.repr t) = _ at ht
  obtain ⟨p, hp⟩ := dvd_iff_isRoot.mpr hz
  have hratio : r / p.eval z = s := by
    have : (derivative d).eval z = p.eval z := by rw [hp]; simp [derivative_mul]
    rw [← this]
    exact mul_div_cancel_left₀ _ (h.reduced _ hz)
  by_contra hbad
  obtain ⟨x, hx, _⟩ := h.lift_root z p hp r (by rwa [hratio]) y t
    (b.ext_elem (fun i => by rw [hu, map_smul, Finsupp.smul_apply, smul_eq_mul, ht]))
  rw [← hx] at hy
  exact hv (funext fun i => by simpa using congrArg (eval z) (congrFun hy i).symm)

variable {k V : Type*} [Field k] [Algebra k ℂ]
  [AddCommGroup V] [Module k[X] V] {f : V → M}

theorem free_bc (hf : IsBC (mapRingHom (algebraMap k ℂ)) f)
    [Module.Finite k[X] V] : Module.Free k[X] V := by
  have := hf.finite
  have := h.free
  let := Polynomial.algebra k ℂ
  have : Module.FaithfullyFlat k[X] ℂ[X] := Module.FaithfullyFlat.of_linearEquiv _ _
    (Algebra.IsPushout.equiv k k[X] ℂ ℂ[X]).symm.toLinearEquiv
  change IsBC (algebraMap k[X] ℂ[X]) f at hf
  have : Module.Flat k[X] V := (Module.Flat.iff_flat_tensorProduct _ _ ℂ[X]).mp
    (Module.Flat.of_linearEquiv hf.equiv)
  exact Module.free_iff_isTorsionFree.mpr inferInstance

theorem residue_bc (hf : IsBC (mapRingHom (algebraMap k ℂ)) f)
    (b : Module.Basis ι k[X] V) {N₀ : V → V} (hN : ∀ x, N (f x) = f (N₀ x))
    {d₀ : k[X]} (hd : d = d₀.map (algebraMap k ℂ))
    (z : ℂ) (hz : aeval z d₀ = 0) (s : ℂ)
    (hs : ((matrix b N₀).map (aeval z) -
      (aeval z (derivative d₀) * s) • 1).det = 0) :
    s.re ∈ Set.Ico 0 1 := by
  apply h.residue (hf.basis b) z (by rw [hd, eval_map]; exact hz) s
  rw [matrix_bc hf b hN, hd, derivative_map, eval_map]
  have e : ((matrix b N₀).map (mapRingHom (algebraMap k ℂ))).map (eval z) =
      (matrix b N₀).map (aeval z) := by
        apply Matrix.ext
        intro i j
        change eval z (map (algebraMap k ℂ) _) = _
        rw [eval_map]
        rfl
  rw [e]
  exact hs

end LogConnection
end OAI.NumberTheory.Transcendence.Katz
