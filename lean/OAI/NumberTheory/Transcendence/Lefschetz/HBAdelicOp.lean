module

public import OAI.NumberTheory.Transcendence.Lefschetz.HBReduction
public import OAI.NumberTheory.Transcendence.Torsion.ZHat
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Compatible adic operators on Betti cohomology

Suppose we have compatible operators between the Betti cohomology
of two cells, on finite and adic coefficients for all primes.
This gives a matrix over `ZHat` in integral bases. Even with torsion,
one can get its reduction mod m using just the operator with
coefficients in ℤ/m and integral Betti data: see `exists_lift` and
`mod_mulVec_coords`.

Moreover, if the operators on finite coefficients vary continuously,
then so does this matrix.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Module Matrix

namespace OAI.NumberTheory.Transcendence

lemma zmod_ext_prime_pow {m : ℕ} [NeZero m] {x y : ZMod m}
    (h : ∀ (p : Nat.Primes) (k : ℕ) (d : p.val ^ k ∣ m),
      ZMod.castHom d (ZMod (p.val ^ k)) x = ZMod.castHom d (ZMod _) y) : x = y := by
  rw [← sub_eq_zero, ← ZMod.natCast_zmod_val (x - y),
    ZMod.natCast_eq_zero_iff, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp d
  rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom d (ZMod (p ^ k))),
    ZMod.natCast_zmod_val, map_sub, sub_eq_zero]
  exact h ⟨p,hp⟩ k d

/-- Projection from adelic integers to ℚ_p. -/
def ZHat.projQ (p : Nat.Primes) : ZHat →+* ℚ_[p] :=
  (algebraMap ℤ_[p] ℚ_[p]).comp (ZHat.proj p)

lemma ZHat.continuous_projQ (p : Nat.Primes) : Continuous (ZHat.projQ p) :=
  continuous_subtype_val.comp (ZHat.continuous_proj p)

namespace Cell

variable {S T : Scheme.{0}}

/-- Compatible adic operators. -/
structure AdelicOp (X : Cell (SFT S)) (s : S.pt ℂ) (i : ℤ)
    (Y : Cell (SFT T)) (t : T.pt ℂ) (j : ℤ) where
  mod (m : ℕ) [NeZero m] : X.HB s (ZMod m) i → Y.HB t (ZMod m) j
  zp (p : Nat.Primes) : X.HB s ℤ_[p] i → Y.HB t ℤ_[p] j
  qp (p : Nat.Primes) : X.HB s ℚ_[p] i →ₗ[ℚ_[p]] Y.HB t ℚ_[p] j
  coeff_mod {m n : ℕ} [NeZero m] [NeZero n] (d : n ∣ m) (x) :
    Y.coeffB t j (ZMod.castHom d (ZMod n)) (mod m x) =
    mod n (X.coeffB s i (ZMod.castHom d (ZMod n)) x)
  coeff_zp (p : Nat.Primes) (k : ℕ) (x) :
    Y.coeffB t j (PadicInt.toZModPow k) (zp p x) =
    mod (p.val ^ k) (X.coeffB s i (PadicInt.toZModPow k) x)
  cast_zp (p : Nat.Primes) (x) :
    Y.castB t j ℤ_[p] ℚ_[p] (zp p x) = qp p (X.castB s i ℤ_[p] ℚ_[p] x)

variable {X : Cell (SFT S)} {s : S.pt ℂ} {i : ℤ}
  {Y : Cell (SFT T)} {t : T.pt ℂ} {j : ℤ}

namespace AdelicOp

variable [HBFinite] (F : AdelicOp X s i Y t j)

lemma exists_lift (m : ℕ) [NeZero m] (x : X.HB s ℤ i) :
    ∃ y, Y.castB t j ℤ (ZMod m) y = F.mod m (X.castB s i ℤ (ZMod m) x) := by
  refine Y.mem_range_castB_zmod t j _ fun p k d => ?_
  rw [F.coeff_mod, coeffB_castB_int, ← coeffB_castB_int _ _ _ (PadicInt.toZModPow k),
    ← F.coeff_zp]
  apply coeffB_toZModPow_mem

variable {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n']
  {b : Basis n ℚ (X.HB s ℚ i)} {c : Basis n' ℚ (Y.HB t ℚ j)}
  (hb : X.IntegralBasis s i b) (hc : Y.IntegralBasis t j c)

/-- Entrywise integral realization. -/
def RealizesMat (b : Basis n ℚ (X.HB s ℚ i)) (c : Basis n' ℚ (Y.HB t ℚ j))
    (A : Matrix n' n ZHat) : Prop :=
  ∀ p : Nat.Primes, A.map (ZHat.projQ p) =
    LinearMap.toMatrix (X.castBasis s i ℚ ℚ_[p] b) (Y.castBasis t j ℚ ℚ_[p] c) (F.qp p)

include hb hc

lemma exists_mat : ∃ A, F.RealizesMat b c A := by
  choose A hA using fun p : Nat.Primes =>
    (hb.padic p).exists_matrix (hc.padic p) (F.zp p) (F.qp p) (F.cast_zp p)
  exact ⟨.of (fun i j p => A p i j), fun p => hA p⟩

open Function

lemma mod_mulVec_coords {A : Matrix n' n ZHat}
    (hA : F.RealizesMat b c A) {m : ℕ} [NeZero m]
    {x : X.HB s ℤ i} {y : Y.HB t ℤ j}
    (h : Y.castB t j ℤ (ZMod m) y = F.mod m (X.castB s i ℤ (ZMod m) x)) :
    (A.map (ZHat.mod m)) *ᵥ (algebraMap ℤ (ZMod m) ∘ hb.coords x) =
      algebraMap ℤ (ZMod m) ∘ hc.coords y := by
  funext j'
  have aux {R : Type} [CommRing R] (f : ZHat →+* R) :
      f ∘ algebraMap ℤ ZHat ∘ hb.coords x = algebraMap ℤ R ∘ hb.coords x :=
    funext fun _ => map_intCast f _
  rw [← aux (ZHat.mod m), ← RingHom.map_mulVec]
  apply zmod_ext_prime_pow
  intro p k d
  let xp := X.castB s i ℤ ℤ_[p] x
  have e : Y.coeffB t j (PadicInt.toZModPow k) (F.zp p xp) =
      Y.castB t j ℤ (ZMod (p.val ^ k)) y := by
    rw [F.coeff_zp, coeffB_castB_int,
      ← Y.coeffB_castB_int _ _ (ZMod.castHom d (ZMod (p.val ^ k))), h,
      F.coeff_mod, coeffB_castB_int]
  have op := (hb.padic p).mulVec_coords (hc.padic p) (F.qp p)
    (A := A.map (ZHat.proj p)) (hA p) (F.cast_zp p xp)
  rw [ZMod.castHom_apply, ZHat.cast_mod d, ZHat.mod_prime_pow,
    ← ZHat.proj_apply p ((A *ᵥ _) j'), RingHom.map_mulVec, aux, ← hb.coords_padic p x, op]
  exact (congrFun (hc.coords_padic_mod_eq_int p k e) j').trans
    (map_intCast (ZMod.castHom d (ZMod (p.val ^ k))) _).symm

lemma mod_entry {A : Matrix n' n ZHat}
    (hA : F.RealizesMat b c A) {m : ℕ} [NeZero m]
    {x : X.HB s ℤ i} {y : Y.HB t ℤ j}
    (h : Y.castB t j ℤ (ZMod m) y = F.mod m (X.castB s i ℤ (ZMod m) x))
    {k : n} (hx : hb.coords x = Pi.single k 1) (l : n') :
    ZHat.mod m (A l k) = (hc.coords y l : ZMod m) := by
  have e := F.mod_mulVec_coords hb hc hA h
  rw [show algebraMap ℤ (ZMod m) ∘ hb.coords x = Pi.single k 1 by
    funext a; by_cases h' : a = k <;> simp [hx, h'], mulVec_single_one] at e
  exact congrFun e l

lemma continuous_mat {D : Type*} [TopologicalSpace D] (G : D → AdelicOp X s i Y t j)
    (hg : ∀ (m : ℕ) [NeZero m] x, IsLocallyConstant (fun z => (G z).mod m x))
    (A : D → Matrix n' n ZHat)
    (ha : ∀ z, (G z).RealizesMat b c (A z)) :
    Continuous A := by
  refine continuous_matrix fun l k => ?_
  obtain ⟨x,hx⟩ := hb.coords_surjective (Pi.single k 1)
  refine continuous_iff_continuousAt.mpr fun z => ZHat.tendsto_iff.mpr fun m => ?_
  obtain ⟨y,hy⟩ := (G z).exists_lift m x
  filter_upwards [(hg m (X.castB s i ℤ (ZMod m) x)).eventually_eq z] with w hw
  exact ((G w).mod_entry hb hc (ha w) (hy.trans hw.symm) hx l).trans
    ((G z).mod_entry hb hc (ha z) hy hx l).symm

omit hb hc

lemma continuous_qp {D : Type*} [TopologicalSpace D] (G : D → AdelicOp X s i Y t j)
    (hg : ∀ (m : ℕ) [NeZero m] x, IsLocallyConstant (fun z => (G z).mod m x))
    (p : Nat.Primes)
    (b' : Basis n ℚ_[p] (X.HB s ℚ_[p] i))
    (c' : Basis n' ℚ_[p] (Y.HB t ℚ_[p] j)) :
    Continuous (fun z => LinearMap.toMatrix b' c' ((G z).qp p)) := by
  obtain ⟨_,u,hu⟩ := X.exists_integralBasis s i
  obtain ⟨_,v,hv⟩ := Y.exists_integralBasis t j
  choose A ha using fun z => (G z).exists_mat hu hv
  have hA : Continuous (fun z => (A z).map (ZHat.projQ p)) :=
    continuous_matrix (fun l k =>
      (ZHat.continuous_projQ p).comp ((continuous_mat hu hv G hg A ha).matrix_elem l k))
  refine ((continuous_const (y := LinearMap.toMatrix (Y.castBasis _ _ _ _ v) c' .id)).matrix_mul
    (hA.matrix_mul (continuous_const (y :=
      LinearMap.toMatrix b' (X.castBasis _ _ _ _ u) .id)))).congr (fun z => ?_)
  rw [ha z p, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  rfl

end AdelicOp

end Cell
end OAI.NumberTheory.Transcendence
