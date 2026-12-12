module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Pairing
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Ring

/-!
# Hard Lefschetz and the Weyl star on graded modules

A `CupOp R M` bundles just the bilinear product maps; can come from a pairing
of complexes. `c.powMul` for iterated cup action, `c.HardLefschetz` for the
bijectivity condition about center `d`. API for scaling and transport.

We define the Weyl star (Lefschetz star in a normalization involving
factorials, matching the standard SL₂ Weyl operator), and a bilinear form on
each graded part obtained from this star, cup and a trace. Later positivity
is proved in analytic settings (Hodge–Riemann). Here we prove purely
algebraic properties such as semilinear naturality under similitudes.
-/

@[expose] public section
noncomputable section

open Function Module

namespace OAI.NumberTheory.Transcendence

structure CupOp (R : Type*) (M : ℤ → Type*) [CommRing R] [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] where
  cup {i j k : ℤ} (h : i+j=k) : M i →ₗ[R] M j →ₗ[R] M k

variable {R S : Type*} {M N : ℤ → Type*}

section
variable [CommRing R]

def Cx.Pairing.cupOp {X : Cx} [X.Scalar R] (p : Pairing X X X) (h : p.Bilinear R) :
    CupOp R (fun i => X.H i) :=
  ⟨p.HLinear h⟩

@[simp] lemma Cx.Pairing.cupOp_cup {X : Cx} [X.Scalar R] (p : Pairing X X X) (h : p.Bilinear R)
    {i j k : ℤ} (e : i+j=k) (x : X.H i) (y : X.H j) :
    (p.cupOp h).cup e x y = p.H e x y := rfl

end

variable [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]

namespace CupOp

section

variable [CommRing R] [∀ i, Module R (M i)] [CommRing S] [∀ i, Module S (N i)]
variable (c : CupOp R M) {i j k : ℤ}

/-- Iterated left multiplication by `x`. -/
def powMul (x : M i) (n : ℕ) {k : ℤ} (h : n*i+j=k) : M j →ₗ[R] M k :=
  match n with
  | 0 => (LinearEquiv.cast (by simpa using h)).toLinearMap
  | m+1 => (c.cup (j := m*i+j) (by rw [← h]; push_cast; ring) x).comp (powMul x m rfl)

@[simp] lemma powMul_zero (x : M i) (h : (0:ℕ)*i+j=j) (y : M j) :
    c.powMul x 0 h y = y := by rw [powMul]; rfl

lemma powMul_succ (x : M i) (n : ℕ) {t : ℤ} (h : (n+1:ℕ)*i+j=k) (e : n*i+j=t) (y : M j) :
    c.powMul x (n+1) h y = c.cup (by rw [← h, ← e]; push_cast; ring) x (c.powMul x n e y) := by
  subst t; rw [powMul, LinearMap.comp_apply]

lemma powMul_add (x : M i) (m n : ℕ) {t : ℤ} (h : (m+n:ℕ)*i+j=k) (e : n*i+j=t) (y : M j) :
    c.powMul x (m+n) h y =
      c.powMul x m (by rw [← h, ← e]; push_cast; ring) (c.powMul x n e y) := by
  induction m generalizing k with
  | zero =>
    obtain rfl : t = k := by simpa [e] using h
    simp
  | succ m ih =>
    simp only [Nat.succ_add] -- dependent
    rw [powMul_succ _ _ _ _ rfl, ih, powMul_succ _ _ _ _ (show (m:ℤ)*i+t=(m+n:ℕ)*i+j by
      rw [← e]; push_cast; ring)]

@[simp] lemma powMul_one (x : M i) (h : (1:ℕ)*i+j=k) (y : M j) :
    c.powMul x 1 h y = c.cup (by simpa using h) x y := by
  rw [powMul_succ (n := 0) (t := j) (e := by simp), powMul_zero]

lemma powMul_smul (a : R) (x : M i) (n : ℕ) (h : n*i+j=k) (y : M j) :
    c.powMul (a • x) n h y = a^n • c.powMul x n h y := by
  induction n generalizing k with
  | zero =>
    obtain rfl : j=k := by simpa using h
    simp
  | succ n ih =>
    rw [powMul_succ _ _ _ _ rfl, powMul_succ c x n h rfl, ih, map_smul, map_smul,
      LinearMap.smul_apply, pow_succ, mul_smul]

def Maps (d : CupOp S N) (f : ∀ i, M i → N i) : Prop :=
  ∀ ⦃i j k : ℤ⦄ (h : i+j=k) (x : M i) (y : M j),
    f k (c.cup h x y) = d.cup h (f i x) (f j y)

lemma Maps.powMul {c : CupOp R M} {d : CupOp S N} {f : ∀ i, M i → N i} (hf : c.Maps d f)
    (x : M i) (n : ℕ) (h : n*i+j=k) (y : M j) :
    f k (c.powMul x n h y) = d.powMul (f i x) n h (f j y) := by
  induction n generalizing k with
  | zero =>
    obtain rfl : j=k := by simpa using h
    simp
  | succ n ih => rw [powMul_succ _ _ _ _ rfl, hf, ih, powMul_succ d _ _ _ rfl]

/-- Hard Lefschetz centered at `d`. -/
def HardLefschetz (d : ℕ) (x : M 2) : Prop :=
  ∀ n : ℕ, Bijective (c.powMul x n (j := (d:ℤ)-n) (k := (d:ℤ)+n) (by omega))

variable {c} {d : ℕ} {x : M 2}

lemma HardLefschetz.bijective (L : c.HardLefschetz d x)
    (n : ℕ) (h : n*2+j=k) (hj : j=(d:ℤ)-n) :
    Bijective (c.powMul x n h) := by
  subst j
  obtain rfl : k=(d:ℤ)+n := by omega
  exact L n

lemma HardLefschetz.of_maps (L : c.HardLefschetz d x)
    {b : CupOp S N} {f : ∀ i, M i → N i} (hf : c.Maps b f) (hf' : ∀ i, Bijective (f i)) :
    b.HardLefschetz d (f 2 x) := by
  intro n
  rw [← (hf' _).of_comp_iff]
  simp only [Function.comp_def, ← hf.powMul]
  exact (hf' _).comp (L n)

lemma HardLefschetz.smul (L : c.HardLefschetz d x) {a : R} (ha : IsUnit a) :
    c.HardLefschetz d (a • x) := by
  intro n
  rw [show ⇑(c.powMul (a • x) n _) = _ from funext (powMul_smul _ _ _ _ _)]
  exact (ha.pow n).smul_bijective.comp (L n)

def Primitive (c : CupOp R M) (d : ℕ) (x : M 2) (n : ℕ) (y : M ((d:ℤ)-n)) : Prop :=
  c.powMul x (n+1) rfl y = 0

lemma Primitive.powMul {n : ℕ} {y : M ((d:ℤ)-n)} (hy : c.Primitive d x n y)
    (h : (n+1:ℕ)*2+((d:ℤ)-n)=k) : c.powMul x (n+1) h y = 0 := by
  subst k; exact hy

lemma primitive_iff {n : ℕ} {y : M ((d:ℤ)-n)}
    (h : (n+1:ℕ)*2+((d:ℤ)-n)=k) : c.Primitive d x n y ↔ c.powMul x (n+1) h y = 0 := by
  subst k; rfl

/-- Spanning by primitive strings. -/
lemma HardLefschetz.induction (L : c.HardLefschetz d x) (hb : ∀ i, i < 0 → Subsingleton (M i))
    {P : M i → Prop} (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (str : ∀ n r : ℕ, r ≤ n → ∀ (h : r*2+((d:ℤ)-n)=i) y,
      c.Primitive d x n y → P (c.powMul x r h y))
    (y : M i) : P y := by
  suffices aux : ∀ m n : ℕ, d < n + m → ∀ r : ℕ, r ≤ n →
      ∀ (h : r*2+((d:ℤ)-n)=i) z, P (c.powMul x r h z) by
    rcases le_total i d with h|h
    · obtain ⟨n,rfl⟩ : ∃ n : ℕ, i=(d:ℤ)-n := ⟨((d:ℤ)-i).toNat, by omega⟩
      simpa using aux (d+1) n (by omega) 0 (by omega) (by simp) y
    · obtain ⟨n,rfl⟩ : ∃ n : ℕ, i=(d:ℤ)+n := ⟨(i-d).toNat, by omega⟩
      obtain ⟨z,rfl⟩ := (L n).surjective y
      exact aux (d+1) n (by omega) n le_rfl _ z
  intro m
  induction m with
  | zero =>
    intro n h r _ _ z
    have := hb ((d:ℤ)-n) (by omega)
    rw [Subsingleton.elim z 0, map_zero]
    exact zero
  | succ m ih =>
    intro n h r hr e z
    obtain ⟨w,hw⟩ := (L (n+2)).surjective (c.powMul x (n+1) (by omega) z)
    let t : M ((d:ℤ)-n) := c.powMul x 1 (by omega) w
    have hp : c.Primitive d x n (z-t) := by
      rw [primitive_iff ((show (n+1:ℕ)*2+((d:ℤ)-n)=(d:ℤ)+(n+2:ℕ) by omega)),
        map_sub, sub_eq_zero, ← hw]
      exact c.powMul_add x (n+1) 1 _ _ w
    rw [← sub_add_cancel z t, map_add]
    apply add _ _ (str n r hr e _ hp)
    dsimp only [t]
    rw [← c.powMul_add x r 1 (by omega) _ w]
    exact ih (n+2) (by omega) (r+1) (by omega) _ w

end

variable [Field R] [∀ i, Module R (M i)] [Field S] [∀ i, Module S (N i)]

/-- A Weyl star for a Lefschetz class, on one grade. The normalization matches
`exp(-Λ) exp(L) exp(-Λ)` in the Lefschetz sl₂ action with `L` raising and `Λ`
lowering. -/
def Weyl (c : CupOp R M) (d : ℕ) (x : M 2) (i : ℤ)
    (w : M i →ₗ[R] M (2*(d:ℤ)-i)) : Prop :=
  ∀ n r : ℕ, (hr : r ≤ n) → ∀ (h : r*2+((d:ℤ)-n)=i) y,
    c.Primitive d x n y → w (c.powMul x r h y) =
      ((-1)^r * r.factorial / (n-r).factorial : R) • c.powMul x (n-r) (by omega) y

variable {c : CupOp R M} {b : CupOp S N} {d : ℕ} {x : M 2} {y : N 2} {i : ℤ}
  {w : M i →ₗ[R] M (2*(d:ℤ)-i)} {v : N i →ₗ[S] N (2*(d:ℤ)-i)}

lemma Weyl.unique {w' : M i →ₗ[R] M (2*(d:ℤ)-i)}
    (hw : c.Weyl d x i w) (hw' : c.Weyl d x i w')
    (L : c.HardLefschetz d x) (hb : ∀ j, j < 0 → Subsingleton (M j)) : w = w' :=
  LinearMap.ext <| L.induction hb (by simp)
    (fun _ _ h h' => by rw [map_add, map_add, h, h'])
    (fun n r hr h z hz => by rw [hw n r hr h z hz, hw' n r hr h z hz])

def sign (i : ℤ) : ℤ := Cx.sign (i*(i+1)/2)

/-- Trace on top cohomology, normalized by `x^d`. -/
def HardLefschetz.volTrace (L : c.HardLefschetz d x) : M (2*(d:ℤ)) →ₗ[R] R :=
  (LinearMap.trace R (M 0)).comp ((c.cup (show 0+0=0 by rfl)).comp
    (LinearEquiv.ofBijective _ (L.bijective d (by omega) (by omega))).symm.toLinearMap)

lemma HardLefschetz.volTrace_powMul (L : c.HardLefschetz d x) (z : M 0) :
    L.volTrace (c.powMul x d (by omega) z) =
      LinearMap.trace R (M 0) (c.cup (by rfl) z) := by
  simp [volTrace]

def HardLefschetz.form (L : c.HardLefschetz d x) (w : M i →ₗ[R] M (2*(d:ℤ)-i)) :
    M i →ₗ[R] M i →ₗ[R] R :=
  sign i • ((c.cup (by omega)).flip.comp w).flip.compr₂ L.volTrace

lemma HardLefschetz.form_apply (L : c.HardLefschetz d x)
    (w : M i →ₗ[R] M (2*(d:ℤ)-i)) (a b : M i) :
    L.form w a b = sign i • L.volTrace (c.cup (by omega) a (w b)) := rfl

def LefForm (c : CupOp R M) (d : ℕ) (x : M 2) (i : ℤ)
    (B : M i →ₗ[R] M i →ₗ[R] R) : Prop :=
  ∃ (L : c.HardLefschetz d x) (w : M i →ₗ[R] M (2*(d:ℤ)-i)),
    c.Weyl d x i w ∧ B = L.form w

lemma LefForm.unique {B B' : M i →ₗ[R] M i →ₗ[R] R}
    (h : c.LefForm d x i B) (h' : c.LefForm d x i B')
    (hb : ∀ j, j < 0 → Subsingleton (M j)) : B = B' := by
  obtain ⟨L,w,hw,rfl⟩ := h
  obtain ⟨-,w',hw',rfl⟩ := h'
  rw [hw.unique hw' L hb]

section Weyl

variable {f : ∀ i, M i →+ N i} (hf : c.Maps b (fun i => f i))
include hf

lemma Maps.powMul_sim {a : S} (hx : f 2 x = a • y) (n : ℕ) {k : ℤ}
    (h : n*2+i=k) (z : M i) :
    f k (c.powMul x n h z) = a^n • b.powMul y n h (f i z) := by
  rw [hf.powMul, hx, powMul_smul]

lemma Maps.primitive {a : S} (ha : a ≠ 0) (hx : f 2 x = a • y)
    {n : ℕ} {z : M ((d:ℤ)-n)} (hz : c.Primitive d x n z) :
    b.Primitive d y n (f _ z) := by
  unfold Primitive
  rw [← smul_eq_zero_iff_right (pow_ne_zero (n+1) ha), ← hf.powMul_sim hx, hz.powMul, map_zero]

lemma Maps.weyl {a : S} (ha : a ≠ 0) (hx : f 2 x = a • y)
    (σ : R →+* S) (hs : ∀ j (r : R) (z : M j), f j (r • z) = σ r • f j z)
    (L : c.HardLefschetz d x) (hb : ∀ j, j < 0 → Subsingleton (M j))
    (hw : c.Weyl d x i w) (hv : b.Weyl d y i v) (z : M i) :
    f _ (w z) = a ^ ((d:ℤ)-i) • v (f i z) := by
  induction z using L.induction hb with
  | zero => simp
  | add _ _ h h' => simp only [map_add, smul_add, h, h']
  | str n r hr h z hz =>
    rw [hw n r hr h z hz, hs, hf.powMul_sim hx, hf.powMul_sim hx, map_smul,
      hv n r hr h _ (hf.primitive ha hx hz)]
    rw [smul_comm (a ^ r) ((-1)^r * _ / _ : S), smul_comm (a ^ ((d:ℤ)-i)) ((-1)^r * _ / _ : S),
      ← mul_smul (a ^ ((d:ℤ)-i)), ← zpow_natCast a r, ← zpow_add₀ ha,
      show (d:ℤ)-i+r=((n-r:ℕ):ℤ) by omega, zpow_natCast]
    simp

end Weyl

lemma map_trace {V U : Type*} [AddCommGroup V] [Module R V] [AddCommGroup U] [Module S U]
    [Module.Finite R V] (f : V →+ U) (σ : R ≃+* S) (hs : ∀ (r:R) z, f (r • z) = σ r • f z)
    (hb : Bijective f) (A : V →ₗ[R] V) (B : U →ₗ[S] U) (h : ∀ z, f (A z) = B (f z)) :
    σ (LinearMap.trace R V A) = LinearMap.trace S U B := by
  let b := finBasis R V
  let j := Equiv.ofBijective f hb
  let e := j.symm.trans (b.equivFun.toEquiv.trans (Equiv.arrowCongr (.refl _) σ.toEquiv))
  have he (z) (i) : e (f z) i = σ (b.repr z i) := by
    change σ (b.equivFun (j.symm (j z)) i) = _
    rw [j.symm_apply_apply, Basis.equivFun_apply]
  let g : U ≃ₗ[S] Fin (finrank R V) → S := {
    __ := e
    map_add' := by
      rintro z z'
      obtain ⟨z,rfl⟩ := hb.2 z
      obtain ⟨z',rfl⟩ := hb.2 z'
      ext i
      rw [← map_add f]
      simp only [Equiv.toFun_as_coe, Pi.add_apply, he]
      simp
    map_smul' := by
      intro r z
      obtain ⟨z,rfl⟩ := hb.2 z
      obtain ⟨r,rfl⟩ := σ.surjective r
      ext i
      rw [← hs]
      simp [he]
  }
  let c := Basis.ofEquivFun g
  have hc (z) (i) : c.repr (f z) i = σ (b.repr z i) :=
    (Basis.ofEquivFun_repr_apply g _ _).trans (he _ _)
  have hf (i) : c i = f (b i) := by
    apply c.repr.injective
    ext j
    simp [hc, Finsupp.single_apply]
  simp only [LinearMap.trace_eq_matrix_trace R b A, LinearMap.trace_eq_matrix_trace S c B,
    Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, map_sum, hf, ← h, hc]

section Form

variable [Module.Finite R (M 0)] {f : ∀ i, M i →+ N i} (hf : c.Maps b (fun i => f i))
  {a : S} (ha : a ≠ 0) (hx : f 2 x = a • y)
  (σ : R ≃+* S) (hs : ∀ j (r : R) (z : M j), f j (r • z) = σ r • f j z) (hb : Bijective (f 0))
include hf hx hs hb

lemma Maps.volTrace (L : c.HardLefschetz d x) (H : b.HardLefschetz d y) (z : M (2*(d:ℤ))) :
    H.volTrace (f _ z) = a ^ d * σ (L.volTrace z) := by
  obtain ⟨z,rfl⟩ := (L.bijective d (j := 0) (k := _) (by omega) (by omega)).2 z
  rw [hf.powMul_sim hx, map_smul, H.volTrace_powMul, L.volTrace_powMul, smul_eq_mul,
    map_trace (f 0) σ (hs 0) hb _ _ (hf _ z)]

include ha

lemma Maps.lefForm (hn : ∀ j, j < 0 → Subsingleton (M j))
    {B : M i →ₗ[R] M i →ₗ[R] R} {C : N i →ₗ[S] N i →ₗ[S] S}
    (hB : c.LefForm d x i B) (hC : b.LefForm d y i C)
    (z z' : M i) : C (f i z) (f i z') = a^i * σ (B z z') := by
  obtain ⟨L,w,hw,rfl⟩ := hB
  obtain ⟨H,v,hv,rfl⟩ := hC
  have ht := hf.volTrace hx σ hs hb L H (c.cup (by omega) z (w z'))
  have hff := hf (k := 2*(d:ℤ)) (by omega) z (w z')
  dsimp only at hff
  rw [hff, hf.weyl ha hx σ hs L hn hw hv, map_smul, map_smul, smul_eq_mul] at ht
  rw [H.form_apply, L.form_apply, map_zsmul, mul_smul_comm]
  congr 1
  apply mul_left_cancel₀ (zpow_ne_zero ((d:ℤ)-i) ha)
  rw [ht, ← mul_assoc, ← zpow_add₀ ha, sub_add_cancel, zpow_natCast]

end Form

section Transport

variable [∀ i, Module R (N i)] {b : CupOp R N} {f : ∀ i, M i ≃ₗ[R] N i}
  (hf : c.Maps b (fun i => f i))
include hf

lemma Maps.weyl_equiv (hw : c.Weyl d x i w) :
    b.Weyl d (f 2 x) i
      ((f _).toLinearMap.comp (w.comp (f i).symm.toLinearMap)) := by
  intro n r hr h z hz
  obtain ⟨z,rfl⟩ := (f _).surjective z
  have hz' : c.Primitive d x n z := by
    unfold Primitive
    apply (f _).injective
    rw [hf.powMul, hz.powMul, map_zero]
  simp only [← hf.powMul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, hw n r hr h z hz', map_smul]

lemma Maps.exists_lefForm_equiv [Module.Finite R (M 0)]
    (hn : ∀ j, j < 0 → Subsingleton (M j))
    {B : M i →ₗ[R] M i →ₗ[R] R} (hB : c.LefForm d x i B) :
    ∃ C, b.LefForm d (f 2 x) i C ∧ ∀ z z', C (f i z) (f i z') = B z z' := by
  have ⟨L,w,hw,_⟩ := hB
  have H := L.of_maps hf (fun j => (f j).bijective)
  have hC : b.LefForm d (f 2 x) i _ := ⟨H, _, hf.weyl_equiv hw, rfl⟩
  refine ⟨_, hC, fun z z' => ?_⟩
  have m : c.Maps b (fun i => (f i).toLinearMap.toAddMonoidHom) := hf
  simpa using m.lefForm (a := 1) one_ne_zero (by simp) (RingEquiv.refl R)
    (fun j r u => (f j).map_smul r u) (f 0).bijective hn hB hC z z'

end Transport

end CupOp
end OAI.NumberTheory.Transcendence
