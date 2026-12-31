module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.VolumeDefs

/-!
# Matrix volume laws required of tape geometry
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm

variable {n : ℕ} {ι κ : Type}
variable (A : StarSubalgebra ℝ (Mat n)) (a : ℝ) (V : Volume n)

/-- Finite-step projection data: probe changes x → y; the probe's
residual weight t' plus exit weights sums to t. -/
structure Step [Fintype ι] (x y : ι → Mat n) (r : ℝ) where
  t : ℝ
  t' : ℝ
  t_pos : 0 < t
  t'_pos : 0 < t'
  k : ℕ
  w : Fin k → ℝ
  H : Sq n ι
  J : Fin k → Sq n ι
  mass : t' + ∑ j, w j = t
  herm_H : Herm A H
  herm_J : ∀ j, Herm A (J j)
  /-- Weighted matrix increments approximate the change in xx*,
  modulo traceless diagonal blocks. -/
  mean : ∃ E : Sq n ι, Herm A E ∧ ‖E‖ ≤ r ∧
    Same (t' • H + ∑ j, w j • J j) (sqr y - sqr x + E)
  /-- Joint comparison at arbitrarily small scales, with arbitrary
  additional passive vertices. -/
  bound : ∃ᶠ ε : ℝ in 𝓝[>] 0, ∀ {κ : Type} [Fintype κ]
    (D : Sq n (ι ⊕ κ)), Herm A D →
      ε * V.v (augment a D (Sum.elim x 0) (t/ε)) ≤
        ε * V.v (augment a (D + ε • attach H 0 0) (Sum.elim y 0) (t'/ε)) +
          (∑ j, w j * V.v (D + ε • attach (J j) 0 0)) +
          ε * r * envelope a D

abbrev Without (i : ι) := {j : ι // j ≠ i}

def delete (D : Sq n ι) (i : ι) : Sq n (Without i) :=
  D.submatrix Subtype.val Subtype.val

open Classical in
def base (κ : Type) : Sq n κ :=
  diagonal fun _ => diagVal a 1

def hidden (D : Sq n ι) (B : Rect n ι κ) :=
  attach D B (base a κ)

def cut (B : Rect n ι κ) (i : ι) : Rect n (Without i) κ :=
  B.submatrix Subtype.val id

def pad {τ : Type} (B : Rect n ι κ) : Rect n (ι ⊕ τ) κ :=
  of fun i j => (Sum.elim (fun k => B k j) 0 i)

structure Laws : Prop where
  n_pos : 0 < n
  pos : 0 < a
  perm {ι κ : Type} [Fintype ι] (e : κ ≃ ι) {D : Sq n ι} (h : Herm A D) :
    V.v (D.submatrix e e) = V.v D
  congr {ι : Type} [Fintype ι] {D E : Sq n ι} :
    Herm A D → Herm A E → Same D E → V.v D = V.v E
  empty {ι : Type} [IsEmpty ι] (D : Sq n ι) : V.v D = 1
  split {ι : Type} [Fintype ι] {D : Sq n ι} (h : Herm A D) {t : ℝ} (ht : 0 ≤ t) :
    V.v (augment a D 0 t) = t * V.v D
  range {ι : Type} [Fintype ι] {D : Sq n ι} (h : Herm A D) :
    0 ≤ V.v D ∧ V.v D ≤ ∏ i, max (width a D i) 0
  width_diff {ι : Type} [Fintype ι] {D : Sq n ι} (h : Herm A D)
      (i : ι) {s : ℝ} (hs : 0 ≤ s) :
    V.delta a D i s ≤ s * V.v (delete D i)
  homogeneous {ι : Type} [Fintype ι] {D : Sq n ι} (h : Herm A D)
      {s : ℝ} (hs : 0 < s) :
    V.v (s • D) = s ^ Fintype.card ι * V.v D
  scale (c : ℝ) (hc : 0 < c) :
    ∃ U : Mat n, U ∈ A ∧ U * star U = 1 ∧
      ∀ {ι : Type} [Fintype ι] {D : Sq n ι}, Herm A D →
      ∀ (x : ι → Mat n), (∀ i, x i ∈ A) → ∀ (t : ℝ),
        V.v (augment a D (fun i => Real.sqrt c • (x i * U)) (c*t)) =
          c * V.v (augment a D x t)
  lipschitz {ι : Type} [Fintype ι] :
    LocallyLipschitzOn {D | Herm A D} (V.v : Sq n ι → ℝ)
  step {ι : Type} [Fintype ι] (i : ι) (x y : ι → Mat n)
      (hx : ∀ j, x j ∈ A) (hy : ∀ j, y j ∈ A)
      (same : ∀ j ≠ i, x j = y j) (r : ℝ) (hr : 0 < r) :
    Nonempty (Step A a V x y r)
  two {ι : Type} [Fintype ι] {D : Sq n ι} (h : Herm A D)
      (x y : ι → Mat n) (hx : ∀ i, x i ∈ A) (hy : ∀ i, y i ∈ A)
      {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    u * V.v (augment a D x t) + t * V.v (augment a D y u) ≤
      t * u * V.v D + V.v (augment a (augment a D x t) (Sum.elim y 0) u)
  projection {ι : Type} [Fintype ι] {D : Sq n ι} (h : Herm A D) (i : ι)
      (x : ι → Mat n) (hx : ∀ j, x j ∈ A)
      {s t T : ℝ} (hs : 0 < s) (ht : 0 < t) (hT : t < T) :
    V.delta a (augment a D x T) (.inl i) s ≤
      (T-t) * V.delta a D i s + s * V.v (augment a (delete D i) (fun j => x j.val) t)
  overlap {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
      {D : Sq n ι} (h : Herm A D) (i : ι) (B : Rect n ι κ) (C : Rect n ι τ)
      (hB : ∀ j k, B j k ∈ A) (hC : ∀ j k, C j k ∈ A) {s : ℝ} (hs : 0 < s) :
    V.delta a (hidden a D B) (.inl i) s + V.delta a (hidden a D C) (.inl i) s ≤
      V.delta a D i s + s * V.v (hidden a (hidden a (delete D i) (cut B i)) (pad (cut C i)))

end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
