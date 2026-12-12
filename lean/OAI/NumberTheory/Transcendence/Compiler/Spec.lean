module

public import OAI.NumberTheory.Transcendence.Compiler.Actions
public import OAI.NumberTheory.Transcendence.Compiler.Packing
public import OAI.NumberTheory.Transcendence.Tensor.Sensor.Game

/-!
# Compiler interface

A version of the polynomial good and terminal operations, for the
single-gate version of the sensor principle. Criteria involve ordinary
finite samples: separation is measured by an interpolation bound;
packing by a plane covering bound. No regularity assumption on the
samples (in particular, no terminal packing grids) is needed.

Use `Strategy` like a `Game`; it suffices that terminal and good
witnesses appear in any state/memory dimensions. To absorb low-rank
corrections: see `Game.defeated.near`. Terminal witnesses themselves
allow no error; to pay for tiny perturbations one may of course
propagate them back to the stopping node that charges precision.

Additional API for `Game`, with transparent `lost` (input is just a
matrix; ports inferred).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open MatrixApprox
open Tensor.Sensor
open scoped Kronecker

namespace Tensor.Sensor.Game

variable {l cost t r : ℝ} {G : Game l cost}
  {A W C B A' W' C' B' : Type}
  [Fintype A] [Fintype W] [Fintype C] [Fintype B]
  [Fintype A'] [Fintype W'] [Fintype C'] [Fintype B']
  {K : Type} [Field K] [CharZero K]
  {M : Matrix (C × B) (A × W) K}

abbrev lost (G : Game l cost) (t r : ℝ) (M : Matrix (C × B) (A × W) K) : Prop :=
  G.defeated (p := ⟨A,W,C,B⟩) t r M

namespace lost

theorem transform (h : G.lost t r M)
    (c : Matrix C' C K) (b : Matrix B' B K)
    (a : Matrix A A' K) (w : Matrix W W' K) :
    G.lost t r ((c ⊗ₖ b) * M * (a ⊗ₖ w)) :=
  defeated.restrict (q := ⟨A',W',C',B'⟩) h ⟨a,w,c,b⟩

theorem warp (h : G.lost t r M) (L : Matrix C' C K) (R : Matrix A A' K) :
    G.lost t r (Compiler.warp L R M) := by
  classical
  rw [Compiler.warp_eq_kron]
  exact transform h _ _ _ _

theorem submatrix (h : G.lost t r M)
    (c : C' → C) (b : B' → B) (a : A' → A) (w : W' → W) :
    G.lost t r (M.submatrix (Prod.map c b) (Prod.map a w)) := by
  classical
  convert transform h
    (Matrix.of fun i j => if c i = j then 1 else 0)
    (Matrix.of fun i j => if b i = j then 1 else 0)
    (Matrix.of fun i j => if a j = i then 1 else 0)
    (Matrix.of fun i j => if w j = i then 1 else 0) using 1
  ext
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Prod.map, mul_ite, ite_mul]

theorem mono (h : G.lost t r M) {t' r' : ℝ} (ht : t' ≤ t) (hr : r' ≤ r) :
    G.lost t' r' M :=
  defeated.mono h ht hr

theorem map (h : G.lost t r M) {K' : Type} [Field K'] [CharZero K']
    (φ : K →+* K') : G.lost t r (M.map φ) :=
  defeated.map h φ

theorem add_rank (h : G.lost t r M) {r' d : ℝ} {X : Matrix (C × B) (A × W) K}
    (hx : LowRank d X) (hr : r' + d ≤ r) :
    G.lost t r' (M + X) :=
  defeated.add_rank h hx hr

theorem near {F : Type} [NormedField F] [CharZero F] {d a r' : ℝ}
    {X Y : Matrix (C × B) (A × W) F}
    (h : G.lost t r Y) (he : Near d a X Y) (hr : r' + d ≤ r) :
    ∃ Z, G.lost t r' Z ∧ MatSmall a (X - Z) :=
  defeated.near h he hr

end lost
end Tensor.Sensor.Game

namespace Compiler

open MumfordTate.L (layout)

structure Strategy (s : Setup) extends Game s.L s.cost where
  terminal {S Y M Y' M' D : Type}
    [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
    {W : S → D → ℂ}
    {E : Expansion W (Y' × M') (Y × M)} {t r : ℝ} :
    s.Terminal E → t ≤ 1 → r ≤ s.budget →
      toGame.lost t r (layout E.mat)
  good {S Y M Y' M' : Type}
    [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
    {A : Matrix (S × Y' × M') (S × Y × M) ℂ}
    {N : Matrix ((S × Y') × M') ((S × Y) × M) ℂ} {q r : ℝ} :
    s.Demonstration A q →
      Near r (-s.threshold q) N (layout A) →
        ¬ toGame.lost 0 r N

class Principle : Prop where
  strategy (s : Setup) : s.Valid → Nonempty (Strategy s)

theorem Strategy.terminal_of_expands {s : Setup} (G : Strategy s)
    {S Y M Y' M' D : Type}
    [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
    {W : S → D → ℂ} {A : Matrix (S × Y' × M') (S × Y × M) ℂ}
    {K : Kernel D (Y' × M') (Y × M)} {t r : ℝ} {n d : ℕ} {g : ℝ}
    (h : Expands W K A)
    (hs : (Fintype.card S : ℝ) ≤ Real.exp s.Λ * Fintype.card s.I * (s.k : ℝ) ^ s.b)
    (hy : (Fintype.card Y : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h)
    (hy' : (Fintype.card Y' : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h)
    (hk : K.LowDeg n) (hn : (n : ℝ) ≤ Real.exp s.Λ * s.k)
    (ha : Real.log K.size ^ 4 ≤ Real.log s.k)
    (hc : Samples.Covered d g W) (hd : d ≤ s.b)
    (hg : g * (s.k : ℝ) ^ d ≤ Real.exp (((s.b : ℝ) - s.Λ⁻¹) * Real.log s.k))
    (ht : t ≤ 1) (hr : r ≤ s.budget) :
    G.lost t r (layout A) := by
  obtain ⟨E, rfl, rfl⟩ := h.expansion
  exact G.terminal ⟨hs, hy, hy', ⟨n, hn, hk⟩, ha, ⟨d, hd, g, hg, hc⟩⟩ ht hr

/-! ## Orientation helper -/

def Kernel.transpose {D V U : Type} (K : Kernel D V U) : Kernel D U V where
  Tag := K.Tag
  ker t := (K.ker t).transpose

theorem Expands.transpose {S D V U : Type} {W : S → D → ℂ}
    {A : Matrix (S × V) (S × U) ℂ} {K : Kernel D V U}
    (h : Expands W K A) : Expands W K.transpose A.transpose := by
  obtain ⟨a, ha, he⟩ := h
  refine ⟨fun t => (a t).transpose, fun t i j n => (ha t j i n).symm, fun i j u v => ?_⟩
  change A (j,v) (i,u) = ∑ t, a t j i * MvPolynomial.eval (W i) (K.ker t v u)
  rw [he]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  by_cases e : a t j i = 0
  · simp only [e, zero_mul]
  · rw [ha t j i e]

theorem Kernel.LowDeg.transpose {D V U : Type} {K : Kernel D V U} {n : ℕ}
    (h : K.LowDeg n) : K.transpose.LowDeg n :=
  fun t u v => h t v u

@[simp] theorem Kernel.size_transpose {D V U : Type} (K : Kernel D V U) :
    K.transpose.size = K.size := rfl

end Compiler
end OAI.NumberTheory.Transcendence
