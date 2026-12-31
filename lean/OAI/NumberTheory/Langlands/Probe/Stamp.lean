module

public import OAI.NumberTheory.Langlands.Euler.Grid
public import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Finite.Sum

/-!
# Interpolative stamp, rectangular gluing
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open Euler MvPolynomial

variable {ι κ G : Type}

/-- Common polynomial formula for level data `f` and parametric value `g`.
This matches the charge field of a view. -/
def Stamp (d : ι → ℕ) (emb : G → ℂ) (f : (ι → G) → ℂ)
    (S : Set (ι → ℂ)) (g : (ι → ℂ) → ℂ) : Prop :=
  ∃ p : MvPolynomial ι ℂ, (∀ i, p.degreeOf i ≤ d i) ∧
    (∀ x, f x = eval (emb ∘ x) p) ∧ ∀ z ∈ S, g z = eval (-z) p

namespace Stamp

variable {d : ι → ℕ} {e : κ → ℕ}

/-- Slice data are determined on a grid. This first lemma handles
comparing a slice to any level data via the stamp. -/
lemma slice [Finite ι] [DecidableEq ι]
    {emb : G → ℂ} {f : (ι → G) → ℂ} {S g}
    (h : Stamp d emb f S g)
    {r : (ι → ℂ) → ℂ} (hr : Separate d (fun _ => id) r)
    (x : ∀ i, Fin (d i + 1) → G) (hx : ∀ i, Function.Injective (emb ∘ x i))
    (eq : ∀ j : BoxPt d,
      f (fun i => x i (j i)) = r (fun i => emb (x i (j i)))) :
    (∀ u, f u = r (emb ∘ u)) ∧ ∀ z ∈ S, g z = r (-z) := by
  obtain ⟨p,pd,a,b⟩ := h
  have sep : Separate d (fun _ => id) (eval · p) := separate_eval _ (mem_subbox.mpr pd)
  rw [← sep.ext hr (fun i => emb ∘ x i) hx (fun j => (a _).symm.trans (eq j))]
  exact ⟨a,b⟩

/-- Comparing a slice via the parametric values. -/
lemma slice' [Finite ι] [DecidableEq ι]
    {emb : G → ℂ} {f : (ι → G) → ℂ} {S g}
    (h : Stamp d emb f S g)
    {r : (ι → ℂ) → ℂ} (hr : Separate d (fun _ => id) r)
    (x : ∀ i, Fin (d i + 1) → ℂ) (hx : ∀ i, Function.Injective (x i))
    (mem : ∀ j : BoxPt d, (fun i => x i (j i)) ∈ S)
    (eq : ∀ j : BoxPt d, g (fun i => x i (j i)) = r (fun i => -x i (j i))) :
    (∀ u, f u = r (emb ∘ u)) ∧ ∀ z ∈ S, g z = r (-z) := by
  obtain ⟨p,pd,a,b⟩ := h
  have sep : Separate d (fun _ => id) (eval · p) := separate_eval _ (mem_subbox.mpr pd)
  rw [← sep.ext hr (fun i j => -x i j) (fun i => neg_injective.comp (hx i))
    (fun j => (b _ (mem j)).symm.trans (eq j))]
  exact ⟨a,b⟩

section

variable [DecidableEq ι] [DecidableEq κ]
    {r : (ι ⊕ κ → ℂ) → ℂ}
    (hr : Separate (Sum.elim d e) (fun _ => id) r)
include hr

lemma inl (y : κ → ℂ) : Separate d (fun _ => id) (fun x => r (Sum.elim x y)) := by
  intro i x
  obtain ⟨p,a,b⟩ := hr (.inl i) (Sum.elim x y)
  refine ⟨p,a,fun t => ?_⟩
  rw [← b t]
  apply congrArg r
  ext (j | j)
  · obtain rfl | ne := eq_or_ne j i
    · simp
    · simp [ne]
  · simp

lemma inr (x : ι → ℂ) : Separate e (fun _ => id) (fun y => r (Sum.elim x y)) := by
  intro i y
  obtain ⟨p,a,b⟩ := hr (.inr i) (Sum.elim x y)
  refine ⟨p,a,fun t => ?_⟩
  rw [← b t]
  apply congrArg r
  ext (j | j)
  · simp
  · obtain rfl | ne := eq_or_ne j i
    · simp
    · simp [ne]

end

variable [Finite ι] [Finite κ]

lemma interpolate
    (x : ∀ i, Fin (d i + 1) → ℂ) (y : ∀ i, Fin (e i + 1) → ℂ)
    (hx : ∀ i, Function.Injective (x i)) (hy : ∀ i, Function.Injective (y i))
    (f : BoxPt d → BoxPt e → ℂ) :
    ∃ p : MvPolynomial (ι ⊕ κ) ℂ, p ∈ subbox ℂ (Sum.elim d e) ∧
      ∀ j k, eval (Sum.elim (fun i => x i (j i)) (fun i => y i (k i))) p = f j k := by
  let grid : ∀ i, Fin (Sum.elim d e i + 1) → ℂ := Sum.rec x y
  let val : BoxPt (Sum.elim d e) → ℂ := fun h => f (fun i => h (.inl i)) (fun i => h (.inr i))
  have inj : ∀ i, Function.Injective (grid i) := Sum.rec hx hy
  refine ⟨_, interp_mem _ grid val, fun j k => ?_⟩
  have eq : Sum.elim (fun i => x i (j i)) (fun i => y i (k i)) =
      fun i => grid i ((Sum.rec j k : BoxPt (Sum.elim d e)) i) := by
    ext (_ | _) <;> rfl
  rw [eq, eval_interp inj]

/-- Glue two stamps. The `bridge` array has outer levels (variables in `ι`)
and inner parameters (variables in `κ`). For each fixed outer level it
interpolates inner levels; then for each fixed inner parameter its own
interpolation gives final values. Thus the result is stamped on all variables.
The proof only needs a grid in outer levels and a grid of inner parameters. -/
lemma glue
    {emb : G → ℂ} {S : Set (ι → ℂ)} {T : Set (κ → ℂ)}
    {f : (ι ⊕ κ → G) → ℂ} {U : Set (ι ⊕ κ → ℂ)} {g : (ι ⊕ κ → ℂ) → ℂ}
    (dom : ∀ z ∈ U, z ∘ Sum.inl ∈ S ∧ z ∘ Sum.inr ∈ T)
    (bridge : (ι → G) → (κ → ℂ) → ℂ)
    (inner : ∀ x, Stamp e emb (fun y => f (Sum.elim x y)) T (bridge x))
    (outer : ∀ w ∈ T, Stamp d emb (bridge · w) S (fun z => g (Sum.elim z w)))
    (x : ∀ i, Fin (d i + 1) → G) (hx : ∀ i, Function.Injective (emb ∘ x i))
    (y : ∀ i, Fin (e i + 1) → ℂ) (hy : ∀ i, Function.Injective (y i))
    (mem : ∀ j : BoxPt e, (fun i => y i (j i)) ∈ T) :
    Stamp (Sum.elim d e) emb f U g := by
  classical
  let a (j : BoxPt d) := fun i => x i (j i)
  let b (k : BoxPt e) := fun i => y i (k i)
  obtain ⟨p,pd,pe⟩ := interpolate _ (fun i t => -y i t) hx
    (fun i => neg_injective.comp (hy i)) (fun j k => bridge (a j) (b k))
  have sep : Separate (Sum.elim d e) (fun _ => id) (eval · p) := separate_eval _ pd
  have grid (u : ι → G) (k : BoxPt e) :
      bridge u (b k) = eval (Sum.elim (emb ∘ u) (-(b k))) p :=
    ((outer (b k) (mem k)).slice (inl sep (-(b k))) x hx
      (fun j => (pe j k).symm)).1 u
  have left := fun u => (inner u).slice' (inr sep (emb ∘ u)) y hy mem (grid u)
  have right := fun w hw => (outer w hw).slice (inl sep (-w)) x hx
    (fun j => (left (a j)).2 w hw)
  refine ⟨p, mem_subbox.mp pd, fun z => ?_, fun z hz => ?_⟩
  · have h := (left (z ∘ Sum.inl)).1 (z ∘ Sum.inr)
    rwa [show Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z by ext (_|_) <;> rfl,
      show Sum.elim (emb ∘ (z ∘ Sum.inl)) (emb ∘ (z ∘ Sum.inr)) = emb ∘ z by
        ext (_|_) <;> rfl] at h
  · have h := (right _ (dom z hz).2).2 _ (dom z hz).1
    rwa [show Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z by ext (_|_) <;> rfl,
      show Sum.elim (-(z ∘ Sum.inl)) (-(z ∘ Sum.inr)) = -z by ext (_|_) <;> rfl] at h

end Stamp

variable [Finite ι]

/-- Interpolate values on the natural grid, then evaluate at minus the
parameter. -/
def palette (d : ι → ℕ) (z : ι → ℂ) : (BoxPt d → ℂ) →ₗ[ℂ] ℂ :=
  (aeval (-z)).toLinearMap.comp (natInterp d)

omit [Finite ι] in
lemma palette_apply (d : ι → ℕ) (z : ι → ℂ) (f) :
    palette d z f = eval (-z) (natInterp d f) := by
  rw [palette, LinearMap.comp_apply, AlgHom.toLinearMap_apply, aeval_eq_eval]

variable {d : ι → ℕ}

lemma Stamp.formula [NatCast G] {emb : G → ℂ} {f : (ι → G) → ℂ} {S g}
    (h : Stamp d emb f S g) (cast : ∀ n : ℕ, emb n = n) {z} (hz : z ∈ S) :
    g z = palette d z (fun j => f (fun i => ((j i : ℕ) : G))) := by
  obtain ⟨p,d',a,b⟩ := h
  simp only [palette_apply, a, Function.comp_def, cast, natInterp_eval (mem_subbox.mpr d')]
  exact b z hz

open scoped Classical in
/-- Interpolation weight. -/
def tint (d : ι → ℕ) (z : ι → ℂ) (j : BoxPt d) : ℂ :=
  palette d z (Pi.single j 1)

omit [Finite ι] in
lemma palette_sum [Fintype (BoxPt d)] (z : ι → ℂ) (f : BoxPt d → ℂ) :
    palette d z f = ∑ j, tint d z j * f j := by
  classical
  conv => lhs; rw [show f = ∑ j, f j • (Pi.single j 1 : BoxPt d → ℂ) by
    ext i; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul, mul_comm, tint]

lemma palette_map (q : ℂ →+* ℂ) (z : ι → ℂ) (f : BoxPt d → ℂ) :
    q (palette d z f) = palette d (q ∘ z) (q ∘ f) := by
  classical
  rw [palette_apply, palette_apply, map_eval,
    show q ∘ (-z) = -(q ∘ z) from _root_.funext fun _ => map_neg q _]
  congr 1
  refine ext_natGrid ?_ (natInterp_mem ..) (fun j => ?_)
  · rw [mem_subbox]
    intro i
    rw [degreeOf_def, degrees_map_of_injective _ q.injective, ← degreeOf_def]
    exact mem_subbox.mp (natInterp_mem ..) i
  · rw [eval_natInterp]
    have e := map_eval q (fun i => (j i : ℕ)) (natInterp d f)
    rw [eval_natInterp] at e
    simpa only [Function.comp_def, map_natCast] using e.symm

lemma tint_map (q : ℂ →+* ℂ) (z : ι → ℂ) (j : BoxPt d) :
    q (tint d z j) = tint d (q ∘ z) j := by
  classical
  rw [tint, tint, palette_map]
  congr 1
  ext
  simp [Pi.single_apply, apply_ite]

end OAI.NumberTheory.Langlands.Probe
