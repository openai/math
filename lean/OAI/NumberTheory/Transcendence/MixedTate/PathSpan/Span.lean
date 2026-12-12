module

public import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Depth
public import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.IndepSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Degree
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Spanning via arithmetic interpolation

Here we assemble the path-spanning theorem from the following inputs:
the analytic path frames (AtlasExistence), independence in a single
analytic coordinate, and the arithmetic interpolation theorem.

At depth d, assuming all tests at lower depth are reached, sample tests belong
to the span by the path construction. We now interpolate them. The independence
hypothesis ensures applicability of arithmetic interpolation, after we promote
it to independence for a product grid. At each step we free one more vertex
and edge; probing their effect by a functional uses a polynomial test,
affine in the second low label. Thus all tests are reached.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.PathSpan

open Interpolation NumberField

section ProductGrid
open MvPolynomial (aeval X C)

/-- Extend from a product of dense sets (Zariski) to arbitrary points. -/
lemma product_grid {W I Y : Type} [Fintype W] (O : Set ℂ)
    (r : ℂ → I → ℂ)
    (h : ∀ q : MvPolynomial I ℂ, (∀ z ∈ O, aeval (r z) q = 0) →
      ∀ t : I → ℂ, aeval t q = 0)
    (index : Y → W × I) (p : MvPolynomial Y ℂ)
    (hp : ∀ z : W → ℂ, (∀ w, z w ∈ O) →
      aeval (fun i => r (z (index i).1) (index i).2) p = 0)
    (x : W → I → ℂ) :
    aeval (fun i => x (index i).1 (index i).2) p = 0 := by
  classical
  suffices ∀ s : Finset W, ∀ x : W → I → ℂ, (∀ w ∉ s, ∃ z ∈ O, r z = x w) →
      aeval (fun i => x (index i).1 (index i).2) p = 0 from this .univ x (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    choose z hz e using fun w => hx w (Finset.notMem_empty _)
    rw [← funext e]
    exact hp z hz
  | @insert w s _ ih =>
    intro x hx
    let v (i : Y) := if (index i).1 = w then X (index i).2
      else C (x (index i).1 (index i).2)
    have compose (t : I → ℂ) :
        aeval t (aeval v p) =
          aeval (fun i => Function.update x w t (index i).1 (index i).2) p := by
      rw [← AlgHom.comp_apply]
      congr 1
      ext i
      by_cases e : (index i).1 = w <;> simp [v,e]
    have vanish (z) (hz : z ∈ O) : aeval (r z) (aeval v p) = 0 := by
      rw [compose]
      apply ih
      intro a ha
      by_cases e : a = w
      · exact ⟨z,hz,by simp [e]⟩
      rw [Function.update_of_ne e]
      exact hx a (by simp [ha,e])
    have t := h _ vanish (x w)
    rw [compose] at t
    simpa using t

end ProductGrid

variable {F J : Type} [Field F] [NumberField F] (A : Family) (d : ObsData F J)

section Grid

def disk (F : Type) [Field F] : Set (Arch F) := {z | ∀ w, z w ∈ halfDisk}

lemma disk_open : IsOpen (disk F) := by
  simp only [disk, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun w => Metric.isOpen_ball.preimage (continuous_apply w)

def archHigh (N : ℕ) (z : Arch F) (i : High F N) :=
  (A (2*N+1)).fn i.2 (z i.1)

def gridIndex (N : ℕ) : GridIdx F (High F N) → InfinitePlace F × Fiber (N-1)
  | .inl (b,c,w) => (w, .inl (b,c))
  | .inr (w,k) => (w, .inr k)

lemma grid_indep (indep : Independence) (N : ℕ) :
    AlgebraicIndependent ℂ (fun i (z : disk F) => grid (archHigh A N) z.val i) := by
  rw [algebraicIndependent_iff]
  intro p hp
  apply MvPolynomial.funext
  intro y
  let x (w : InfinitePlace F) (i : Fiber (N-1)) :=
    match i with
    | .inl (b,c) => y (.inl (b,c,w))
    | .inr k => y (.inr (w,k))
  have e : y = fun i => x (gridIndex N i).1 (gridIndex N i).2 := by
    funext i
    cases i <;> rfl
  rw [map_zero, ← MvPolynomial.aeval_eq_eval, e]
  apply product_grid halfDisk (record (A (2*N+1)) (N-1)) ((indep ..).2 _ (by omega))
  intro z hz
  let B := MvPolynomial.aeval (R := ℂ) (fun i (t : disk F) => grid (archHigh A N) t.val i)
  let f : (disk F → ℂ) →ₐ[ℂ] ℂ := Pi.evalAlgHom _ _ ⟨z,hz⟩
  convert show (f.comp B) p = 0 by rw [AlgHom.comp_apply, show B p = 0 from hp, map_zero] using 2
  ext i
  rw [AlgHom.comp_apply]
  simp only [B, MvPolynomial.aeval_X]
  cases i <;> rfl

omit [NumberField F] in
lemma grid_cont (indep : Independence) (N : ℕ) :
    ContinuousOn (archHigh A N) (disk F) := by
  rw [continuousOn_pi]
  intro i
  exact ((indep _ _).1 i.2 (by omega)).comp (continuous_apply i.1).continuousOn
    (fun _ hz => hz _)

end Grid

variable {N : ℕ}

lemma vertex_deg {f : Lo J → Score F J} {k} (hf : DegreeLE k f) :
    DegreeLE (N+k) (fun x => vertex N x (f x)) := by
  simp only [vertex, LinearMap.sum_apply]
  have aux (i : ℕ) : DegreeLE (i+k) (fun x => (lamp N x ^ i) (f x)) := by
    induction i with
    | zero => simpa only [zero_add,pow_zero,Module.End.one_apply]
    | succ i ih =>
      simp only [pow_succ', Module.End.mul_apply]
      rw [show i+1+k = 1+(i+k) by omega]
      exact DegreeLE.bilinear (lamp N) DegreeLE.id ih
  exact DegreeLE.sum fun i hi =>
    (aux i).mono (by have := Finset.mem_range.mp hi; omega)

lemma sample_deg (l : List F) :
    ∃ k, DegreeLE k (fun x => sample N A d x l) := by
  induction l with
  | nil =>
    simp only [sample, test]
    exact ⟨N+0, vertex_deg (.const _)⟩
  | cons u l ih =>
    obtain ⟨k,hk⟩ := ih
    simp only [sample]
    exact ⟨N+k, vertex_deg
      ((hk.pre (DegreeLE.id.add (.const _))).post (prepend _))⟩

structure Toolbox (F J : Type) [Field F] [NumberField F] (N : ℕ) where
  A : Family
  d : ObsData F J
  σ : F →+* ℂ
  extend : ∀ k (p : Lo J × Edge F J N → ℂ), DegreeLE k p →
    (∀ x, DegreeLE 1 (fun e => p (x,e))) →
    (∀ u, Contracts σ u → p (d.log u, jump N A d u) = 0) →
    ∀ z, p z = 0

def toolbox [IsTotallyComplex F] (arith : ArithmeticInterpolation) (indep : Independence)
    (A : Family) (d : ObsData F J) (hd : d.Spans) (N : ℕ) (w : InfinitePlace F) :
    Toolbox F J N where
  A := A
  d := d
  σ := w.embedding
  extend k p hp he hs := by
    let f (t : (Lo J × Lo J) × (High F N → ℂ)) := p (t.1.1,t.1.2,t.2)
    suffices ∀ t, f t = 0 by
      rintro ⟨a,b,c⟩
      exact this ((a,b),c)
    refine arith d.logHom hd (disk F) disk_open ?_ (archHigh A N)
      (grid_cont A indep N) (grid_indep A indep N) k f ?_ ?_ ?_
    · intro z hz i
      obtain ⟨ne,lt⟩ := half_norm (hz i)
      exact ⟨ne,fun e => by simp [e] at lt⟩
    · exact hp.pre ((DegreeLE.fst.pre .fst).prodMk ((DegreeLE.snd.pre .fst).prodMk .snd))
    · intro a r
      exact (he a).pre (DegreeLE.id.prodMk (.const r))
    · intro a b e hz
      have t := hs a ⟨a.ne_zero,(half_norm (hz w)).2⟩
      rw [jump, ← e, add_sub_cancel_left] at t
      exact t

namespace Toolbox

variable (T : Toolbox F J N)

def Samples (φ : Score F J →ₗ[ℂ] ℂ) (x : Lo J) (n : ℕ) : Prop :=
  ∀ l : List F, l.length = n → (∀ u ∈ l, Contracts T.σ u) →
    φ (sample N T.A T.d x l) = 0

lemma start (φ : Score F J →ₗ[ℂ] ℂ) (n : ℕ)
    (h : ∀ p, Contracts T.σ p → T.Samples φ (T.d.log p) n) (x : Lo J) : T.Samples φ x n := by
  intro l len hl
  obtain ⟨k,hk⟩ := sample_deg (N := N) T.A T.d l
  exact T.extend k (fun z => φ (sample N T.A T.d z.1 l))
    ((hk.pre .fst).post φ) (fun _ => by dsimp only; exact .const _) (fun u hu => h u hu l len hl) (x,0)

lemma step {φ : Score F J →ₗ[ℂ] ℂ} {x : Lo J} {n} (h : T.Samples φ x (n+1))
    (e : Edge F J N) (y : Lo J) :
    T.Samples (φ ∘ₗ vertex N x ∘ₗ prepend e) y n := by
  intro l len hl
  let p (z : Lo J × Edge F J N) :=
    φ (vertex N x (prepend z.2 (sample N T.A T.d (x + z.1) l)))
  suffices ∀ z, p z = 0 by
    have hy := this (y-x,e)
    dsimp only [p] at hy
    rw [add_sub_cancel] at hy
    exact hy
  obtain ⟨k,hk⟩ := sample_deg (N := N) T.A T.d l
  refine T.extend (1+k) p ?_ ?_ ?_
  · exact ((DegreeLE.bilinear prepend DegreeLE.snd
      (hk.pre ((DegreeLE.const _).add .fst))).post _).post _
  · intro a
    dsimp only [p]
    exact ((DegreeLE.bilinear (e := 0) prepend DegreeLE.id (.const _)).post _).post _
  · intro u hu
    have s := h (u::l) (by simp [len]) (by simpa [hu])
    rw [sample] at s
    exact s

lemma test_vanish (x : Lo J) (t : List (Edge F J N × Lo J)) (φ : Score F J →ₗ[ℂ] ℂ)
    (h : T.Samples φ x t.length) : φ (test x t) = 0 := by
  induction t generalizing x φ with
  | nil => simpa [sample] using h [] rfl (by simp)
  | cons a t ih =>
    obtain ⟨e,y⟩ := a
    rw [test]
    exact ih _ _ (T.step h e y)

theorem layer_span (hN : 0 < N) (n : ℕ) (hn : n ≤ N+1) :
    layer F J N n ≤ (T.A.frames F).span T.d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [layer_le]
    intro x t ht
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp ?_
    intro φ hφ
    apply T.test_vanish
    apply T.start
    intro p hp l len hl
    exact (Submodule.mem_dualAnnihilator _).mp hφ _
      (sample_mem T.A T.d hN T.σ p hp l hl (by omega)
        ((layer_mono (show l.length ≤ n by omega)).trans (ih (by omega))))

end Toolbox

theorem SpanningTheorem.assemblyStep (atlas : AtlasExistence) (indep : Independence)
    (arith : ArithmeticInterpolation) : SpanningTheorem := by
  intro F _ _ _
  let A : Family := fun n => (atlas n).some
  refine ⟨A.frames F, ?_⟩
  intro J d hd
  have one (w : List (Letter F J)) :
      Finsupp.single w 1 ∈ (A.frames F).span d := by
    let N := w.length + weight w + 1
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace F))
    exact (toolbox arith indep A d hd N v).layer_span (by omega) (w.length+1)
      (by omega) (single_mem_layer w (by omega))
  rw [eq_top_iff]
  intro v hv
  clear hv
  induction v using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add _ _ h g => exact Submodule.add_mem _ h g
  | single w c => simpa using Submodule.smul_mem _ c (one w)

end OAI.NumberTheory.Transcendence.MixedTate.PathSpan
