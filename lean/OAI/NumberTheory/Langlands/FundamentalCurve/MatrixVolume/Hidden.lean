module
import Mathlib.Analysis.Calculus.FDeriv.Prod

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Flow
public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Force

/-! Flat slice and its limiting frame. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume

open Matrix Set Filter Topology
open scoped Analysis.Langlands.Frobenius BlockNorm ComplexOrder

variable {n : ℕ} {ι κ τ : Type} {A : StarSubalgebra ℝ (Mat n)}

variable {a : ℝ} {V : Volume n} {D E : Sq n ι} {x y : ι → Mat n}


open Discrete

lemma Discrete.Evolution.time_at {X S : Type} [NormedAddCommGroup X] [Fintype κ]
    {u : Ultrafilter S} {N : S → κ → ℕ} {f : S → X → (κ → ℕ) → ℝ}
    (E : Evolution (u : Filter S) N f) (x : X) {t b}
    (ht : t ∈ Ico (0:ℝ) 1) (hd : HasDerivAt (fun z => limit u N f (x,z)) b t)
    (c : κ → ℝ)
    (hc : ∀ p, Approx (u : Filter S) N p t → ∀ j,
      Tendsto (fun s => difference (f s x) (N s) (p s) j) u (𝓝 (c j))) :
    b = ∑ j, c j := by
  let g := fun s (_ : ℝ) => f s x
  have E' : Evolution (u : Filter S) N g := by
    refine ⟨E.big, fun _ => E.bound x, fun r => ⟨0,le_rfl,Eventually.of_forall ?_⟩, ?_⟩
    · intros; simp [g]
    · intro r
      obtain ⟨C,hC,h⟩ := E.diff ‖x‖
      exact ⟨C,hC,h.mono fun _ hs _ _ => hs x le_rfl⟩
  have hh := HasFDerivAt.comp (f := Prod.snd) ((0:ℝ),t) hd.hasFDerivAt hasFDerivAt_snd
  have h := E'.time_derivative ht hh c hc
  simpa using h

namespace Hidden

def u : Ultrafilter ℕ := Ultrafilter.of atTop
def N (k : ℕ) : Unit → ℕ := fun _ => k

lemma big (i : Unit) : Tendsto (fun k => N k i) u atTop :=
  tendsto_id.mono_left (Ultrafilter.of_le _)

variable (L : Laws A a V) (hx : Column A x)

def embed (hx : Column A x) : Frame A ι :=
  {κ := Unit, X := col x, Y := 0, hx := hx.col, hy := Herm.zero}

def copies (x : ι → Mat n) (k : ℕ) (p : Unit → ℕ) : Rect n ι (Copies p) :=
  of fun i _ => (Real.sqrt k)⁻¹ • x i

lemma over (hx : Column A x) (k) (p) : Over A (copies x k p) :=
  fun i _ => A.toSubmodule.smul_mem _ (hx i)

lemma herm_base : Herm A (base a κ) := by
  classical
  have h : base a κ = (1/a) • (1 : Sq n κ) := by
    ext i j : 1
    by_cases he : i = j <;> simp [base,he,one_apply,diagVal]
  rw [h]
  exact Herm.one.smul _

def frame (hx : Column A x) (a : ℝ) (k : ℕ) (p : Unit → ℕ) : Frame A ι where
  κ := Copies p
  X := copies x k p
  Y := base a _
  hx := over hx k p
  hy := herm_base

lemma frame_mat (d : space A ι) (k : ℕ) (p) :
    ((frame hx a k p).apply d).val =
      ((Rows.plain n ι).run (N k) p).mat a ((embed hx).apply d).val := by
  change hidden a d.val (copies x k p) = Rows.mat _ _ (attach d.val (col x) 0)
  ext (i|i) (j|j) : 1 <;>
    simp [hidden,attach,copies,Rows.mat,Rows.run,Rows.join,Rows.plain,Rows.many,
      Ticket.map,Ticket.basic,diagVal,col,N]
  classical
  by_cases he : i = j <;> simp [base,he,diagVal]

variable [Fintype ι]

def flow (L : Laws A a V) (ι : Type) [Fintype ι] :=
  Flow.plain ι L u N big

def g (L : Laws A a V) (hx : Column A x) (z : space A ι × ℝ) :=
  (flow L ι).f ((embed hx).apply z.1,z.2)

lemma lip : LocallyLipschitz (g L hx) :=
  (flow L ι).lip.comp (((embed hx).lip_apply.comp LipschitzWith.prod_fst.locallyLipschitz).prodMk
    LipschitzWith.prod_snd.locallyLipschitz)

variable {p : ℕ → Unit → ℕ} {s : ℝ}

lemma lim (hs : s ∈ Icc (0:ℝ) 1) (hp : Approx (u : Filter ℕ) N p s)
    (d : space A ι) (d' : ℕ → space A ι) (hd : Tendsto d' u (𝓝 d)) :
    Tendsto (fun k => (frame hx a k (p k)).eval V (d' k)) u (𝓝 (g L hx (d,s))) := by
  simp only [Frame.eval,frame_mat]
  exact (flow L ι).evolution.tendsto hs hp (((embed hx).lip_apply.continuous.tendsto _).comp hd)

open Classical in
def loss (L : Laws A a V) (hx : Column A x) (s : ℝ) (d : space A ι) (y : ι → Mat n) (t : ℝ) :=
  if hy : Column A y then
    t * g L hx (d,s) - g L hx.pad ((Frame.probe hy a t).apply d,s)
  else 0

include L in
lemma loss_frame (k p) (d : space A ι) (hy : Column A y) (t) :
    (frame hx a k p).loss V a d y t =
      t * (frame hx a k p).eval V d -
        (frame hx.pad a k p).eval V ((Frame.probe hy a t).apply d) := by
  unfold Frame.loss Volume.loss Frame.eval
  congr 1
  let e := ((Equiv.sumAssoc ι (Copies p) Unit).trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm ..))).trans (Equiv.sumAssoc ..).symm
  refine Eq.trans ?_ (L.perm e (herm ((frame hx.pad a k p).apply ((Frame.probe hy a t).apply d))))
  refine congrArg V.v ?_
  change augment _ (hidden _ _ (copies _ _ _)) _ _ =
    (hidden _ (augment a d.val y t) (copies _ _ _)).submatrix e e
  ext ((i|i)|i) ((j|j)|j) : 1 <;> try rfl
  · change 0 = star ((Real.sqrt k)⁻¹ • (0 : Mat n))
    simp
  · change star (0 : Mat n) = (Real.sqrt k)⁻¹ • (0 : Mat n)
    simp

lemma lim_loss (hs : s ∈ Icc (0:ℝ) 1) (hp : Approx (u : Filter ℕ) N p s)
    (d : space A ι) (hy : Column A y) {y'} (hy' : ∀ k, Column A (y' k))
    (hy_lim : Tendsto y' u (𝓝 y)) (t) :
    Tendsto (fun k => (frame hx a k (p k)).loss V a d (y' k) t) u (𝓝 (loss L hx s d y t)) := by
  have hc : Continuous (fun y => augment a d.val y t) := by
    apply continuous_matrix
    rintro (i|i) (j|j) <;> simp [augment,attach] <;> fun_prop
  have hd : Tendsto (fun k => (Frame.probe (hy' k) a t).apply d) u
      (𝓝 ((Frame.probe hy a t).apply d)) :=
    tendsto_subtype_rng.mpr ((hc.tendsto y).comp hy_lim)
  rw [loss, dite_eq_left hy]
  exact (((lim L hx hs hp d _ tendsto_const_nhds).const_mul t).sub
    (lim L hx.pad hs hp _ _ hd)).congr (fun k => (loss_frame L hx _ _ d (hy' k) t).symm)

def limitFrame (L : Laws A a V) (hx : Column A x)
    (hs : s ∈ Icc (0:ℝ) 1) (hp : Approx (u : Filter ℕ) N p s) : LimFrame A a V ι where
  σ := ℕ
  F k := frame hx a k (p k)
  l := u
  f d := g L hx (d,s)
  loss := loss L hx s
  eval_lim d := lim L hx hs hp d _ tendsto_const_nhds
  loss_lim d _ hy t := lim_loss L hx hs hp d hy (fun _ => hy) tendsto_const_nhds t
  bound d := by
    obtain ⟨M,_,h⟩ := L.row_envelope (ι := ι ⊕ Unit)
      (Fintype.card ι + Fintype.card Unit) ‖((embed hx).apply d).val‖
    refine ⟨M,hp.le.mono fun k hk => ?_⟩
    rw [frame_mat]
    exact h ((Rows.bound_plain ..).run hk) le_rfl
  cont hy t := by
    simp only [loss, dite_eq_left hy]
    exact (continuous_const.mul ((lip L hx).continuous.comp
      (continuous_id.prodMk continuous_const))).sub ((lip L hx.pad).continuous.comp
      ((Frame.probe hy a t).lip_apply.continuous.prodMk continuous_const))

end Hidden
end OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume
