module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactPull

/-!
# Direct sums, splits
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH
open Groups

variable {B : L.Base} {m n k I : Type} {d : I → Type}

namespace Strand

variable [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  [Fintype k]

def Split (f : Strand B m n) : Prop :=
  ∃ g : Strand B n m, g.b * f.b = 1 ∧ g.d * f.d = 1

omit [Fintype m] in
lemma Split.comp {f : Strand B n k} {g : Strand B m n} (hf : f.Split) (hg : g.Split) :
    (f.comp g).Split := by
  obtain ⟨x,xb,xd⟩ := hf
  obtain ⟨y,yb,yd⟩ := hg
  refine ⟨y.comp x, ?_, ?_⟩ <;> dsimp only [Strand.comp]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc x.b, xb, Matrix.one_mul, yb]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc x.d, xd, Matrix.one_mul, yd]

lemma split_iso (b : GL m ℤ) (d : GL m B.line.R) :
    Split ⟨b.val, d.val⟩ :=
  ⟨⟨b⁻¹.val,d⁻¹.val⟩, b.inv_mul, d.inv_mul⟩

lemma split_gauge (d : GL m B.line.R) :
    Split ⟨1, d.val⟩ :=
  split_iso 1 d

def rows (f : ∀ i, Strand B m (d i)) : Strand B m (Σ i, d i) :=
  ⟨blockRows (fun i => (f i).b), blockRows (fun i => (f i).d)⟩

end Strand

lemma SplitMany.comp [DecidableEq m] [DecidableEq n] [Fintype n] [Fintype I]
    [∀ i, Fintype (d i)] {f : ∀ i, Strand B n (d i)} {g : Strand B m n}
    (hf : SplitMany f) (hg : g.Split) :
    SplitMany (fun i => (f i).comp g) := by
  obtain ⟨x,xb,xd⟩ := hf
  obtain ⟨y,yb,yd⟩ := hg
  refine ⟨fun i => y.comp (x i), ?_, ?_⟩
  · simp only [Strand.comp, Matrix.mul_assoc, ← Matrix.mul_sum]
    simp_rw [← Matrix.mul_assoc _ _ g.b, ← Matrix.sum_mul, xb, Matrix.one_mul, yb]
  · simp only [Strand.comp, Matrix.mul_assoc, ← Matrix.mul_sum]
    simp_rw [← Matrix.mul_assoc _ _ g.d, ← Matrix.sum_mul, xd, Matrix.one_mul, yd]

variable [DecidableEq m] [Fintype I] [∀ i, Fintype (d i)]

lemma SplitMany.split {f : ∀ i, Strand B m (d i)} (hf : SplitMany f) :
    (Strand.rows f).Split := by
  obtain ⟨g,hb,hd⟩ := hf
  exact ⟨⟨blockCols (fun i => (g i).b), blockCols (fun i => (g i).d)⟩,
    (blockCols_mul_blockRows ..).trans hb, (blockCols_mul_blockRows ..).trans hd⟩

lemma SplitMany.unit {s : Strand B m n} [Fintype n] :
    SplitMany (m := fun _ : Unit => n) (fun _ => s) ↔ s.Split := by
  constructor
  · rintro ⟨g,h⟩
    exact ⟨g (), by simpa using h⟩
  · rintro ⟨g,h⟩
    exact ⟨fun _ => g, by simpa⟩

variable [DecidableEq I] [∀ i, DecidableEq (d i)]

namespace Journey

def iSum (K : ∀ i, Journey B (d i)) : Journey B (Σ i, d i) where
  mon p := blockDiagonal' (fun i => (K i).mon p)
  P r := glBlock (fun i => (K i).P r)

variable {K : ∀ i, Journey B (d i)}

lemma travels_iSum (h : ∀ i, (K i).Travels) :
    (iSum K).Travels := by
  intro p r
  dsimp only [iSum]
  rw [glBlock_val, glBlock_val, blockDiagonal'_map _ _ (map_zero _), ← blockDiagonal'_mul]
  exact congrArg _ (funext fun i => h i p r)

lemma connects_iSum [Fintype m] {J : Journey B m}
    {s : ∀ i, Strand B m (d i)} (h : ∀ i, (s i).Connects J (K i)) :
    (Strand.rows s).Connects J (iSum K) := by
  intro r
  change (glBlock _).val * blockRows (fun i => (s i).b.map (algebraMap ℤ ℂ))
    = blockRows (fun i => (s i).d.map r.evR) * _
  refine blockOut_ext fun i => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, glBlock_val,
    blockOut_blockDiagonal', Matrix.mul_assoc, blockOut_blockRows, blockOut_blockRows, h]

variable {N : ∀ i, Potential B (d i)}

def diagConn (N : ∀ i, Potential B (d i)) : Potential B (Σ i, d i) :=
  fun r => blockDiagonal' (fun i => N i r)

omit [∀ i, DecidableEq (d i)] in
lemma hasD_diag {G G' : ∀ i, Route B → Matrix (d i) (d i) ℂ}
    (h : ∀ i, HasD (G i) (G' i)) :
    HasD (diagConn G) (diagConn G') := by
  rw [HasD.matrix]
  rintro ⟨i,a⟩ ⟨j,b⟩
  by_cases e : i = j
  · subst j
    simpa [diagConn] using HasD.matrix.mp (h i) a b
  · simp only [diagConn, blockDiagonal'_apply, dite_eq_right e]
    exact fun _ => hasDerivAt_const _ _

lemma runs_iSum (h : ∀ i, (K i).Runs (N i)) :
    (iSum K).Runs (diagConn N) := by
  refine (hasD_diag (fun i => (h i).hasD)).replace (fun _ => rfl) (fun r => ?_)
  dsimp only [diagConn, iSum]
  rw [glBlock_val, ← blockDiagonal'_mul, ← blockDiagonal'_neg]
  rfl

omit [Fintype I] [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] in
lemma diag_conn (q : ℚ[X]) (M : ∀ i, Matrix (d i) (d i) ℚ[X]) (z) :
    blockDiagonal' (fun i => conn q (M i) z) = conn q (blockDiagonal' M) z := by
  rw [conn, blockDiagonal'_map _ _ (map_zero _), ← blockDiagonal'_smul]
  rfl

omit [∀ i, DecidableEq (d i)] in
lemma horizontal_diag {M : ∀ i, Potential B (d i)}
    {T : ∀ i, Matrix (d i) (d i) B.line.R}
    (h : ∀ i, Horizontal (N i) (M i) (T i)) :
    Horizontal (diagConn N) (diagConn M) (blockDiagonal' T) := by
  refine (hasD_diag (fun i => (h i).hasD)).replace (fun r =>
    (blockDiagonal'_map _ _ (map_zero _)).symm) (fun r => ?_)
  dsimp only [diagConn]
  rw [blockDiagonal'_map _ _ (map_zero _), ← blockDiagonal'_mul,
    ← blockDiagonal'_mul, ← blockDiagonal'_sub]
  rfl

lemma regular_diag (h : ∀ i, Regular (N i)) : Regular (diagConn N) := by
  choose q hq M T ht using h
  let p := ∏ i, q i
  have hp : InvDenom B p := by
    constructor
    · unfold p
      rw [eval_prod]
      exact Finset.prod_eq_one (fun i _ => (hq i).zero)
    · intro z
      unfold p
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => (hq i).nonzero z)
  choose a ha using fun i =>
    show q i ∣ p from Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let L (i) := a i • M i
  have e (i) : reciprocal B p (L i) = reciprocal B (q i) (M i) := by
    funext r
    have := hp.nonzero r.x
    rw [ha i, map_mul] at this
    rw [reciprocal_eq, reciprocal_eq, ha i]
    rw [show L i = _ • _ from rfl, conn_scale _ _ _ _ (right_ne_zero_of_mul this)]
  have hz : reciprocal B p (blockDiagonal' L) =
      diagConn (fun i => reciprocal B p (L i)) := by
    funext r
    rw [reciprocal, ← diag_conn, ← blockDiagonal'_smul]
    rfl
  refine ⟨p,hp,blockDiagonal' L, glBlock T,?_⟩
  rw [glBlock_val, hz, funext e]
  exact horizontal_diag ht

end Journey
end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
