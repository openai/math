module
public import OAI.NumberTheory.ShaFiniteness.Gauge.Pad

/-!
# Reading out an extra row band
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Gauge.Pad
open Filter OAI.NumberTheory.RankCircuits NSA Growth

set_option synthInstance.maxSize 4096

open Pas
variable {R J : ℕ} {K : Type} [Field K]

def eye (j k : Fin R) : Matrix (Fin R) (Fin R) K :=
  Matrix.of fun a b => if a = j ∧ b = k then 1 else 0

private theorem left (j k : Fin R) (M : Matrix (Fin R × Fin J) (Fin R × Fin J) K) (a b t) :
    ((Port.fst.infM (eye j k) : Matrix (Fin R × Fin J) _ K) * M) (a,b) t =
      if a = j then M (k,b) t else 0 := by
  by_cases h : a = j <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Port.infM,Port.vary,Port.Fiber,
      Port.fst,eye,h]

private theorem right (j : Fin R) (M : Matrix (Fin R × Fin J) (Fin R × Fin J) K) (s a b) :
    (M * (Port.fst.infM (eye j j) : Matrix (Fin R × Fin J) _ K)) s (a,b) =
      if a = j then M s (a,b) else 0 := by
  by_cases h : a = j <;>
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Port.infM,Port.vary,Port.Fiber,
      Port.fst,eye,h]

variable [NeZero R]

theorem weave_val (j a : Fin R) (b : Fin J) :
    (weave j J (a,b)).val = b.val + (Equiv.swap j 0 a).val * J := by
  simp [weave, Nat.mul_comm]

def readM (J) (j r : Fin R) : Matrix (Fin R × Fin J) (Fin R × Fin J) K :=
  Port.fst.infM (eye j (Equiv.swap j 0 r))

theorem readM_rows (h : K) (j r : Fin R) :
    readM (K := K) J j r * ((Port.full (weave j J)).infM (rows h (R*J) 0)) * readM (K := K) J j 0 =
      Port.snd.infM (rows h J r.val) * readM (K := K) J j 0 := by
  unfold readM
  rw [Equiv.swap_apply_right]
  ext ⟨a,b⟩ ⟨c,d⟩
  rw [right,right,left]
  split
  · subst c
    simp [Port.infM,Port.vary,Port.Fiber,Port.full,Port.snd,rows,weave_val]
  · rfl

variable {D : Script} {g : Gauge D} (p : g.Pad)

def readSmall (j r : Fin p.R) : Op (fixed (Fin p.R)) D.K Gate :=
  Op.ofMatrix ★(eye j (Equiv.swap j 0 r))

def read (j r : Fin p.R) : D.R :=
  Op.inflate p.port (p.readSmall j r)

theorem read_good (j r) : (p.read j r).Good D.n := by
  rw [read,Op.inflate_good,readSmall]
  apply Op.Binary.good _ (Op.pure_ofMatrix _).supp
  intro x y k
  standardize
  classical
  simp only [Matrix.map_apply,MonoidAlgebra.coeff_single,Finsupp.single_apply,eye,Matrix.of_apply]
  split_ifs <;> simp

theorem read_zero (j) : p.read j 0 = p.proj j := by
  rw [p.inflate, read]
  congr 1
  unfold readSmall
  standardize
  classical
  apply Matrix.ext; intro x y
  simp [eye, Matrix.diagonal_apply]
  split_ifs <;> simp_all
  rfl

theorem read_big (j r) :
    D.lift (p.read j r) * (p.big j).G 0 * D.lift (p.proj j) =
      g.G r.val * D.lift (p.proj j) := by
  have pf : hpSub p.pair hpFst = p.port := hpPair_fst p.orth
  have ps : hpSub p.pair hpSnd = g.port := hpPair_snd p.orth
  rw [←p.read_zero]
  funext σ
  simp only [Pi.mul_apply,Script.lift_apply,G,read,big]
  rw [←pf,←ps]
  simp only [Op.inflate_subport, ← Op.inflate_mul]
  congr 1
  simp only [readSmall,Gmat,Op.inflate_ofMatrix, ← Op.ofMatrix_mul]
  congr 1
  standardize
  exact readM_rows _ j r

end OAI.NumberTheory.ShaFiniteness.Gauge.Pad
