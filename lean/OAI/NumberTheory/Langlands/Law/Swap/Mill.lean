module

public import OAI.NumberTheory.Langlands.Law.Swap.Supply
public import OAI.NumberTheory.Langlands.Law.Swap.Slim
import OAI.NumberTheory.Langlands.Length.LengthBipro
import Mathlib.Tactic.Linarith

/-! # Completing proto exchange -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Law.Swap

open scoped Ac
open bipro Transverse

namespace Plan

variable (P : Plan) (n : ℕ)

def k := ⌊P.gap * n⌋₊
def m (s) := ⌊P.base s * n⌋₊

theorem room : (P.k n : ℝ) + ∑ s, (P.m n s : ℝ) ≤ P.total * n := by
  rw [total,add_mul,Finset.sum_mul]
  exact add_le_add (Nat.floor_le (mul_nonneg P.pos.le (Nat.cast_nonneg _)))
    (Finset.sum_le_sum (fun s _ => Nat.floor_le (mul_nonneg (P.nonneg s) (Nat.cast_nonneg _))))

theorem wide (s) : P.base s * n ≤ (P.m n s : ℝ) + 2 := by
  unfold m
  linarith only [Nat.lt_floor_add_one (P.base s * n)]

theorem wide₂ (s) : (P.base s + P.gap) * n ≤ P.m n s + (P.k n : ℝ) + 2 := by
  unfold m k
  linarith only [Nat.lt_floor_add_one (P.base s * n), Nat.lt_floor_add_one (P.gap * n)]

theorem many {ε : ℝ} (ep : 0 < ε) :
    ∃ n, 0 < n ∧ 0 < P.k n ∧ 2*(2 + √(n:ℝ) + n*(ε/8 * P.gap)) ≤ ε * P.k n := by
  obtain ⟨b,h⟩ := exists_nat_gt (max 2 (max (2/P.gap) (16/(ε*P.gap))))
  rw [max_lt_iff, max_lt_iff, div_lt_iff₀ P.pos, div_lt_iff₀ (mul_pos ep P.pos)] at h
  obtain ⟨hb,big,more⟩ := h
  have bp : 0 < b := by exact_mod_cast (show (0:ℝ)<b by linarith only [hb])
  refine ⟨b^2, by positivity, ?_⟩
  unfold k
  rw [Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)]
  have many : 2 < P.gap * b^2 := by
    linarith only [hb,mul_lt_mul_of_pos_left big (show 0 < (b:ℝ) by positivity)]
  have half : P.gap * b^2 < 2 * ⌊P.gap * b^2⌋₊ := by
    linarith only [many,Nat.lt_floor_add_one (P.gap*b^2)]
  exact ⟨Nat.floor_pos.mpr (by linarith only [many]), by
    linarith only [hb,mul_le_mul_of_nonneg_left more.le (Nat.cast_nonneg b),
      mul_lt_mul_of_pos_left half ep]⟩

end Plan

variable {A : Ac.{0}} [Abel A] [QLinear A] {X : A} {n : ℕ}
local notation "ν" => Length.sb (len A)

namespace Sieve

variable (P : Plan)

abbrev Index (n : ℕ) (s) := Fin (P.m n s) ⊕ Fin (P.k n)
def pt (J : Type) [Fintype J] (j : J) : ℚ := (Fintype.equivFin _ j).val + 1

private theorem inj (J : Type) [Fintype J] : Function.Injective (pt J) := by
  intro i j h
  exact (Fintype.equivFin _).injective (Fin.ext (by exact_mod_cast add_right_cancel h))

def full (n : ℕ) (s) : Matrix (Index P n s) (Fin n) ℚ :=
  fun i j => (pt _ i + pt _ j)⁻¹

def low (n : ℕ) (s) : Matrix (Fin (P.m n s)) (Fin n) ℚ :=
  fun i => full P n s (.inl i)

def high (n : ℕ) (s : Bool) : Matrix (Fin (P.k n)) (Fin n) ℚ :=
  fun i => full P n s (.inr i)

theorem mds_full (s) : MDS (full P n s) :=
  mds_recip (inj _) (inj _) (fun i j => by unfold pt; positivity)

theorem mds_low (s) : MDS (low P n s) :=
  mds_recip ((inj (Index P n s)).comp Sum.inl_injective) (inj _)
    (fun i j => by simp only [pt]; positivity)

private theorem coeff {I J : Type} [Finite I] [Finite J] {x : El (copies (Fin n) X)}
    {f : Matrix I (Fin n) ℚ} {g : Matrix J (Fin n) ℚ} (i : I) (j : J)
    (hx : x ∈ (scalar X f).ker) (eq : g j = f i) :
    proj (fun _ => X) j (scalar X g x) = 0 := by
  have m : scalar X g ≫ₐ proj _ j = scalar X f ≫ₐ proj _ i := by
    refine ext_out fun k => ?_
    rw [← entry, ← entry, entry_scalar, entry_scalar, eq]
  rw [← Mor.seq_apply, m, Mor.seq_apply, show scalar X f x = 0 from hx]
  simp

theorem ker (s) :
    (scalar X (low P n s)).ker ⊓ (scalar X (high P n s)).ker ≤
      (scalar X (full P n s)).ker := by
  rintro x ⟨l,h⟩
  apply el_ext
  rintro (i|j)
  · simpa using coeff (g := full P n s) i (.inl i) l rfl
  · simpa using coeff (g := full P n s) j (.inr j) h rfl

end Sieve
open Sieve

def mill (P : Plan) (F : Fin n → Twin X) : Twin (copies (Fin (P.k n)) X) :=
  (Twin.stack F).slim (fun s => scalar X (low P n s)) (fun s => scalar X (high P n s))

theorem sees_mill (S : Syntax X) (P : Plan) (F : Fin n → Twin X)
    (h : ∀ i, S.reads (F i)) :
    S.Sees ((Bus.flat _ X).many Bool) (mill P F) :=
  Syntax.sees_slim _ _ _ _ (Syntax.sees_stack_flat F h)

variable [Measured A]

omit [QLinear A] in
private theorem lenCopies (n : ℕ) :
    len A (copies (Fin n) X) = n * len A X := by simp [copies,Length.apply_bipro]

variable [Tensor A] [TensorMeasured A]
  {ι : Type} {H : Bool → A} {op : ∀ s, ι → Mor (H s) (H s)}

namespace Rows

variable {P : Plan} {F : Fin n → Twin X} {r : ℝ} {p : ∀ s, Port (double H s) X}
  (h : Rows op p F P r)
include h

theorem full_mill (np : 0 < n) :
    Full (mill P F) (2*((2+√n)*len A X + n*r)) := by
  apply Twin.full_slim
  · simp only [lenCopies,Twin.mass_stack,h.mass,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, ← add_mul]
    rw [← mul_assoc,mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_right (P.room _) ((len A).nonneg _)
  · intro s
    rw [Twin.single_stack]
    exact Sparse.kernel _ (h.kernel s) (P.nonneg s) (by linarith only [P.bound s,P.pos])
      (mds_low P s) (by simpa using P.wide n s) np
  · intro s
    rw [Twin.project_stack,inf_assoc]
    apply le_trans ((len A).sb_mono (inf_le_inf le_rfl (ker P s)))
    exact Sparse.kernel _ (h.proj s) (add_nonneg (P.nonneg s) P.pos.le) (P.bound s)
      (mds_full P s) (by simpa [Index] using P.wide₂ n s) np

theorem quiet_mill :
    Quiet op (fun s => (p s).trans (Bus.flat _ X).port) (mill P F) (n*r) := by
  intro g
  simp only [slotMap,Bus.flat_port,Port.insert_trans,Port.insert_rep]
  let x s := (p s).insert (Glyph.act op s g)
  refine le_trans (Twin.defect_slim _ _ _ (fun s => bipro.map (fun _ => x s))
    (fun s => bipro.map (fun _ => x s)) _ (fun _ => scalar_natural ..)
    (fun _ => (scalar_natural ..).symm)) ?_
  apply le_trans (Twin.defect_stack _ x)
  calc
    _ ≤ ∑ _i : Fin n, r := Finset.sum_le_sum (fun i _ => h.quiet i g)
    _ = _ := by simp

end Rows

theorem Kit.complete (K : Kit op) {ε} (ep : 0 < ε) (h : K.Proto (ε/8)) :
    K.Finish ε := by
  obtain ⟨P,s⟩ := K.supply h
  obtain ⟨n,np,kp,t⟩ := P.many ep
  obtain ⟨R,seed,rp,p,F,hf,rows⟩ := s n np
  let W := K.obj R
  let cost := ε/8 * P.gap * len A W
  have cp : 0 ≤ cost := mul_nonneg (mul_nonneg (by positivity) P.pos.le) rp.le
  have bound : 2*((2+√n)*len A W + n*cost) ≤ ε * len A (copies (Fin (P.k n)) W) := by
    rw [lenCopies, ← mul_assoc ε]
    apply le_trans _ (mul_le_mul_of_nonneg_right t rp.le)
    exact le_of_eq (by unfold cost; ring)
  refine K.finish_wrap (Bus.flat _ W) p seed ?_
    (fun S k => sees_mill S P F (fun i => hf i S k))
    ((rows.full_mill np).mono bound) ?_
  · rw [lenCopies]
    exact mul_pos (by exact_mod_cast kp) rp
  · intro g
    refine (rows.quiet_mill g).trans (le_trans ?_ bound)
    change _ * cost ≤ _
    have : 0 ≤ len A W := rp.le
    exact le_trans (le_add_of_nonneg_left (show 0 ≤ (2+√n)*len A W by positivity))
      (le_mul_of_one_le_left (by positivity) (by norm_num))

end OAI.NumberTheory.Langlands.Law.Swap
