module

public import OAI.NumberTheory.Langlands.Transverse.Proof
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Universal transverse intersection estimate

Variant for turning two balanced cuts of complementary masses into an almost
complementary pair. Stir one relative to the other, by projecting the pair
to n checks: equivalently the checks impose a graph of outputs from inputs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse.Stir

open scoped Ac
open bipro StepsMDS

abbrev low {n : ℕ} : Fin n → Fin (n+n) := Fin.castAdd n
abbrev high {n : ℕ} : Fin n → Fin (n+n) := Fin.natAdd n

/-- Check matrix; first n columns the outputs. -/
def checks (n : ℕ) : Matrix (Fin n) (Fin (n+n)) ℚ :=
  Matrix.of fun i => cauchy (low i)

def source (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => checks n i (high j)

def transfer (n : ℕ) :=
  -((mixing_iso n).choose * source n)

def graph (n : ℕ) : Matrix (Fin (n+n)) (Fin n) ℚ :=
  Matrix.of (Fin.append (transfer n) (1 : Matrix (Fin n) (Fin n) ℚ))

theorem full (n : ℕ) : MDS (checks n) :=
  mds_cauchy (Fin.castAdd_injective n n)

variable {n : ℕ}

theorem low_graph (i : Fin n) :
    graph n (low i) = transfer n i :=
  Fin.append_left _ _ _

theorem high_graph (i : Fin n) :
    graph n (high i) = (1 : Matrix (Fin n) (Fin n) ℚ) i :=
  Fin.append_right _ _ _

theorem satisfies (n : ℕ) : checks n * graph n = 0 := by
  have h : mixing n * transfer n + source n * 1 = 0 := by
    rw [Matrix.mul_one, transfer, Matrix.mul_neg, ← Matrix.mul_assoc,
      (mixing_iso n).choose_spec.2, Matrix.one_mul, neg_add_cancel]
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp_rw [show Fin.castAdd n = @low n from rfl,
    show Fin.natAdd n = @high n from rfl, low_graph, high_graph]
  exact congrFun (congrFun h i) j

variable {C : Ac.{0}} [Tensor C]

abbrev small (X N : C) (n : ℕ) := cell X N (n+n-1)
abbrev large (X N : C) (n : ℕ) := cell X N (n+n)

/-- Half the rows of the full battery. -/
abbrev base (X N : C) (n : ℕ) :=
  bipro (cons (Fin n) (small X N n))

def way (X N : C) (e : Fin n → Fin (n+n)) :
    IsoA (X ⊗ₒ base X N n) (bipro (cons (Fin n) (large X N n))) :=
  ((tLeft X).biproIso _).trans (bipro.iso fun i => seat X N (e i))

def take (X N : C) (e : Fin n → Fin (n+n)) (i : Fin n) :=
  X ◁ₐ proj (cons (Fin n) (small X N n)) i ≫ₐ (seat X N (e i)).hom

def give (X N : C) (e : Fin n → Fin (n+n)) (i : Fin n) :=
  (seat X N (e i)).inv ≫ₐ X ◁ₐ incl (cons (Fin n) (small X N n)) i

variable (X N : C)

theorem way_proj (e : Fin n → Fin (n+n)) (i : Fin n) :
    (way X N e).hom ≫ₐ proj _ i = take X N e i := by
  dsimp only [way, IsoA.trans_hom, bipro.iso_hom]
  rw [Mor.seq_assoc, map_proj, AF.biproIso_hom_proj_seq]
  rfl

theorem incl_way (e : Fin n → Fin (n+n)) (i : Fin n) :
    incl _ i ≫ₐ (way X N e).inv = give X N e i := by
  dsimp only [way, IsoA.trans_inv, bipro.iso_inv]
  rw [← Mor.seq_assoc, incl_map, Mor.seq_assoc, AF.incl_biproIso_inv]
  rfl

variable [QLinear C]

/-- Stir one half-battery into another by the transfer rule. -/
def stir (n : ℕ) : Mor (X ⊗ₒ base X N n) (X ⊗ₒ base X N n) :=
  (way X N high).hom ≫ₐ scalar _ (transfer n) ≫ₐ (way X N low).inv

theorem expand (n : ℕ) :
    stir X N n = ∑ i, ∑ j, transfer n j i • (take X N high i ≫ₐ give X N low j) := by
  let f := (way X N (@high n)).hom
  let g := scalar (large X N n) (transfer n)
  let h := (way X N (@low n)).inv
  change f ≫ₐ g ≫ₐ h = _
  calc
    _ = f ≫ₐ aid _ ≫ₐ g ≫ₐ aid _ ≫ₐ h := by simp
    _ = _ := by
      rw [← total, Mor.sum_seq, Mor.seq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Mor.sum_seq, Mor.seq_sum, Mor.seq_sum, Mor.seq_sum]

      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Mor.seq_assoc]
      rw [← Mor.seq_assoc g, ← Mor.seq_assoc (incl _ i), ← entry,
        entry_scalar, Mor.qsmul_seq, Mor.aid_seq, incl_way,
        ← Mor.seq_assoc, way_proj, Mor.seq_qsmul]

def record (n : ℕ) :
    Mor (X ⊗ₒ base X N n) (bipro (cons (Fin (n+n)) (large X N n))) :=
  (way X N high).hom ≫ₐ scalar _ (graph n)

theorem record_high (i : Fin n) :
    record X N n ≫ₐ proj _ (high i) = take X N high i := by
  rw [record, Mor.seq_assoc, ← way_proj]
  refine Mor.pre _ ?_
  conv => rhs; rw [← Mor.aid_seq (proj _ i), ← scalar_one]
  refine ext_out fun j => ?_
  rw [← entry, ← entry, entry_scalar, entry_scalar, high_graph]

theorem record_low (i : Fin n) :
    record X N n ≫ₐ proj _ (low i) = stir X N n ≫ₐ take X N low i := by
  rw [record, Mor.seq_assoc, ← way_proj, stir, Mor.seq_assoc, Mor.seq_assoc,
    IsoA.inv_hom_seq]
  refine Mor.pre _ (ext_out fun j => ?_)
  rw [← entry, ← entry, entry_scalar, entry_scalar, low_graph]

theorem erase_record (n : ℕ) :
    ∃ f, record X N n ≫ₐ f = aid _ := by
  refine ⟨lift (fun i => proj _ (high i)) ≫ₐ (way X N high).inv, ?_⟩
  rw [← Mor.seq_assoc, ← (way X N (@high n)).hom_inv]
  refine Mor.post (ext_in fun i => ?_) _
  rw [Mor.seq_assoc, lift_proj, record_high, way_proj]

def cuts {α : Type} (n : ℕ) (x y : α) (i : ℕ) :=
  if i < n then y else x

variable {X} {P : PP C}

theorem record_block (T : TensorPP P.toRawPP) (A B : P.pred X) (n : ℕ) :
    P.map (record X N n) (T.cyl _ A ⊓ P.pre (stir X N n) (T.cyl _ B)) ≤
      block (checks n) (slots T (cuts n A B) N (n+n) Finset.univ) := by
  refine le_block ?_ (fun i => ?_)
  · rw [P.map_le_iff, ← P.pre_seq, record, Mor.seq_assoc, ← scalar_mul,
      satisfies, scalar_zero, Mor.seq_zero, P.pre_zero]
    exact le_top
  · rw [P.map_le_iff, ← P.pre_seq, slots, ite_eq_left (Finset.mem_univ i),
      fixed, dite_eq_left i.isLt]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [record_low, P.pre_seq, cuts, ite_eq_left (by exact j.isLt)]
      apply le_trans inf_le_right (P.pre_mono _ ?_)
      rw [← P.map_le_iff, take, P.map_seq]
      exact P.map_mono _ (T.cyl_nat _ B)
    · rw [record_high, cuts, ite_eq_right (by simp)]
      apply le_trans inf_le_left
      rw [← P.map_le_iff, take, P.map_seq]
      exact P.map_mono _ (T.cyl_nat _ A)

theorem sum_cuts {α : Type} (n : ℕ) (x y : α) (f : α → ℝ) :
    ∑ i ∈ Finset.range (n+n), f (cuts n x y i) = n * f y + n * f x := by
  rw [Finset.sum_range_add]
  rw [Finset.sum_congr rfl (g := fun _ => f y) (fun i hi => by
    rw [cuts, ite_eq_left (Finset.mem_range.mp hi)])]
  simp [cuts]

theorem final_potential (n : ℕ) (t : ℝ) :
    potential (cuts n t (1-t)) ↑(n+n) n (n+n) ≤ √n := by
  unfold potential drift noiseVar
  rw [sum_cuts n _ _ (fun z => 1-z), sum_cuts n _ _ (fun z => z*(1-z))]
  rw [Nat.cast_add, show (n:ℝ) + n - n - (n * (1 - (1 - t)) + n * (1 - t)) = 0 by ring]
  unfold envelope
  rw [zero_pow (by norm_num : 2 ≠ 0), zero_add, zero_add]
  apply le_trans (half_le_self (Real.sqrt_nonneg _))
  apply Real.sqrt_le_sqrt
  have h : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  linear_combination (n:ℝ) * sq_nonneg t + (n:ℝ) * sq_nonneg (1-t)

variable {r : C → ℝ} {T : TensorPP P.toRawPP} {L : P.Length}

/-- Stir makes any two complementary balanced inputs nearly transverse. -/
theorem transverse (hw : Weighting r) (h : Eval r T L)
    {A B : P.pred X} {t : ℝ} (hp : 0 ≤ t) (hq : t ≤ 1)
    (ha : Balanced r T L A (t * r X) 0)
    (hb : Balanced r T L B ((1-t) * r X) 0)
    {ε : ℝ} (he : √n ≤ ε * n) :
    L (T.cyl _ A ⊓ P.pre (stir X N n) (T.cyl _ B)) ≤
      ε * L (⊤ : P.pred (X ⊗ₒ base X N n)) := by
  obtain ⟨g, hg⟩ := erase_record X N n
  rw [← P.map_aid (_ ⊓ _), ← hg, P.map_seq]
  apply (h.map_le _ _).trans
  apply (h.mono (record_block N T A B n)).trans
  have hc (i : ℕ) :
      let p := cuts n t (1-t) i
      Balanced r T L (cuts n A B i) (p * r X) 0 ∧ 0 ≤ p ∧ p ≤ 1 := by
    dsimp only [cuts]
    split
    · exact ⟨hb, sub_nonneg.mpr hq, sub_le_self _ hp⟩
    · exact ⟨ha, hp, hq⟩

  apply le_trans (bound (full n) hw h (fun i => (hc i).1)
    (fun i => (hc i).2.1) (fun i => (hc i).2.2) N le_rfl _ (by simp))
  rw [mul_zero, add_zero, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  apply le_trans (mul_le_mul_of_nonneg_left ((final_potential n t).trans he)
    (mul_nonneg h.scale_nonneg (hw.nonneg _)))
  rw [← h.map_hom (way X N (@high n)), P.map_hom_top, h.top, hw.copies, Fintype.card_fin]
  linear_combination

end OAI.NumberTheory.Langlands.Transverse.Stir
