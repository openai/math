module

public import OAI.NumberTheory.Langlands.AbelOp
public import OAI.CategoryTheory.Langlands.ReductionTensor
public import OAI.NumberTheory.Langlands.OpLength
public import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.FBTensorStrict
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.GenericCylinder
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# The rectangle stack map in the section interpretation

We use sections in the opposite category to evaluation windows.
Everything happens among flats (reductions of bundles),
then we take a kernel and quotient in the whole category.
By `length` we mean length of the quotient by the intersection kernel
(no flatness needed for this).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open CategoryTheory.Langlands

open scoped Ac

section One
variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
    [LengthComplete C] {X : FB C}

/-- A simultaneous choice (not canonical) of a strict subbundle for the ordinary library K. -/
def library (K : Sb (gen C X)) : CutLift K := Classical.ofNonempty

/-- Within that ordinary library, a point cut J, lifted again as an actual subbundle. -/
def part (K J : Sb (gen C X)) :
    CutLift (((gen C).map (library K).incl).pull J) := Classical.ofNonempty

theorem part_range {K J : Sb (gen C X)} (h : J ≤ K) (w : ℝ) :
    (((win w).map (part K J).incl) ≫ₐ ((win w).map (library K).incl)).range =
      genRed w J := by
  rw [Mor.range_seq, ← genRed_range (part _ _).mono, (part _ _).range,
    ← genRed_push (library _).mono, Mor.push_pull, (library _).range, inf_eq_left.mpr h]

theorem part_quotient (K J : Sb (gen C X)) (w : ℝ) :
    ((win w).map (part K J).incl).op.Epic :=
  (Mor.epic_op _).mpr ((part _ _).mono _)

end One

private theorem kernel {D : Ac.{0}} [Abel D] {P : D.Obj}
    {ι : Type} [Finite ι] {Q : ι → D.Obj} (r : ∀ j, Mor P (Q j)) (s : Sb P) :
    s ≤ (bipro.lift r).ker ↔ ∀ i, s ≤ (r i).ker := by
  simp only [Mor.le_ker_iff]
  constructor
  · intro h i
    rw [← bipro.lift_proj r i, ← Mor.seq_assoc, h, Mor.zero_seq]
  · intro h
    exact bipro.ext_in fun i => by rw [Mor.seq_assoc, bipro.lift_proj, Mor.zero_seq, h i]

private theorem join_range {D : Ac.{0}} [Abel D] {P : D.Obj}
    {ι : Type} [Fintype ι] {Q : ι → D.Obj} (r : ∀ j, Mor (Q j) P) :
    (bipro.lift fun i => (r i).op).unop.range =
      Finset.univ.sup fun i => (r i).range := by
  apply eq_of_forall_ge_iff (α := Sb P)
  intro s
  erw [← Sb.op_le_op (S := s), Sb.op_range]
  refine (kernel (fun i => (r i).op) s.op).trans ?_
  simp only [← Sb.op_range, Sb.op_le_op, Finset.sup_le_iff, Finset.mem_univ, true_implies]

section
variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C] [LengthComplete C]
  {X Y : FB C} (K : Sb (gen C X)) (L : Sb (gen C Y))
  {ι : Type} [Fintype ι] (J : ι → Sb (gen C X)) (T : ι → Sb (gen C Y)) (w : ℝ)

/-- Tests are products of the (bundle) point quotients. -/
def test (i : ι) :
    Mor (win w (library K).obj ⊗ₒ win w (library L).obj).op
      (win w (part K (J i)).obj ⊗ₒ win w (part L (T i)).obj).op :=
  (((win w).map (part K (J i)).incl) ⊗ₐ ((win w).map (part L (T i)).incl)).op

def stackMap := bipro.lift (test K L J T w)

def length : ℝ := (len C.op) (stackMap K L J T w).ker.quot

omit [LocalCore C] [TailTensor C] in
theorem le_kernel_iff (s) :
    s ≤ (stackMap K L J T w).ker ↔ ∀ i, s ≤ (test K L J T w i).ker :=
  kernel _ s

lemma library_pair_monic :
    (((win w).map (library K).incl) ⊗ₐ ((win w).map (library L).incl)).Monic := by
  change ((win w).map ((library K).incl ⊗ₐ (library L).incl)).Monic
  rw [← wr_seq_wl]
  exact (((library K).mono.tensor_right _).seq ((library L).mono.tensor_left _)) w

lemma library_link {Z : FB C} (σ : IsoA (X ⊗ₒ Y) Z) :
    let m := (((win w).map (library K).incl) ⊗ₐ ((win w).map (library L).incl)) ≫ₐ
      (win w).map σ.hom
    m.Monic ∧ m.range = genRed w (((gen C).map σ.hom).push (K.tensor L)) := by
  have hs : σ.hom.StrictMono := fun d => ((win d).iso σ).hom_monic
  dsimp only
  refine ⟨(library_pair_monic K L w).seq (hs w), ?_⟩
  rw [genRed_push hs, genRed_tensor, Mor.range_seq, Mor.range_tensor,
    ← genRed_range (library K).mono, ← genRed_range (library L).mono,
    (library K).range, (library L).range]

theorem agrees (h : ∀ i, J i ≤ K) (k : ∀ i, T i ≤ L) :
    length K L J T w =
      rk (Finset.univ.sup fun i => (genRed w (J i)).tensor (genRed w (T i))) := by
  let t i := ((win w).map (part K (J i)).incl) ⊗ₐ ((win w).map (part L (T i)).incl)
  let m := ((win w).map (library K).incl) ⊗ₐ ((win w).map (library L).incl)
  have hm : m.Monic := library_pair_monic ..
  let a := bipro.lift (fun i => (t i).op)
  change (len C.op) (a.unop.op.ker.quot) = _
  rw [← Length.rk_eq_quot_ker, len_rk_op]
  change (len C).sb _ = _
  rw [show a.unop.range = _ from join_range t]
  change (len C).sb (Finset.univ.sup fun i => (t i).range) = _
  rw [← Length.sb_push_monic _ hm]
  change (len C).sb _ = (len C).sb _
  congr 1
  apply eq_of_forall_ge_iff
  intro s
  simp only [Mor.push_le_iff, Finset.sup_le_iff]
  simp only [← Mor.push_le_iff, ← Mor.range_seq]
  simp only [t, m, tMap_seq_tMap, Mor.range_tensor,
    part_range (h _), part_range (k _)]

theorem agrees_iso {Z : FB C} (σ : IsoA (X ⊗ₒ Y) Z)
    (h : ∀ i, J i ≤ K) (k : ∀ i, T i ≤ L) :
    length K L J T w =
      rk (Finset.univ.sup fun i =>
        genRed w (((gen C).map σ.hom).push ((J i).tensor (T i)))) := by
  have hs : σ.hom.StrictMono := fun d => ((win d).iso σ).hom_monic
  rw [agrees _ _ _ _ _ h k, Sb.rk_eq, Sb.rk_eq, ← (len C).sb_push_monic (hs w)]
  congr 1
  apply eq_of_forall_ge_iff
  intro y
  simp only [Mor.push_le_iff, Finset.sup_le_iff, genRed_push hs, genRed_tensor]

theorem length_le [Subsingleton (Eval C)] (h : ∀ i, J i ≤ K) (k : ∀ i, T i ≤ L) :
    length K L J T w ≤ max w 0 * (rk K * rk L) := by
  rw [agrees _ _ _ _ _ h k, ← K.rk_tensor, ← rk_genRed (A := X ⊗ₒ Y)]
  apply rk_strictMono.monotone
  apply Finset.sup_le
  intro i _
  rw [genRed_tensor]
  exact Sb.tensor_mono (genRed_mono _ (h i)) (genRed_mono _ (k i))

end

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
