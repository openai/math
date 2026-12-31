module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermLevi
public import OAI.NumberTheory.Langlands.MGL.Two
import OAI.NumberTheory.Langlands.ParabolicLemmas
import OAI.NumberTheory.Langlands.AdelicIwasawa
import OAI.NumberTheory.Langlands.MGL.Maps

/-!
# Suffix scalings of block centers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term

open Filter _root_.MeasureTheory MGL Topology

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {π : HilbRep (MGL n (Adele F))} {L : π.ASmooth →ₗ[ℂ] ℂ}
  {ι : Type} [Fintype ι] [LinearOrder ι] {s : Blocks n ι}

local notation "G" => MGL n (Adele F)

variable (s) (r : ι → Bool)

/-- Tuple scaling the blocks where `r` is true. -/
def scales : Idele F →* (∀ i, MGL (s.size i) (Adele F)) where
  toFun z i := scalar _ (if r i then z else 1)
  map_one' := by ext1; simp
  map_mul' x y := by funext i; by_cases h : r i <;> simp [h]

def suffix : Idele F →* G := s.block.comp (scales s r)

lemma continuous_suffix : Continuous (suffix (F := F) s r) := by
  refine s.continuous_block.comp (continuous_pi (f := scales s r) (fun i => ?_))
  change Continuous (fun z : Idele F => scalar (Fin (s.size i)) (if r i then z else 1))
  exact continuous_scalar.comp (by cases r i <;> simp [continuous_const, continuous_id'])

lemma suffix_commute (z : Idele F) (g : ∀ i, MGL (s.size i) (Adele F)) :
    Commute (suffix s r z) (s.block g) :=
  (show Commute (scales s r z) g from funext fun _ =>
    Matrix.GeneralLinearGroup.scalar_commute _ _).map s.block

variable {s}
lemma Invariant.principal (h : Invariant π s L) (x : Fˣ) (v) :
    L (π.aρ (suffix s r (Idele.principal F x)) v) = L v := by
  let γ : ∀ i, MGL (s.size i) F := fun i => scalar _ (if r i then x else 1)
  have e : scales s r (Idele.principal F x) = fun i => MGL.rat (γ i) := by
    funext i
    change scalar _ (if r i then _ else _) = _
    by_cases hr : r i
    · simp only [γ, hr, ite_true]
      exact (Matrix.GeneralLinearGroup.map_scalar (algebraMap F (Adele F)) x).symm
    · simp [γ, hr]
  change L (π.aρ (s.block (scales s r _)) v) = _
  rw [e, h.block]

variable (s)

lemma suffix_singleBlock (i : ι) (z : Idele F) :
    insertBlock s i (scalar _ z) =
      suffix s (fun j => decide (i ≤ j)) z * suffix s (fun j => decide (i < j)) z⁻¹ := by
  unfold insertBlock suffix
  simp only [MonoidHom.comp_apply]
  rw [← map_mul]
  congr 1
  funext j
  change (Pi.mulSingle i _ : ∀ i, MGL (s.size i) (Adele F)) j =
    scalar _ (if _ then _ else _) * scalar _ (if _ then _ else _)
  rcases lt_trichotomy i j with h|h|h
  · simp [h, h.le, h.ne']
  · subst j; simp
  · simp [h.not_ge, h.not_gt, h.ne]

lemma suffix_diag (z : Idele F) :
    suffix s r z = diag (fun i => if r (s.idx i) then z else 1) := by
  rw [s.diag_eq_block]
  refine congrArg s.block (funext fun i => ?_)
  simp only [Function.comp_def, s.idx_coord]
  rfl

lemma binary (hr : Monotone r) :
    ∃ (a b : ℕ) (e : a + b = n),
      (Blocks.bin a b e).lowerUnipotent (Adele F) ≤ s.lowerUnipotent (Adele F) ∧
      ∀ (v : Place F) x,
        suffix s r (Idele.single v x) =
          single v (block₂ a b e (1, scalar _ x)) := by
  classical
  obtain ⟨a, ha, cut⟩ : ∃ a, a ≤ n ∧ ∀ i, r (s.idx i) = true ↔ a ≤ i.val := by
    let B := Finset.univ.filter fun i => r (s.idx i) = true
    by_cases h : B.Nonempty
    · refine ⟨_, (B.min' h).isLt.le, fun i => ⟨fun hi => B.min'_le _ ?_, fun hi => ?_⟩⟩
      · simpa [B]
      · have he := (Finset.mem_filter.mp (B.min'_mem h)).2
        have hm := hr (s.monotone_idx (show B.min' h ≤ i from hi))
        rw [he] at hm
        exact le_antisymm le_top hm
    · exact ⟨n, le_rfl, fun i => iff_of_false
        (fun hi => h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩) i.isLt.not_ge⟩
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le ha
  let t := Blocks.bin a b hb.symm
  have eq i : t.idx i = r (s.idx i) := Bool.eq_iff_iff.mpr (by rw [cut, Blocks.idx_bin_eq_true])
  refine ⟨a, b, hb.symm, ?_, fun v x => ?_⟩
  · intro g hg
    rw [Blocks.mem_lowerUnipotent_iff_contragredient, Blocks.mem_unipotent] at hg ⊢
    exact fun i j h => hg (by change t.idx _ ≤ t.idx _; rw [eq, eq]; exact hr h)
  · have e' : suffix s r (Idele.single v x) = suffix t id (Idele.single v x) := by
      simp only [suffix_diag, eq, id]
    rw [e']
    unfold block₂
    rw [MonoidHom.comp_apply, Blocks.single_block]
    refine congrArg t.block (funext fun i => ?_)
    cases i
    · change scalar _ 1 = single v 1
      simp
    · exact (single_scalar v x).symm

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term
