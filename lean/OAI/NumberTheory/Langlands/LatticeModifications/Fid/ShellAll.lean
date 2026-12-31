module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fid.Shell
import OAI.NumberTheory.Langlands.LatticeModifications.Fid.ShellNat
import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Any summable family
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fid

open scoped Ac


variable {H : Heart} {ι : Type*} {X : ι → H.C}

private lemma extend {s : Set ι} (h : ∀ i ∉ s, len _ (X i) = 0)
    (a : Around fun i : s => X i) : Around X := by
  classical
  obtain ⟨Y,y,⟨b⟩⟩ := a
  refine ⟨Y,y.trans ?_,⟨{
    germ i := if m : i ∈ s then b.germ ⟨i,m⟩ else 0
    leaf i := if m : i ∈ s then b.leaf ⟨i,m⟩ else 0
    diag i := by
      split
      · exact b.diag _
      · simp [len_faithful _ _ (h i ‹_›)]
    off := by
      intro i j e
      split_ifs <;> try simp
      exact b.off (fun z => e (congrArg Subtype.val z))
    sum := ?_
  }⟩⟩
  · exact tsum_subtype_eq_of_support_subset (fun {i} m => Classical.byContradiction fun z => m (h i z))
  · apply (Function.Injective.hasSum_iff (show Function.Injective ((↑) : s → ι) from Subtype.val_injective) _).mp
    · convert b.sum using 1
      funext i
      simp [i.property]
    · intro i e
      simp [show i ∉ s from fun m => e ⟨⟨i,m⟩,rfl⟩]

private lemma equiv {κ : Type*} (e : κ ≃ ι) (h : Around X) :
    Around (fun i => X (e i)) := by
  obtain ⟨Y,y,⟨b⟩⟩ := h
  exact ⟨Y,y.trans (e.tsum_eq (fun i => len _ (X i))).symm,⟨{
    germ i := b.germ _
    leaf i := b.leaf _
    diag i := b.diag _
    off u := b.off (e.injective.ne u)
    sum := by simpa only [Function.comp_def] using e.hasSum_iff.mpr b.sum
  }⟩⟩

variable [LengthComplete H.C]

private lemma around_countable [Countable ι] (rich : Rich H)
    (summ : Summable fun i => len _ (X i)) : Around X := by
  classical
  rcases finite_or_infinite ι with h|h
  · let := Fintype.ofFinite ι
    exact ⟨bipro X,by rw [Length.apply_bipro,tsum_fintype],⟨{
      germ := bipro.incl _
      leaf := bipro.proj _
      diag i := by simp
      off u := bipro.incl_proj_ne _ u
      sum := by simpa only [bipro.total] using
        hasSum_fintype (fun i => bipro.proj X i ≫ₐ bipro.incl X i)
    }⟩⟩
  obtain ⟨d⟩ := nonempty_denumerable_iff.mpr ⟨inferInstance,h⟩
  let e := Denumerable.eqv ι
  have : Around (fun i => X (e.symm i)) :=
    around_nat rich (by simpa only [Function.comp_def] using e.symm.summable_iff.mpr summ)
  simpa using equiv e this

theorem around (rich : Rich H) (summ : Summable fun i => len _ (X i)) :
    Around X := by
  let s := Function.support fun i => len _ (X i)
  have : Countable s := summ.countable_support
  exact extend (s := s) (fun i h => not_not.mp h)
    (around_countable rich (summ.subtype s))

end OAI.NumberTheory.Langlands.LatticeModifications.Fid
