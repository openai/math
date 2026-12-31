module

public import OAI.NumberTheory.Langlands.Panel
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.AFBasic

/-! Panel slices and functoriality. -/

public section

namespace OAI.NumberTheory.Langlands.Panel

open scoped Ac

variable {Ω ι κ : Type} [Fintype ι] [Fintype κ]
variable {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D]
variable (P : Panel Ω C D)

theorem scales_J : P.J.Scales 1 := AF.scales_one_iff.mpr ⟨P.exactJ, P.len_J⟩

variable (X : C)

private theorem range_le
    (p : Page Ω ι) (q : Page Ω κ) {x y} (h : p.point x = q.point y)
    {s t} (hst : s ≤ t) :
    ((P.proj p x t).app X).range ≤ ((P.proj q y s).app X).range := by
  rw [← P.laws.lower _ _ h hst X]
  exact Mor.range_seq_le ..

theorem slice_point (p : Page Ω ι) (x) (t) :
    P.slice X (p.point x) t = ((P.proj p x t).app X).range := by
  unfold slice
  have h : ∃ S, ∀ {κ : Type} [Fintype κ] (q : Page Ω κ) y,
      p.point x = q.point y → S = ((P.proj q y t).app X).range :=
    ⟨_, fun q _ he => le_antisymm (range_le P X _ _ he le_rfl) (range_le P X _ _ he.symm le_rfl)⟩
  exact Classical.epsilon_spec h p x rfl

theorem slice_antitone (z) : Antitone (P.slice X z) := by
  obtain ⟨ι, _, p, x, rfl⟩ := z.exists_page
  intro s t h
  rw [slice_point, slice_point]
  exact range_le P X _ _ rfl h

theorem gate_slice (e : Equiv.Perm Ω) (z) (t) :
    ((P.gate e).app X).hom.push (P.slice X z t) = P.slice X (z.comap e) t := by
  obtain ⟨ι, _, p, x, rfl⟩ := z.exists_page
  rw [← Page.point_comap, slice_point, slice_point, ← Mor.range_seq, P.laws.gate_proj,
    ((P.gate e).app X).hom_epic.range_seq]

variable {X} {Y : C}

theorem push_slice (f : Mor X Y) (z) (t) :
    (P.J.map f).push (P.slice X z t) = P.slice Y z t ⊓ (P.J.map f).range := by
  obtain ⟨ι, _, p, x, rfl⟩ := z.exists_page
  rw [slice_point, slice_point, ← Mor.range_seq]
  apply le_antisymm
  · refine le_inf ?_ (Mor.range_seq_le ..)
    rw [← (P.proj p x t).natural]
    exact Mor.range_seq_le ..
  · rintro y ⟨⟨v,hv⟩,⟨w,hw⟩⟩
    refine ⟨w, ?_⟩
    rw [← (P.proj p x t).natural, Mor.seq_apply, hw, ← hv,
      ← Mor.seq_apply, P.laws.idem]

theorem push_slice_epic {f : Mor X Y} (hf : f.Epic) (z) (t) :
    (P.J.map f).push (P.slice X z t) = P.slice Y z t := by
  rw [push_slice, (P.exactJ.map_epic hf).range, inf_top_eq]

theorem pull_slice (f : Mor X Y) (z) (t) :
    (P.J.map f).pull (P.slice Y z t) = P.slice X z t ⊔ (P.J.map f).ker := by
  rw [← Mor.pull_push, push_slice, Mor.pull_inf, Mor.pull_range, inf_top_eq]

theorem pull_slice_monic {f : Mor X Y} (hf : f.Monic) (z) (t) :
    (P.J.map f).pull (P.slice Y z t) = P.slice X z t := by
  rw [pull_slice, (P.exactJ.map_monic hf).ker, sup_bot_eq]

end OAI.NumberTheory.Langlands.Panel
