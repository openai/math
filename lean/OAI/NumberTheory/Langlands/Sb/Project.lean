module

public import OAI.NumberTheory.Langlands.AbelSbBasic
public import OAI.NumberTheory.Langlands.SbFactor

/-!
# Projections onto subobjects along complements
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}


namespace Sb

variable {A B : Sb X} (h : IsCompl A B) {x y : El X}

theorem existsUnique_split (h : IsCompl A B) (x : El X) :
    ∃! y, y ∈ A ∧ x - y ∈ B := by
  obtain ⟨y, ha, hb⟩ := mem_sup_iff.mp (show x ∈ A ⊔ B by rw [h.sup_eq_top]; trivial)
  refine ⟨y, ⟨ha, hb⟩, ?_⟩
  rintro z ⟨ha', hb'⟩
  have hd : z - y ∈ A ⊓ B := ⟨A.sub_mem ha' ha, by simpa using B.sub_mem hb hb'⟩
  rwa [h.inf_eq_bot, mem_bot, sub_eq_zero] at hd

theorem exists_project (h : IsCompl A B) :
    ∃ p : Mor X X, ∀ x, p x ∈ A ∧ x - p x ∈ B := by
  have hR : IsSb (fun p => p ∈ bip.snd.pull A ⊓ (bip.fst - bip.snd).pull B) := Sb.isSb _
  simpa using hR.exists_mor (fun x => by simpa using existsUnique_split h x)

/-- Projection onto `A` along `B`. -/
def project (A B : Sb X) (h : IsCompl A B) : Mor X X :=
  (exists_project h).choose

@[simp] theorem project_mem (x) : A.project B h x ∈ A :=
  ((exists_project h).choose_spec x).1

@[simp] theorem sub_project_mem (x) : x - A.project B h x ∈ B :=
  ((exists_project h).choose_spec x).2

theorem project_eq_iff : A.project B h x = y ↔ y ∈ A ∧ x - y ∈ B := by
  have h' := And.intro (project_mem h x) (sub_project_mem h x)
  exact ⟨by rintro rfl; exact h', (existsUnique_split h x).unique h'⟩

@[simp] theorem project_eq_zero : A.project B h x = 0 ↔ x ∈ B := by simp [project_eq_iff]
@[simp] theorem project_eq_self : A.project B h x = x ↔ x ∈ A := by simp [project_eq_iff]

@[simp] theorem project_project (x) : A.project B h (A.project B h x) = A.project B h x := by
  simp

@[simp] theorem ker_project : (A.project B h).ker = B := by ext; simp

@[simp] theorem range_project : (A.project B h).range = A := by
  apply le_antisymm
  · rintro _ ⟨_, rfl⟩; exact project_mem _ _
  · exact fun _ hx => ⟨_, (project_eq_self h).mpr hx⟩

@[simp] theorem project_seq : A.project B h ≫ₐ A.project B h = A.project B h :=
  Mor.ext fun _ => by simp

theorem project_symm_apply (x) : B.project A h.symm x = x - A.project B h x :=
  (project_eq_iff h.symm).mpr ⟨sub_project_mem _ _, by simp⟩

@[simp] theorem project_add_symm : A.project B h + B.project A h.symm = aid X := by
  apply Mor.ext
  intro x
  rw [Mor.add_apply, Mor.aid_apply, project_symm_apply h, add_sub_cancel]

theorem project_natural {A' B' : Sb Y} (h' : IsCompl A' B') {f : Mor X Y}
    (ha : f.Sends A A') (hb : f.Sends B B') :
    A.project B h ≫ₐ f = f ≫ₐ A'.project B' h' :=
  Mor.ext fun x => by
    simp only [Mor.seq_apply]
    symm
    rw [project_eq_iff, ← Mor.map_sub]
    exact ⟨ha (project_mem _ _), hb (sub_project_mem _ _)⟩

end Sb

end OAI.NumberTheory.Langlands
