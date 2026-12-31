module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm.Footprint
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-!
# Record of a step cut by year cuts
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm

open PIT Filter
open scoped Ac Topology

variable [Serre.Available.{0}] {I : Type} {M : Machine I} {b : Farm M}
variable {u v : Batch M.N}

public def Record (S : Sb (b.val u)) (s : ∀ i, Sb (glow b.p u i)) :=
  ∃ h : b.Safe u,
    b.plan.sub (b.plan.obj _ h) s = (b.plan.totalIso _ h).hom.push S

namespace Record

variable {S T : Sb (b.val u)} {s t : ∀ i, Sb (glow b.p u i)}

public lemma exists_of (h : b.Safe u) (S : Sb (b.val u)) : ∃ s, Record S s := by
  obtain ⟨s,e⟩ := b.plan.sub_surjective _ ((b.plan.totalIso _ h).hom.push S)
  exact ⟨s,h,e⟩

public lemma size (H : Record S s) :
    Tendsto (fun i => (len _).sb (s i)) b.U.f (𝓝 ((len b.G).sb S)) := by
  obtain ⟨h,e⟩ := H
  rw [← (len b.G).sb_push_monic (b.plan.totalIso _ h).hom_monic, ← e]
  exact (b.U.ranked_transfers (fun i => (b.p i).H.C)).sb (b.plan.obj _ h) s

lemma sup (H : Record S s) (K : Record T t) : Record (S ⊔ T) (fun i => s i ⊔ t i) := by
  obtain ⟨h,e⟩ := H
  obtain ⟨_,d⟩ := K
  exact ⟨h,by rw [b.plan.sub_sup,e,d,Mor.push_sup]⟩

public lemma card {J : Type} (hu : b.Safe u)
    {A : J → Sb (b.val u)} {a : J → ∀ i, Sb (glow b.p u i)}
    (h : ∀ j, Record (A j) (a j)) (D : Finset J) :
    Record (D.sup A) (fun i => D.sup (fun j => a j i)) := by
  classical
  induction D using Finset.induction with
  | empty =>
    simp only [Finset.sup_empty]
    exact ⟨hu,by rw [b.plan.sub_bot, Mor.push_bot]⟩
  | insert j D _ ih =>
    simp only [Finset.sup_insert]
    exact (h j).sup ih

lemma push (H : Record S s) (hv : b.Safe v) (f : Tape M u v) :
    Record ((b.map f).push S) (fun i => (f.map b.p i).push (s i)) := by
  obtain ⟨hu,e⟩ := H
  refine ⟨hv, ?_⟩
  rw [← Mor.seq_push]
  unfold Farm.map
  rw [b.plan.totalMap_hom _ _ hu, Mor.seq_push, ← e]
  exact b.plan.sub_push (b.plan.obj _ hu) (b.plan.obj _ hv) (f.map b.p) s

public lemma range (hu : b.Safe u) (hv : b.Safe v) (f : Tape M u v) :
    Record (b.map f).range (fun i => (f.map b.p i).range) := by
  have h : Record (⊤ : Sb (b.val u)) (fun _ => ⊤) :=
    ⟨hu, by rw [b.plan.sub_top,Mor.push_top,(b.plan.totalIso _ hu).hom_epic.range]⟩
  simpa only [Mor.push_top] using h.push hv f

omit [Serre.Available.{0}] in
lemma gap {C : Ac} [Abel C] [Measured C] {X} (A B : Sb X) :
    (len C).sb (B.proj.push A) = (len C).sb (A ⊔ B) - (len C).sb B := by
  have h := (len C).sb_push_add B.proj A
  rw [Sb.ker_proj] at h
  linarith only [h,(len C).modular A B]

lemma le_iff (H : Record S s) (K : Record T t) :
    S ≤ T ↔ Tendsto (fun i => (len _).sb ((t i).proj.push (s i))) b.U.f (𝓝 0) := by
  simp only [gap]
  have h := (H.sup K).size.sub K.size
  constructor
  · intro p
    rwa [sup_eq_right.mpr p, sub_self] at h
  · intro g
    rw [← sup_eq_right]
    exact ((len_faithful b.G).sb_eq le_sup_right
      (sub_eq_zero.mp (tendsto_nhds_unique h g)).symm).symm

public lemma range_le (H : Record S s) (hv : b.Safe v) (f : Tape M v u) :
    (b.map f).range ≤ S ↔
      Tendsto (fun i => (len _).rk (f.map b.p i ≫ₐ (s i).proj)) b.U.f (𝓝 0) := by
  simp only [Length.rk,Mor.range_seq]
  exact (range hv H.choose f).le_iff H

public lemma push_le (H : Record S s)
    {V : Sb (b.val v)} {w : ∀ i, Sb (glow b.p v i)}
    (K : Record V w) (f : Tape M u v) :
    (b.map f).push S ≤ V ↔
      Tendsto (fun i => (len _).rk ((s i).incl ≫ₐ f.map b.p i ≫ₐ (w i).proj)) b.U.f (𝓝 0) := by
  simp only [Length.rk_incl_seq,Mor.seq_push]
  exact (H.push K.choose f).le_iff K

end Record
end OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm
