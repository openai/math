module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Extract
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom

/-!
# Morphisms and joint group

A morphism is just a rational intertwiner.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : RSys K I n} {Y : RSys K I m}
variable {a : GL n ℂ} {b : GL m ℂ} {f : Matrix m n ℂ}

lemma isHom_iff_joint :
    X.IsHom Y f ↔ IsRationalPoint ℚ f ∧
      ∀ ⦃a b⦄, (a, b) ∈ X.joint Y → f * a.val = b.val * f :=
  ⟨fun h => ⟨h.rat, fun _ _ => h.joint_comm⟩, fun ⟨hr, hc⟩ =>
    isHom_iff_gen.mpr ⟨hr, fun i => hc (X.gen_mem_joint Y i)⟩⟩

lemma IsHom.mem_joint_of_mono (hf : X.IsHom Y f) (hi : Function.Injective f.mulVec)
    (hb : b ∈ Y.group) (he : f * a.val = b.val * f) :
    (a, b) ∈ X.joint Y := by
  obtain ⟨a', h⟩ := (X.mem_group_iff_joint_right Y).mp hb
  rwa [show a = a' from Units.ext (mat_cancel_left hi (he.trans (hf.joint_comm h).symm))]

lemma IsHom.mem_joint_of_epi (hf : X.IsHom Y f) (hs : Function.Surjective f.mulVec)
    (ha : a ∈ X.group) (he : f * a.val = b.val * f) :
    (a, b) ∈ X.joint Y := by
  obtain ⟨b', h⟩ := (X.mem_group_iff_joint_left Y).mp ha
  rwa [show b = b' from Units.ext (mat_cancel_right hs (he.symm.trans (hf.joint_comm h)))]

lemma mem_joint_self {a' : GL n ℂ} :
    (a, a') ∈ X.joint X ↔ a ∈ X.group ∧ a = a' := by
  constructor
  · intro h
    exact ⟨(X.joint_le X h).1, Units.ext (by simpa using X.isHom_id.joint_comm h)⟩
  · rintro ⟨ha, rfl⟩
    exact X.isHom_id.mem_joint_of_epi msurj_one ha (by simp)

lemma IsHom.group_comm {f : Matrix n n ℂ} (hf : X.IsHom X f) (ha : a ∈ X.group) :
    f * a.val = a.val * f :=
  hf.joint_comm (mem_joint_self.mpr ⟨ha, rfl⟩)

lemma isHom_self_iff_group {f : Matrix n n ℂ} :
    X.IsHom X f ↔ IsRationalPoint ℚ f ∧ ∀ a ∈ X.group, f * a.val = a.val * f :=
  ⟨fun h => ⟨h.rat, fun _ => h.group_comm⟩, fun ⟨hr, hc⟩ =>
    isHom_iff_gen.mpr ⟨hr, fun i => hc _ (X.gen_mem_group i)⟩⟩

end OAI.NumberTheory.Transcendence.Groups.RSys
