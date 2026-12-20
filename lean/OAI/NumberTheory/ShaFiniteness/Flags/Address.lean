module

public import OAI.NumberTheory.ShaFiniteness.Flags.Rename
public import OAI.NumberTheory.ShaFiniteness.Flags.GateTools
public import Mathlib.Logic.Equiv.Fintype

/-!
# Renaming gates and chambers; address permutations
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Set

variable {I J : Set ℕ} {e f : ℕ ↪ ℕ}

namespace Based

lemma agree_iff {g : Equiv.Perm TapeBits} (h : Based g I) (x y : TapeBits) :
    Agree I x y ↔ Agree I (g x) (g y) :=
  ⟨fun e => h.agree e, fun k => by simpa using h.symm.agree k⟩

end Based

namespace Gate

lemma rename_trans (e f : ℕ ↪ ℕ) (g : Gate) :
    rename (e.trans f) g = rename f (rename e g) := by
  refine ext fun x => funext fun k => ?_
  by_cases hf : k ∈ range f
  · obtain ⟨j,rfl⟩ := hf
    rw [rename_eval]
    by_cases he : j ∈ range e
    · obtain ⟨i,rfl⟩ := he
      rw [rename_eval e]
      exact rename_eval (e.trans f) _ _ _
    · rw [rename_out e _ _ he]
      exact rename_out _ _ _ fun ⟨i,hi⟩ => he ⟨i,f.injective hi⟩
  · rw [rename_out f _ _ hf]
    exact rename_out _ _ _ fun ⟨i,hi⟩ => hf ⟨_,hi⟩

@[simp] lemma rename_refl (g : Gate) : rename (.refl ℕ) g = g :=
  ext fun x => funext fun i => rename_eval (.refl ℕ) g x i

lemma On.rename_congr {g : Gate} (h : g.On I) (ef : EqOn e f I) :
    Gate.rename e g = Gate.rename f g := by
  refine ext fun x => funext fun j => ?_
  by_cases hj : j ∈ e '' I
  · obtain ⟨i,hi,rfl⟩ := hj
    rw [rename_eval, ef hi, rename_eval]
    exact h.agree (fun _ hk => congrArg x (ef hk)) _ hi
  · rw [(h.rename e).out _ hj, (h.rename f).out]
    rwa [← ef.image_eq]

/-- g acts by sending address i to p i. -/
def Addr (g : Gate) (p : Equiv.Perm ℕ) : Prop :=
  ∀ x i, g x (p i) = x i

lemma Addr.mul_eq {g : Gate} {p : Equiv.Perm ℕ} (a : g.Addr p) (h : Gate) :
    g * h = rename p.toEmbedding h * g := by
  refine ext fun x => funext fun j => ?_
  obtain ⟨i,rfl⟩ := (show Function.Surjective p.toEmbedding from p.surjective) j
  rw [mul_apply, mul_apply, rename_eval,
    show g x ∘ p.toEmbedding = x from funext (a x)]
  exact a _ _

lemma exists_addr (p : Equiv.Perm ℕ) (h : ∀ i ∉ I, p i = i) (fin : I.Finite) :
    ∃ g : Gate, g.On I ∧ g.Addr p := by
  let t := Equiv.arrowCongr p (Equiv.refl Bool)
  have ht : Based t I := {
    out := fun x i hi => congrArg x (p.symm_apply_eq.mpr (h i hi).symm)
    agree := fun {_ _} e i hi => e (p.symm i) (by
      by_contra hn
      have eq := h _ hn
      rw [p.apply_symm_apply] at eq
      exact hn (eq ▸ hi))
  }

  exact ⟨⟨t, fin.toFinset, by rwa [fin.coe_toFinset]⟩, ht,
    fun x i => congrArg x (p.symm_apply_apply i)⟩

/-- Implement a partial address permutation by a gate. -/
lemma exists_addr_between (e f : ℕ ↪ ℕ) (fin : I.Finite) :
    ∃ g : Gate, g.On (e '' I ∪ f '' I) ∧
      ∃ p : Equiv.Perm ℕ, g.Addr p ∧ ∀ i ∈ I, p (e i) = f i := by
  classical
  let S := e '' I ∪ f '' I
  let E : I → S := fun i => ⟨e i,.inl ⟨i,i.property,rfl⟩⟩
  let F : I → S := fun i => ⟨f i,.inr ⟨i,i.property,rfl⟩⟩
  have := fin.fintype
  obtain ⟨p,h⟩ := Equiv.Perm.exists_extending_pair E F
    (fun _ _ k => Subtype.ext (e.injective (congrArg Subtype.val k)))
    (fun _ _ k => Subtype.ext (f.injective (congrArg Subtype.val k)))
  obtain ⟨g,on,addr⟩ := exists_addr (I := S) (Equiv.Perm.ofSubtype p)
    (fun _ hi => Equiv.Perm.ofSubtype_apply_of_not_mem p hi)
    ((fin.image e).union (fin.image f))
  refine ⟨g,on,_,addr, fun i hi => ?_⟩
  change Equiv.Perm.ofSubtype p (E ⟨i,hi⟩) = _
  simp [h,F]

end Gate

namespace Chamber

lemma rename_trans (z : Chamber) (e f : ℕ ↪ ℕ) :
    z.rename (e.trans f) = (z.rename e).rename f :=
  Chamber.ext (Gate.rename_trans ..) (Finsupp.embDomain_trans_apply ..)

@[simp] lemma rename_refl (z : Chamber) : z.rename (.refl ℕ) = z :=
  Chamber.ext (Gate.rename_refl _) (by simp [Finsupp.embDomain_refl])

lemma On.rename_congr {z : Chamber} (h : z.On I) (ef : EqOn e f I) :
    z.rename e = z.rename f := by
  refine Chamber.ext (h.gate.rename_congr ef) ?_
  simp only [vec_rename, Finsupp.embDomain_eq_mapDomain]
  exact Finsupp.mapDomain_congr (fun _ hi => ef (h.support hi))

lemma On.rename_eq {z : Chamber} (h : z.On I) (he : EqOn e id I) :
    z.rename e = z :=
  (h.rename_congr (f := .refl _) he).trans (rename_refl _)

def bits (z : Chamber) : Finset ℕ := z.gate.bits ∪ z.vec.support

lemma on_iff (z : Chamber) : z.On I ↔ ↑z.bits ⊆ I := by
  rw [bits, Finset.coe_union, union_subset_iff, ← Gate.on_iff]
  exact ⟨fun h => ⟨h.gate,h.support⟩, fun h => ⟨h.1,h.2⟩⟩

lemma on_bits (z : Chamber) : z.On z.bits :=
  z.on_iff.mpr (Subset.refl _)

end Chamber
end OAI.NumberTheory.ShaFiniteness
