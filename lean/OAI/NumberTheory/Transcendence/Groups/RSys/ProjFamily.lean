module

public import OAI.NumberTheory.Transcendence.Groups.RSys.ProjTorsor
public import OAI.NumberTheory.Transcendence.Groups.RSys.ISum
public import OAI.NumberTheory.Transcendence.Groups.RSys.ITens
public import OAI.NumberTheory.Transcendence.Groups.RSys.RegularBlock

/-!
# Projections for indexed sums and tensor products
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix MatrixApprox

variable {ι : Type} [Fintype ι] {m n : ι → Type}

lemma Regular.piKronecker {X : Type} [Preaffine X]
    {f : ∀ i, X → Matrix (m i) (n i) ℂ} (hf : ∀ i, Regular (f i)) :
    Regular (fun x => piKronecker (fun i => f i x)) :=
  regular_matrix fun a b => regular_finsetProd _
    (fun i _ => (hf i).matrix_apply (a i) (b i))

variable [DecidableEq ι] [∀ i, DecidableEq (m i)] [∀ i, Fintype (m i)]

lemma regular_glITens : Regular (glITens (m := m) (R := ℂ)) :=
  regular_units_hom _ (.piKronecker (fun i => (regular_apply i).units_val))

section

variable (k : Type) [Field k] [Algebra k ℂ]

lemma equivariant_glBlock : EquivariantOver k (glBlock (d := m) (R := ℂ)) :=
  fun _ _ => twist_glBlock _

lemma equivariant_glITens : EquivariantOver k (glITens (m := m) (R := ℂ)) :=
  fun _ _ => twist_glITens _

end

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*} {q r : Type}
variable [DecidableEq q] [Fintype q] [DecidableEq r] [Fintype r]
variable {X : ∀ i, RSys K I (m i)} {Y : RSys K I q} {Z : RSys K I r}
variable (h : ∀ i, (X i).GeneratedBy Y)

omit [DecidableEq ι] [Fintype ι] in
lemma proj_family (hz : Z.GeneratedBy Y) {f : (∀ i, GL (m i) ℂ) →* GL r ℂ}
    (hf : Regular f) (hr : EquivariantOver ℚ f)
    (he : ∀ j, Z.gen j = f (fun i => (X i).gen j)) (g : Y.group) :
    (hz.proj g).val = f (fun i => ((h i).proj g).val) := by
  let G := MonoidHom.pi (fun i => (h i).rep)
  have hG : Regular G := regular_pi (fun i => (h i).regular_rep)
  have hrG : RationalOn ℚ G := rationalOn_pi_iff.mpr (fun i => (h i).rationalOn_rep)
  exact hz.proj_val_eq (hf.monoidHom_comp hG) (hr.comp_rationalOn hrG)
    (fun j => by
      rw [he, MonoidHom.comp_apply]
      apply congrArg
      funext i
      exact congrArg Subtype.val ((h i).proj_genElt j)) g

lemma proj_iSum (g : Y.group) :
    ((GeneratedBy.iSum h).proj g).val = glBlock (fun i => ((h i).proj g).val) :=
  proj_family h _ regular_glBlock (equivariant_glBlock _) (iSum_gen X) g

lemma proj_iTens (g : Y.group) :
    ((GeneratedBy.iTens h).proj g).val = glITens (fun i => ((h i).proj g).val) :=
  proj_family h _ regular_glITens (equivariant_glITens _) (iTens_gen X) g

lemma projTorsor_iSum (a : Y.torsor) :
    ((GeneratedBy.iSum h).projTorsor a).val = glBlock (fun i => ((h i).projTorsor a).val) := by
  simp only [GeneratedBy.projTorsor_val, proj_iSum h, iSum_P, ← map_mul]
  rfl

lemma projTorsor_iTens (a : Y.torsor) :
    ((GeneratedBy.iTens h).projTorsor a).val = glITens (fun i => ((h i).projTorsor a).val) := by
  simp only [GeneratedBy.projTorsor_val, proj_iTens h, iTens_P, ← map_mul]
  rfl

lemma mem_group_iSum_iff {x} :
    x ∈ (iSum X).group ↔ ∃ g : Y.group, glBlock (fun i => ((h i).proj g).val) = x := by
  simp_rw [← proj_iSum]
  constructor
  · intro hx
    obtain ⟨g, hg⟩ := (GeneratedBy.iSum h).surjective_proj ⟨x, hx⟩
    exact ⟨g, congrArg Subtype.val hg⟩
  · rintro ⟨_, rfl⟩
    exact Subtype.property _

lemma mem_torsor_iSum_iff {x} :
    x ∈ (iSum X).torsor ↔ ∃ a : Y.torsor, glBlock (fun i => ((h i).projTorsor a).val) = x := by
  simp_rw [← projTorsor_iSum]
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := (GeneratedBy.iSum h).surjective_projTorsor ⟨x, hx⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  · rintro ⟨_, rfl⟩
    exact Subtype.property _

lemma ker_proj_iSum :
    (GeneratedBy.iSum h).proj.ker = ⨅ i, (h i).proj.ker := by
  ext g
  simp only [Subgroup.mem_iInf, MonoidHom.mem_ker, Subtype.ext_iff, Subgroup.coe_one]
  rw [proj_iSum h, ← map_one glBlock, glBlock_injective.eq_iff, funext_iff]
  rfl

variable (X)

lemma eq_glBlock_proj (g : (iSum X).group) :
    g.val = glBlock (fun i => ((generatedBy_iSum X i).proj g).val) := by
  rw [← proj_iSum, GeneratedBy.proj_refl]
  rfl

lemma proj_glBlock (x) (hx : glBlock x ∈ (iSum X).group) (i) :
    ((generatedBy_iSum X i).proj ⟨glBlock x, hx⟩).val = x i :=
  congrFun (glBlock_injective (eq_glBlock_proj X ⟨_, hx⟩).symm) i

lemma eq_glBlock_projTorsor (a : (iSum X).torsor) :
    a.val = glBlock (fun i => ((generatedBy_iSum X i).projTorsor a).val) := by
  rw [← projTorsor_iSum, GeneratedBy.projTorsor_refl]

lemma projTorsor_glBlock (x) (hx : glBlock x ∈ (iSum X).torsor) (i) :
    ((generatedBy_iSum X i).projTorsor ⟨glBlock x, hx⟩).val = x i :=
  congrFun (glBlock_injective (eq_glBlock_projTorsor X ⟨_, hx⟩).symm) i

end RSys
end OAI.NumberTheory.Transcendence.Groups
