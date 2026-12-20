module
public import OAI.NumberTheory.ShaAV.PV.Morphisms

/-! # Projective subspaces -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV.PV

variable (X : PV) {s : Set X}

/-- Closed subspace. -/
abbrev sub (h : X.IsClosed s) : PV where
  pts := s
  ι := X.ι
  coord x := X.coord x
  coord_injective := X.coord_injective.comp Subtype.val_injective
  normalized x := X.normalized x
  cut := by
    intro u hu hv
    obtain ⟨x,rfl⟩ := X.cut hu fun d p hp h0 => hv d p hp fun y => h0 y
    refine ⟨⟨x,?_⟩,rfl⟩
    refine X.isClosed_iff.mp h x fun d f hf h0 => ?_
    obtain ⟨p,hp,rfl⟩ := X.mem_forms.mp hf
    simp only [ev_apply] at h0 ⊢
    exact hv d p hp fun y => h0 y y.2

theorem reg_val (h : X.IsClosed s) : (X.sub h).Reg X Subtype.val := by
  intro x
  refine ⟨1,1,one_ne_zero,fun i => ?_⟩
  rw [one_mul]
  exact (X.sub h).var_mem i

theorem Reg.subtype_mk {X Y : PV} {s : Set Y} {φ : X → Y}
    (r : X.Reg Y φ) (h : Y.IsClosed s) (mem : ∀ x, φ x ∈ s) :
    X.Reg (Y.sub h) (fun x => ⟨φ x, mem x⟩) := r


open Filter Topology

theorem sub_embedding (h : X.IsClosed s) :
    @IsEmbedding _ _ (X.sub h).top X.top Subtype.val := by
  letI := X.top
  letI : TopologicalSpace s := (X.sub h).top
  refine ⟨isInducing_iff_nhds.mpr (fun x => le_antisymm
    (tendsto_iff_comap.mp ((X.reg_val h).tendsto x)) ?_), Subtype.val_injective⟩
  intro t hmem
  obtain ⟨d,f,hf,hx,hsub⟩ := (X.sub h).mem_nhds.mp hmem
  obtain ⟨p,hp,rfl⟩ := (X.sub h).mem_forms.mp hf
  have e (y : s) : (X.sub h).ev p y = X.ev p y := by rw [ev_apply, ev_apply]
  rw [e] at hx
  exact mem_comap.mpr ⟨_,
    (X.isOpen_support (X.ev_mem hp)).mem_nhds hx,
    fun y hy => hsub (by rwa [Function.mem_support, e])⟩

theorem sub_top (h : X.IsClosed s) :
    (X.sub h).top = TopologicalSpace.induced Subtype.val X.top := by
  letI := X.top
  letI : TopologicalSpace s := (X.sub h).top
  exact (X.sub_embedding h).eq_induced

theorem irred_sub (h : X.IsClosed s) :
    (X.sub h).Irred ↔ @IsIrreducible _ X.top s := by
  unfold Irred
  rw [X.sub_top h]
  exact (@isIrreducible_iff_irreducibleSpace _ X.top s).symm
