module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Probes
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.TriDiagram
public import OAI.NumberTheory.Transcendence.Groups.RSys.ProjLine
public import OAI.NumberTheory.Transcendence.Groups.Lie.Theory

/-! # Three-step criterion for comparison systems -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.ThreeStep

open Matrix Groups

variable {K : IntermediateField ℚ ℂ} {I J : Type*}
variable {n m k : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq k] [Fintype k]
variable (D : TriDiagram n m k)
variable (X : RSys K I n) (L : RSys K I m) (A : RSys K I k) (t : RSys K I Unit)

/-- Span of the images of the Tate line. -/
def lineHull : Submodule ℂ (m → ℂ) :=
  Submodule.span ℂ {y | ∃ f, t.IsHom L f ∧ ∃ z, f *ᵥ z = y}

/-- Compatibility of systems in a three-step diagram. -/
structure Compatible : Prop where
  inc : L.IsHom X D.inc
  bd : X.IsHom (RSys.unit K I) D.bd
  cap : L.IsHom A D.cap
  le : LinearMap.ker D.cap.mulVecLin ≤ lineHull L t

variable {D X L A t}


lemma lineHull_restrict (r : J → I) :
    lineHull L t ≤ lineHull (L.restrict K r) (t.restrict K r) := by
  apply Submodule.span_mono
  rintro _ ⟨_,hf,h⟩
  exact ⟨_,hf.restrict le_rfl r,h⟩

lemma joint_on_lineHull {g : GL m ℂ} {c : GL Unit ℂ} (h : (c,g) ∈ t.joint L)
    {y} (hy : y ∈ lineHull L t) :
    g.val *ᵥ y = (gl1 c).val • y := by
  refine LinearMap.eqOn_span (f := g.val.mulVecLin)
    (g := (gl1 c).val • LinearMap.id) ?_ hy
  rintro _ ⟨f,hf,z,rfl⟩
  have he : c.val *ᵥ z = (gl1 c).val • z := by
    ext
    simp [mulVec, dotProduct, gl1_val]
  rw [mulVecLin_apply, mulVec_mulVec, ← hf.joint_comm h, ← mulVec_mulVec, he, mulVec_smul]
  rfl

namespace Compatible

lemma restrict (H : Compatible D X L A t) (r : J → I) :
    Compatible D (X.restrict K r) (L.restrict K r) (A.restrict K r) (t.restrict K r) :=
  ⟨H.inc.restrict le_rfl r, H.bd.restrict le_rfl r, H.cap.restrict le_rfl r,
    H.le.trans (lineHull_restrict r)⟩


lemma lift_T (H : Compatible D X L A t) (i : I) :
    D.Lift (X.T i) (L.T i) (A.T i) (gl1 (t.T i)).val where
  inc := (H.inc.comm _).symm
  cap := (H.cap.comm _).symm
  bd := by rw [H.bd.comm]; exact Matrix.one_mul _
  ker _ hy := joint_on_lineHull (t.gen_mem_joint L (.inl i)) (H.le hy)

end Compatible

variable (X t)

/-- The system on which we will need the span condition. -/
abbrev testSys :=
  (X.sum (RSys.unit K I)).sum ((X.dual.lineTwist t).sum t)

variable {X t}
variable {u : Type} [DecidableEq u] [Fintype u] {Z : RSys K I u}

lemma Compatible.lift_proj (H : Compatible D X L A t)
    (hx : X.GeneratedBy Z) (hl : L.GeneratedBy Z)
    (ha : A.GeneratedBy Z) (ht : t.GeneratedBy Z) (g : Z.group) :
    D.Lift (hx.proj g).val (hl.proj g).val (ha.proj g).val (gl1 (ht.proj g).val).val where
  inc := (H.inc.proj_comm hl hx g).symm
  cap := (H.cap.proj_comm hl ha g).symm
  bd := by
    have hu : (RSys.unit K I).GeneratedBy Z := RSys.GeneratedBy.unit _
    rw [H.bd.proj_comm hx hu, hu.proj_unit]
    exact Matrix.one_mul _
  ker _ hy := joint_on_lineHull (ht.projs_mem_joint hl g) (H.le hy)


abbrev TestIdx (n : Type) := (n ⊕ Unit) ⊕ (n ⊕ Unit)

/-- Extract the linear test from a block matrix. -/
private def extract : Matrix (TestIdx n) (TestIdx n) ℂ →ₗ[ℂ] Matrix n n ℂ × Matrix n n ℂ where
  toFun M :=
    (M.toBlocks₁₁.toBlocks₁₁ - M.toBlocks₁₁.toBlocks₂₂ () () • 1,
      M.toBlocks₂₂.toBlocks₁₁ᵀ - M.toBlocks₂₂.toBlocks₂₂ () () • 1)
  map_add' A B := by ext <;> simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, add_mul] <;> abel
  map_smul' c A := by ext <;> simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, mul_sub, mul_assoc]

private lemma extract_block (g : GL n ℂ) (c : GL Unit ℂ) :
    extract (glSum (glSum (g, 1), glSum (gl1 c • glDual g, c))).val =
      test g (gl1 c).val := by
  simp [extract, glSum_val, glDual_val, test, smul_sub, gl1_val]

  rfl

namespace Compatible

section

variable (H : Compatible D X L A t)
variable (hx : X.GeneratedBy Z) (hl : L.GeneratedBy Z)
variable (ha : A.GeneratedBy Z) (ht : t.GeneratedBy Z)

include H hx hl ha ht

lemma lowers {g} (hg : g ∈ X.group) : Lowers D.wt 0 g.val := by
  obtain ⟨z,hz⟩ := hx.surjective_proj ⟨g,hg⟩
  have h := (H.lift_proj hx hl ha ht z).lowers
  rwa [hz] at h

lemma match_lift {a : GL k ℂ} {c : GL Unit ℂ}
    (h : glSum (a,c) ∈ (A.sum t).group) :
    ∃ g ∈ X.group, ∃ l, D.Lift g l a (gl1 c).val := by
  obtain ⟨z,hz⟩ := (ha.sum ht).surjective_proj ⟨_,h⟩
  have e : glSum ((ha.proj z).val, (ht.proj z).val) = glSum (a,c) := by
    rw [← ha.proj_sum ht, hz]
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (glSum_injective e)
  exact ⟨_, (hx.proj z).prop, _, H.lift_proj hx hl ha ht z⟩


private lemma extract_span :
    Submodule.span ℂ (Set.range fun b : (testSys X t).group => b.val.val) ≤
      (Submodule.span ℂ (testSet X.group D.wt)).comap extract := by
  let hu := RSys.GeneratedBy.unit Z
  let hy := hx.dual.lineTwist ht
  rw [Submodule.span_le]
  rintro _ ⟨b,rfl⟩
  obtain ⟨z,rfl⟩ := ((hx.sum hu).sum (hy.sum ht)).surjective_proj b
  refine Submodule.subset_span
    ⟨_, (hx.proj z).prop, _, (H.lift_proj hx hl ha ht z).ends, ?_⟩
  beta_reduce
  rw [(hx.sum hu).proj_sum (hy.sum ht), hx.proj_sum hu, hy.proj_sum ht,
    hx.dual.proj_lineTwist ht, hx.proj_dual, hu.proj_unit]
  exact extract_block _ _

end

set_option backward.isDefEq.respectTransparency false in
private lemma exists_joint (X : RSys K I n) (L : RSys K I m) (A : RSys K I k) (t : RSys K I Unit) :
    ∃ (d : FI) (Y : RSys K I d),
      X.GeneratedBy Y ∧ L.GeneratedBy Y ∧ A.GeneratedBy Y ∧ t.GeneratedBy Y := by
  refine ⟨.of _, X.sum (L.sum (A.sum t)), ?_⟩
  simp_rw [← RSys.sum_generatedBy_iff]
  exact .refl _


end Compatible

variable {r : J → I}

/-- Hodge weight input to the three-step criterion, over the smaller slot set. -/
structure Weights (X : RSys K I n) (A : RSys K I k) (t : RSys K I Unit) where
  w : ℂˣ → I
  S : ℂˣ →* GL n ℂ
  reg : Regular S
  X_T (z : ℂˣ) : X.T (w z) = S z
  A_T (z : ℂˣ) : (A.T (w z)).val = (z : ℂ)^(-1 : ℤ) • 1
  t_T (z : ℂˣ) : (gl1 (t.T (w z))).val = (z : ℂ)^(-2 : ℤ)

lemma Compatible.onGr (H : Compatible D X L A t) (W : Weights X A t) :
    OnGr D.wt W.S := by
  intro z
  have h := H.lift_T (W.w z)
  rw [W.X_T, W.t_T] at h
  exact h.onGr z (W.A_T z)

lemma integrates [TangentTheory] (X : RSys K I n) : Integrates X.group :=
  fun f hf hd => LieTheory.cochar_mem X.zClosed_group f hf (hd _)

/-- Fullness criterion on a three-step system. -/
theorem Compatible.fullOn [TangentTheory] (H : Compatible D X L A t)
    (W : Weights (X.restrict K r) (A.restrict K r) (t.restrict K r))
    (pure : (A.sum t).FullOn r)
    (span : ∀ i, ((testSys X t).T i).val ∈ Submodule.span ℂ
      (Set.range fun b : ((testSys X t).restrict K r).group => b.val.val)) :
    X.FullOn r := by
  rw [RSys.fullOn_iff]
  intro i
  obtain ⟨_,_,hx,hl,ha,ht⟩ := exists_joint X L A t
  have C := H.restrict r
  obtain ⟨_,_,hx',hl',ha',ht'⟩ := exists_joint (X.restrict K r) (L.restrict K r)
    (A.restrict K r) (t.restrict K r)
  refine threeStep (integrates _) (C.onGr W) W.reg D.wt_mono rfl rfl
    (fun _ => C.lowers hx' hl' ha' ht') ?_
    (H.lowers hx hl ha ht (X.group.inv_mem (X.T_mem_group i))) ?_
    (H.lift_T i).ends ?_
  · intro z
    rw [← W.X_T]
    exact RSys.T_mem_group _ _
  · obtain ⟨_,hg,_,h⟩ := C.match_lift hx' hl' ha' ht' (a := A.T i) (c := t.T i) (pure.mem i)
    exact ⟨_, hg, (H.lift_T i).approx h⟩
  · rw [← extract_block]
    exact C.extract_span hx' hl' ha' ht' (span i)

end OAI.NumberTheory.Transcendence.MixedTate.ThreeStep
