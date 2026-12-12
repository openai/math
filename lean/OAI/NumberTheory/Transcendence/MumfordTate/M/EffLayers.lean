module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffEnum
public import OAI.NumberTheory.Transcendence.MumfordTate.A.Generator
public import OAI.NumberTheory.Transcendence.Eff.Matrix

/-!
# Generating geometric expressions
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open AlgebraicGeometry CategoryTheory
open Deep MumfordTate Groups

namespace SysSearch

/-- Existential packaging of a geometric expression with input. -/
structure Package (_pp : PP) (K : IntermediateField ℚ ℂ) where
  i : EFI
  e : GeoExpr K i

variable {pp : PP} {K : IntermediateField ℚ ℂ}

instance [NumberField K] : ERep (Package pp K) :=
  ⟨fun x => getE x.i ∧ₑ x.e.input (geoSeed pp)⟩

@[effect] lemma package_data : Can (ALL (pp : PP) (K : IntermediateField ℚ ℂ) [NumberField K],
    INPUT x : Package pp K, getE x.i ∧ₑ x.e.input (geoSeed pp)) := by
  eff_intro pp K _ (x,h)
  eff_apply h

/-! ## Layers -/

def atoms (pp : PP) (K : IntermediateField ℚ ℂ) : Set (Package pp K) :=
  Set.range fun q : Σ (A : SCell ℚ) (n : ℤ) (i : SEFI),
      A.obj.Frames (algebraMap ℚ ℂ) n i =>
    ⟨q.2.2.1.toEFI, .leaf (q.2.2.2.sys pp K)⟩

def step (s : Set (Package pp K)) : Set (Package pp K) :=
  s ∪
  (Set.range fun _ : Unit => ⟨_, .unit⟩) ∪
  (Set.range fun p : s × s => ⟨_, p.1.val.e.sum p.2.val.e⟩) ∪
  (Set.range fun p : s × s => ⟨_, p.1.val.e.tens p.2.val.e⟩) ∪
  (Set.range fun p : s => ⟨_, p.val.e.dual⟩) ∪
  (Set.range fun p : Σ (x : s) (j : SEFI), Matrix x.val.i j ℚ =>
    ⟨p.2.1.toEFI, p.1.val.e.sub p.2.2⟩)

def level (pp : PP) (K : IntermediateField ℚ ℂ) : ℕ → Set (Package pp K)
  | 0 => atoms pp K
  | n+1 => step (level pp K n)

def built (pp : PP) (K : IntermediateField ℚ ℂ) : Set (Package pp K) :=
  ⋃ n, level pp K n

lemma level_mono : Monotone (level pp K) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [level]
  unfold step
  exact fun _ h => .inl (.inl (.inl (.inl (.inl h))))

/-- Systems given by these expressions (index representation allowed to vary). -/
def covered (pp : PP) (K : IntermediateField ℚ ℂ) : RSys.Pred K (RI K) :=
  fun n _ _ X => ∃ k : ℕ, ∃ _ : ERep n, ∃ e : GeoExpr K (.of n),
    ⟨_, e⟩ ∈ level pp K k ∧ e.Fits X

lemma covered_closed : (covered pp K).TensorClosed := by
  apply RSys.Pred.TensorClosed.of_mono
  · refine ⟨0+1, inferInstance, .unit, ?_, by rw [GeoExpr.Fits]⟩
    rw [level]
    unfold step
    left; left; left; left; right
    exact ⟨(),rfl⟩
  · rintro _ _ _ _ _ _ _ _ ⟨k,_,e,h,hf⟩ ⟨l,_,e',h',hf'⟩
    refine ⟨max k l + 1, inferInstance, e.sum e', ?_, _,_,hf,hf',rfl⟩
    rw [level]
    unfold step
    left; left; left; right
    exact ⟨(⟨_,level_mono (le_max_left k l) h⟩,⟨_,level_mono (le_max_right k l) h'⟩),rfl⟩
  · rintro _ _ _ _ _ _ _ _ ⟨k,_,e,h,hf⟩ ⟨l,_,e',h',hf'⟩
    refine ⟨max k l + 1, inferInstance, e.tens e', ?_, _,_,hf,hf',rfl⟩
    rw [level]
    unfold step
    left; left; right
    exact ⟨(⟨_,level_mono (le_max_left k l) h⟩,⟨_,level_mono (le_max_right k l) h'⟩),rfl⟩
  · rintro _ _ _ _ ⟨k,_,e,h,hf⟩
    refine ⟨k+1, inferInstance, e.dual, ?_, _,hf,rfl⟩
    rw [level]
    unfold step
    left; right
    exact ⟨⟨_,h⟩,rfl⟩
  · rintro a _ _ _ _ _ _ _ f ⟨k,_,e,h,hf⟩ hhom hinj
    obtain ⟨b,rfl⟩ := isRationalPoint_matrix_iff_range.mp hhom.rat
    obtain ⟨r,hr⟩ := SimpleIndex.exists_rep a
    refine ⟨k+1, r, e.sub b, ?_, _,hf,hhom,hinj⟩
    rw [level]
    unfold step
    right
    exact ⟨⟨⟨_,h⟩, ⟨.of a,hr⟩, b⟩, rfl⟩

lemma covered_all [CellEnum] : GeometricAt pp K ≤ covered pp K := by
  refine RSys.Pred.generate_le ?_ covered_closed
  intro i _ _ X h
  obtain ⟨A,d,r,rfl⟩ := h
  obtain ⟨A,rfl⟩ := SCell.surj A
  obtain ⟨t,ht⟩ := SimpleIndex.exists_rep i
  refine ⟨0, t, .leaf (r.sys pp K), ?_, ?_⟩
  · rw [level]
    exact ⟨⟨A,d,⟨.of i,ht⟩,r⟩,rfl⟩
  · rw [GeoExpr.Fits]

/-- Thus, even for externally fixed representation, taking one subobject suffices. -/
lemma covered_fixed [CellEnum] (i : EFI) (X : Sys K i) (h : GeometricAt pp K X) :
    ∃ (p : built pp K) (b : Matrix p.val.i i ℚ),
      (GeoExpr.sub (j := i) p.val.e b).Fits X := by
  obtain ⟨k,t,e,h,hf⟩ := covered_all _ _ _ _ h
  refine ⟨⟨_,Set.mem_iUnion.mpr ⟨k,h⟩⟩,(1 : Matrix i i ℚ),X,hf,?_⟩
  simpa [GeoExpr.Mono] using And.intro (RSys.isHom_id X) mbij_one.1

/-! ## Enumerating -/

variable [BettiBasisAPI] [GeneratorInput]

attribute [local effect] GeneratorInput.rat

lemma seed_rat :
    Can (ALL (pp : PP) (K : IntermediateField ℚ ℂ) [NumberField K],
      ECELL ℚ A, INPUT (d : ℤ) (i : EFI) (r : A.Frames (algebraMap ℚ ℂ) d i),
        geoSeed pp K (r.sys pp K)) := by
  eff_intro' pp K A d i r
  eff_use (0 : Fin 3)
  rw [ite_eq_left rfl]
  eff_split
  · eff
  eff_use displayCell A
  eff_use d
  eff_use r
  eff_split
  · eff
  eff_split
  · eff
  eff_split
  · eff_apply FramesEff.write
    all_goals eff
  · rfl

variable [CellEnum] [FrameEnum]

attribute [local effect] CellEnum.cells

lemma enum_atoms :
    Can (ALL (pp : PP) (K : IntermediateField ℚ ℂ) [NumberField K],
      enumerate (atoms pp K)) := by
  eff_intro pp K _
  unfold atoms
  eff_apply can_enum_range
  · eff_have : embedsEff ℚ
    · eff_use algebraMap ℚ ℂ
      eff
    eff
  eff_intro p
  eff_split
  · eff
  dsimp only
  rw [GeoExpr.input]
  eff_split
  · eff
  eff_split
  · rw [GeoExpr.tag]
    eff
  · eff_apply seed_rat _ _ _ _ p.2.2.1.toEFI
    all_goals eff

omit [FrameEnum] [BettiBasisAPI] [GeneratorInput] in
lemma enum_step :
    Can (ALL (pp : PP) (K : IntermediateField ℚ ℂ) [NumberField K]
        (s : Set (Package pp K)),
      enumerate s ⟶ₑ enumerate (step s)) := by
  eff_intro pp K _ s h
  unfold step
  eff_apply can_enum_union
  eff_apply can_enum_union
  eff_apply can_enum_union
  eff_apply can_enum_union
  eff_apply can_enum_union
  · eff_apply h
  all_goals
    eff_apply can_enum_range
    · eff
    eff_intro p
    eff_split
    · eff
    dsimp only
    rw [GeoExpr.input, GeoExpr.tag]
    eff

@[effect] lemma enum_built :
    Can (ALL (pp : PP) (K : IntermediateField ℚ ℂ) [NumberField K],
      enumerate (built pp K)) := by
  eff_intro pp K _
  unfold built
  eff_apply can_enum_iUnion
  · eff
  eff_apply can_nat_induction
  · rw [level]
    eff_apply enum_atoms
  · eff_intro k h
    rw [level]
    eff_apply enum_step
    eff_apply h

end SysSearch
end OAI.NumberTheory.Transcendence.Effective
