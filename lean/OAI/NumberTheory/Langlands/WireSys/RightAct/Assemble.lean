module

public import OAI.NumberTheory.Langlands.WireSys.RightAct.ProductLaw

/-!
# Assembling product systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.RightAct

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {R S T : WireSys C} {G : Type} [Group G]
variable {a : S.RightAct G} {I J K : Type} {X : C}

/-- Attained system realizing the product law. -/
def CanPlace (a : S.RightAct G) (J : Type) : Prop :=
  ∃ R : WireSys C, R.Attained ∧ R.Independent ∧ ∃ f : J → S.Emb R, a.ProductLaw f

/-- Single product system. -/
structure Cube (a : S.RightAct G) (J : Type) where
  D : WireSys C
  attained : D.Attained
  independent : D.Independent
  axis : J → S.Emb D
  generated : (⨆ j, (axis j).range).attain = ⊤
  law : a.ProductLaw axis

theorem CanPlace.cube (h : a.CanPlace J) : Nonempty (a.Cube J) := by
  obtain ⟨R, ha, hi, f, hf⟩ := h
  let U := (⨆ j, (f j).range).attain
  have hh (j) : (f j).range ≤ U :=
    (le_iSup (fun j => (f j).range) j).trans (Sub.le_attain _)
  let g := fun j => (f j).into U (hh j)
  exact ⟨⟨U.sys, (Sub.attainClosed_attain _).attained, U.incl.independent, g,
    Emb.into_generated U hh le_rfl, (ProductLaw.comp_iff U.incl).mp hf⟩⟩

namespace Cube

attribute [instance] attained independent

variable (A : a.Cube I) (B : a.Cube J)

theorem hom_ext {f g : A.D.Emb R}
    (h : ∀ (i : I) {X} (p : S.pred X), f (A.axis i p) = g (A.axis i p)) :
    f = g :=
  Emb.ext_of_generate A.generated (fun i => Emb.ext (h i))

def reindex (f : I ↪ J) : A.D.Emb B.D :=
  (A.law.extend (B.law.reindex f) A.generated).exists.choose

@[simp] theorem reindex_axis (f : I ↪ J) (i : I) (p : S.pred X) :
    A.reindex B f (A.axis i p) = B.axis (f i) p :=
  congrArg (fun e => e p) ((A.law.extend (B.law.reindex f) A.generated).exists.choose_spec i)

def act (z : I → G) : A.D.Emb A.D :=
  (A.law.extend (A.law.twist z) A.generated).exists.choose

@[simp] theorem act_axis (z : I → G) (i : I) (p : S.pred X) :
    A.act z (A.axis i p) = A.axis i (a.act (z i) p) :=
  congrArg (fun e => e p) ((A.law.extend (A.law.twist z) A.generated).exists.choose_spec i)

def action : A.D.RightAct (I → G) where
  act := A.act
  act_one := A.hom_ext fun i _ p => by simp
  act_mul z w := A.hom_ext fun i _ p => by simp [RightAct.act_mul]

theorem act_reindex (f : I ↪ J) (z : J → G) :
    (B.act z).comp (A.reindex B f) = (A.reindex B f).comp (A.act (z ∘ f)) :=
  A.hom_ext fun i _ p => by simp

end Cube

section

variable (B : ∀ J : Type, [Finite J] → a.Cube J)

/-- Assemble a family of single products. -/
def assemble : a.Family where
  D J _ := (B J).D
  axis {J} _ := (B J).axis
  reindex {I J} _ _ := (B I).reindex (B J)
  action J _ := (B J).action
  reindex_refl J _ := (B J).hom_ext fun i _ p => by simp
  reindex_trans {I J K} _ _ _ f g := (B I).hom_ext fun i _ p => by simp
  reindex_axis f i _ p := Cube.reindex_axis _ _ f i p
  act_reindex {I J} _ _ f g _ p :=
    congrArg (fun e => e p) ((B I).act_reindex (B J) f g)

instance : (assemble B).Valid where
  attained J _ := (B J).attained
  independent J _ := (B J).independent
  generated J _ := (B J).generated
  act_axis {J} _ z j _ p := (B J).act_axis z j p
  rank_law {J} _ := (B J).law.glb

end

theorem products_valid_of_canPlace (h : ∀ J : Type, [Finite J] → a.CanPlace J) :
    a.products.Valid :=
  a.products_valid ⟨assemble fun J _ => (h J).cube.some, inferInstance⟩

end OAI.NumberTheory.Langlands.WireSys.RightAct
