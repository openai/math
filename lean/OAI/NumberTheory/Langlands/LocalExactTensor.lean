module

public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.LocalExactBL
public import OAI.NumberTheory.Langlands.BLTensor
public import OAI.NumberTheory.Langlands.Upgrade

/-! Local passage on tensors of bundles. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands
open scoped Ac

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C]
variable {D : Ac} [Abel D] [TauDepth D] [Measured D] [LocalCore D]
  [SemTensor D] [TailTensor D]

namespace AF.LocalExact

variable {F : STFun C D}

/-- The semimonoidal functor, irrespective of unit. -/
@[instance_reducible] def fbS (h : F.toAF.LocalExact) : STFun (FB C) (FB D) where
  toAF := h.fb
  mul A B := FB.mkIso (fun _ ↦ F.mul _ _) (fun k ↦ F.mul_nat (down A k) (down B k))
  mul_nat f g := FB.ext fun d ↦ F.mul_nat ((win d).map f) ((win d).map g)
  assoc A B Z := FB.ext fun d ↦ F.assoc (win d A) (win d B) (win d Z)
  braid A B := FB.ext fun d ↦ F.braid (win d A) (win d B)

end AF.LocalExact

namespace STFun

/-- Tensorial local passage. On top of the local-exact predicate for the
underlying functor, require that the virtual unit maps to a virtual unit
(only up to isomorphism; no coherence required here). -/
structure LocalTensor (F : STFun C D) : Prop extends F.toAF.LocalExact where
  unital : Nonempty (IsoA (winUnit D) (toLocalExact.fb (winUnit C)))

namespace LocalTensor

variable {F : STFun C D} (h : F.LocalTensor)

@[instance_reducible] def fbT (h : F.LocalTensor) : TFun (FB C) (FB D) :=
  h.fbS.upgrade h.unital

theorem win_mul (d : ℝ) (A B : FB C) :
    (win d).map (h.fbT.mul A B).hom = (F.mul (win d A) (win d B)).hom := rfl

@[instance_reducible] def bfT (h : F.LocalTensor) : TFun (BF C) (BF D) :=
  { (BF.loc C).descT (BF.monoidal C) (h.fbT.seq (bdT D)) h.inverts with toAF := h.bf }

open BF BL

variable {A B R S : FB C}

def mulIso (A B : FB C) :
    IsoA (bd D (h.fb A ⊗ₒ h.fb B)) (bd D (h.fb (A ⊗ₒ B))) :=
  (bd D).iso (h.fbT.mul A B)

theorem bfT_mul (A B : FB C) :
    h.bfT.mul (bd C A) (bd C B) = h.mulIso A B :=
  IsoA.ext (Mor.aid_seq (h.mulIso A B).hom)

theorem bmap_tensor (f : Mor (bd C A) (bd C R)) (g : Mor (bd C B) (bd C S)) :
    btensor (h.bmap f) (h.bmap g) ≫ₐ (h.mulIso R S).hom =
      (h.mulIso A B).hom ≫ₐ h.bmap (btensor f g) := by
  rw [← bfT_mul, ← bfT_mul]
  exact h.bfT.mul_nat f g

theorem bl_tensor (L : BL A) (M : BL B) :
    h.bl (L.tensor M) = act (h.mulIso A B) ((h.bl L).tensor (h.bl M)) := by
  obtain ⟨R,a,rfl⟩ := L.exists_chart
  obtain ⟨S,b,rfl⟩ := M.exists_chart
  have e :
      (h.mulIso R S).trans (h.biso (btensorIso a b)) =
        (btensorIso (h.biso a) (h.biso b)).trans (h.mulIso A B) :=
    IsoA.ext (h.bmap_tensor a.hom b.hom).symm
  rw [tensor_chart]
  simp only [AF.LocalExact.bl_act, AF.LocalExact.bl_base]
  rw [tensor_chart, ← act_trans, ← e, act_trans, mulIso, act_bd_base]

variable {E : Ac} [Abel E] [TauDepth E] [Measured E] [LocalCore E]
  [SemTensor E] [TailTensor E]

include h in
theorem seq {G : STFun D E} (k : G.LocalTensor) :
    (F.seq G).LocalTensor where
  toLocalExact := h.toLocalExact.seq k.toLocalExact
  unital := ⟨(h.fbT.seq k.fbT).unit⟩

end LocalTensor
end STFun
end OAI.NumberTheory.Langlands
