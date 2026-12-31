module

public import OAI.NumberTheory.Langlands.GM.WordCoeff
public import OAI.NumberTheory.Langlands.Placed
public import OAI.NumberTheory.Langlands.GM.Shape.WordSpace
public import OAI.NumberTheory.Langlands.GM.Primitive
import OAI.NumberTheory.Langlands.GM.Shape.WordMap
import OAI.NumberTheory.Langlands.Generated
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Word representations
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open _root_.Matrix LAG

variable {n J K : Type} [Fintype n] [DecidableEq n]
  [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  {G : Subgroup (Gl n ℂ)}

namespace Shape

variable (s : Shape n J)

def matrices (G : Subgroup (Gl n ℂ)) : G →* M J ℂ where
  toFun g := s.act g.val
  map_one' := s.act_one
  map_mul' _ _ := s.act_mul _ _

def rep (G : Subgroup (Gl n ℂ)) : FRep ℂ G := FRep.ofMatrix (s.matrices G)

theorem algebraic (G : Subgroup (Gl n ℂ)) : (s.rep G).Algebraic :=
  (FRep.algebraic_ofMatrix_iff _).mpr (s.regular_act.comp regular_subtype_val)

variable {s}

def Stable.subrep {U : Submodule ℂ (J → ℂ)} (h : s.Stable G U) : (s.rep G).Subrep :=
  ⟨U, fun g v hv => h g.val g.property v hv⟩

end Shape

private def Fits (X : FRep ℂ G) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (s : Shape n J), X.Embeds (s.rep G)

private theorem fits_smaller {X Y : FRep ℂ G} (e : X.Embeds Y) : Fits Y → Fits X := by
  rintro ⟨_,_,_,s,h⟩
  exact ⟨_,_,_,s,e.trans h⟩

private theorem fits_prod {X Y : FRep ℂ G} : Fits X → Fits Y → Fits (X.prod Y) := by
  rintro ⟨J,_,_,s,e⟩ ⟨K,_,_,t,e'⟩
  let f := (LinearEquiv.sumArrowLequivProdArrow J K ℂ ℂ).symm
  refine ⟨_,_,_,s.plus t,(e.prod e').trans ⟨⟨f.toLinearMap,?_⟩,f.injective⟩⟩
  intro g
  exact LinearMap.ext fun x => (s.plus_vec t _ x.1 x.2).symm

private theorem fits_pi :
    ∀ ι [Fintype ι], ∀ X : ι → FRep ℂ G, (∀ i, Fits (X i)) → Fits (FRep.pi X) := by
  apply Fintype.induction_empty_option
  · intro α β _ e ih X h
    let := Fintype.ofEquiv β e.symm
    exact fits_smaller (FRep.pi_reindex X e).embeds (ih _ fun i => h (e i))
  · intro X _
    exact fits_smaller (FRep.pi_empty X).embeds ⟨_,_,_,.trivial,0,fun _ _ _ => rfl⟩
  · intro α _ ih X h
    exact fits_smaller (FRep.pi_option X).embeds (fits_prod (h _) (ih _ fun i => h (some i)))

theorem Placed.word (p : Placed G) {X : FRep ℂ G} (hx : X.Algebraic) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (s : Shape n J), X.Embeds (s.rep G) := by
  let b := Module.finBasis ℂ X
  let I := Fin (Module.finrank ℂ X)
  have (t : I × I) : ∃ Y : FRep ℂ G, Fits Y ∧
      ∃ v : Y, ∃ f : Module.Dual ℂ Y,
        ∀ g, b.coord t.1 (X.ρ g (b t.2)) = f (Y.ρ g v) := by
    obtain ⟨J,_,_,s,u,v,h⟩ := exists_word_coeff G _ (hx (b t.2) (b.coord t.1))
    exact ⟨s.rep G,⟨_,_,_,s,.refl _⟩,v,⟨⟨_,dotProduct_add u⟩,fun m => dotProduct_smul m u⟩,h⟩
  choose Y hy using this
  choose v f hf using fun t => (hy t).2
  have h := FRep.subquotient_of_coeffs b Y v f (fun i j => hf (i,j))
  obtain ⟨_,_,_,s,e⟩ := fits_pi _ Y fun t => (hy t).1
  exact ⟨_,_,_,s,(h.trans e.isSubquotient).embeds (p.algebraic (s.algebraic G))⟩

theorem Placed.model (p : Placed G)
    {B : Subfield ℂ} (hb : NF B) (hg : Stable B G)
    {A : Subgroup (Gl n ℂ)} (ha : A ≤ G) (fin : Finite A) (hover : ∀ x ∈ A, Over B x)
    (h : ∀ {J : Type} [Fintype J] [DecidableEq J] (s : Shape n J),
      HasPrimitive (fun g x => (s.act g).mulVec x) B G A) :
    ∃ E, NF E ∧ B ≤ E ∧ ∀ X : FRep ℂ G, X.Algebraic → Model E X := by
  obtain ⟨E,d,le,r⟩ := Primitive.split hb hg ha fin hover
  refine ⟨E,d,le,fun X hx => model_all ?_ hx (p.algebraic hx)⟩
  intro X hx hs
  obtain ⟨J,_,_,s,f⟩ := p.word hx
  refine r (R := (s.rep G).ρ) ?_ (p.algebraic (s.algebraic G)) _ (fun _ _ => rfl) (h s) hs f
  intro σ _ x y e v
  change σ ∘ (s.act x.val).mulVec v = (s.act y.val).mulVec (σ ∘ v)
  rw [← e, s.act_map]
  exact funext (σ.toRingHom.map_mulVec (s.act x.val) v)

end OAI.NumberTheory.Langlands.GM
