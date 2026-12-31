module

public import OAI.NumberTheory.Langlands.Law.Compare.CompareOperator
public import OAI.NumberTheory.Langlands.Law.Amp

/-! # Finite reduction of comparison to operator lists -/

namespace OAI.NumberTheory.Langlands.Law.Compare

open scoped Ac
open Swap

variable {C A : Ac.{0}}

public abbrev Arr (C : Ac.{0}) := Σ x y : C, Mor x y

/-- Would express a natural isomorphism if tested on every arrow. -/
@[expose] public def patch (F G : AF C A) (J : Finset (Arr C)) : Prop :=
  ∃ (t : ∀ x, Mor (F x) (G x)) (u : ∀ x, Mor (G x) (F x)),
    ∀ ⦃x y⦄ (f : Mor x y), ⟨x,y,f⟩ ∈ J →
      F.map f = t x ≫ₐ G.map f ≫ₐ u y ∧
      G.map f = u x ≫ₐ F.map f ≫ₐ t y

theorem retract_eq {X x y : C} {i : Mor x X} {p : Mor X x}
    {j : Mor y X} {q : Mor X y}
    (hx : i ≫ₐ p = aid _) (hy : j ≫ₐ q = aid _) (f : Mor x y)
    (F G : AF C A) (e : IsoA (F X) (G X))
    (h : F.map (p ≫ₐ f ≫ₐ j) ≫ₐ e.hom = e.hom ≫ₐ G.map (p ≫ₐ f ≫ₐ j)) :
    F.map f = (F.map i ≫ₐ e.hom ≫ₐ G.map p) ≫ₐ G.map f ≫ₐ
      (G.map j ≫ₐ e.inv ≫ₐ F.map q) := by
  have h' := congrArg (fun g => F.map i ≫ₐ g ≫ₐ e.inv ≫ₐ F.map q) h
  rw [Mor.seq_assoc,← Mor.seq_assoc e.hom,e.hom_inv,Mor.aid_seq,
    ← F.map_seq,← F.map_seq,Mor.seq_assoc,Mor.seq_assoc,hy,Mor.seq_aid,
    ← Mor.seq_assoc,hx,Mor.aid_seq] at h'
  simpa only [G.map_seq,Mor.seq_assoc] using h'

variable [Tensor A] [Abel A] [Measured A]

theorem aligned {ι : Type} {X : C} (f : ι → Mor X X)
    (F : Bool → AF C A) (h : ∀ a b, own (F a) = own (F b)) :
    Aligned (H := fun s => F s X) (point (fun s i => (F s).map (f i))) := by
  intro I _ x Y Z g a b
  let e := (Fintype.equivFin I).symm
  rw [← e.sum_comp, ← e.sum_comp]
  let v (i) := (x (e i)).elim (aid X) f
  have eq s i : point (H := fun s => F s X) (fun s i => (F s).map (f i)) s (x (e i)) = (F s).map (v i) := by
    dsimp only [v]
    cases x (e i)
    · exact ((F s).map_aid _).symm
    · rfl
  simp only [eq]
  exact congrFun (h a b) ⟨_, ⟨_,_,v⟩, ⟨_,_,fun i => g (e i)⟩⟩

variable [Serre.Available.{0}] {I : Type} (U : UFrame I) [U.CI] [TensorMeasured A]
  [QLinear A] [AllLengths A] [Swap.API]

local notation "B" => ULPlan.cat (U.ranked (fun _ => A))
local notation "D" => U.rankedDiag A

public theorem patch_exists (seed : HasSeed A)
    (F : Bool → AF C A) (h : ∀ a b, own (F a) = own (F b))
    (J : Finset (Arr C)) :
    ∃ V : Bool → B, (∀ s, len B (V s) = 1) ∧
      patch (amp ((F false).seq D) (V false)) (amp ((F true).seq D) (V true)) J := by
  classical
  -- Total vertex supporting J.
  let S := J.image Sigma.fst ∪ J.image (fun a => a.2.1)
  let X := bipro (fun x : S => x.val)
  have : ∀ x, ∃ (i : Mor x X) (p : Mor X x), x ∈ S → i ≫ₐ p = aid x := by
    intro x
    by_cases k : x ∈ S
    · exact ⟨_,_,fun _ => bipro.incl_proj (fun x : S => x.val) ⟨x,k⟩⟩
    · exact ⟨0,0,fun g => (k g).elim⟩
  choose i p k using this
  let v (a : J) := p _ ≫ₐ a.val.2.2 ≫ₐ i _
  obtain ⟨V,e,w,c⟩ := operator _ U seed (aligned v F h)
  let L := amp ((F false).seq D) (V false)
  let R := amp ((F true).seq D) (V true)
  refine ⟨V,w,fun x => L.map (i x) ≫ₐ e.hom ≫ₐ R.map (p x),
    fun x => R.map (i x) ≫ₐ e.inv ≫ₐ L.map (p x), ?_⟩
  intro x y f hf
  have kx := k x (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf))
  have ky := k y (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))
  let r := p x ≫ₐ f ≫ₐ i y
  change IsoA (L X) (R X) at e
  have z : L.map r ≫ₐ e.hom = e.hom ≫ₐ R.map r := c ⟨_,hf⟩
  refine ⟨retract_eq kx ky f L R e z,retract_eq kx ky f R L e.symm ?_⟩
  change R.map r ≫ₐ e.inv = e.inv ≫ₐ L.map r
  apply e.hom_seq_eq_iff.mp
  rw [← Mor.seq_assoc,← z,Mor.seq_assoc,e.hom_inv,Mor.seq_aid]

end OAI.NumberTheory.Langlands.Law.Compare

