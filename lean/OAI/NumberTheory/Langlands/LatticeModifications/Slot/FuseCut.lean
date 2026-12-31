module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Lot.RollCut
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.GlassBlade
import OAI.CategoryTheory.Langlands.ReductionTensor
import OAI.NumberTheory.Langlands.TensorSbBasic
import Mathlib.Data.Finset.Lattice.Prod

/-!
# Wiring the blade cost for a duet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open CategoryTheory.Langlands

open scoped Ac

private lemma joins {α β ι : Type*} [SemilatticeSup α] [SemilatticeSup β]
    [OrderBot α] [OrderBot β] (f : α → β) (b : f ⊥ = ⊥)
    (h : ∀ x y, f (x ⊔ y) = f x ⊔ f y) (s : Finset ι) (g : ι → α) :
    f (s.sup g) = s.sup (fun i => f (g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using b
  | insert _ _ _ ih => rw [Finset.sup_insert,Finset.sup_insert,h,ih]


private lemma tensors {C : Ac} [Abel C] [SemTensor C] [TensorRightExact C]
    {X Y Z : C} {ι κ : Type} [Fintype ι] [Fintype κ]
    (x : ι → Sb X) (y : κ → Sb Y) (f : Mor (X ⊗ₒ Y) Z) :
    Finset.univ.sup (fun i : ι × κ => f.push ((x i.1).tensor (y i.2))) =
    f.push ((Finset.univ.sup x).tensor (Finset.univ.sup y)) := by
  refine (joins _ f.push_bot f.push_sup _ (fun i : ι × κ => (x i.1).tensor (y i.2))).symm.trans ?_
  congr 1
  rw [← Finset.univ_product_univ,Finset.sup_product_left]
  refine Eq.trans ?_ (joins (·.tensor (Finset.univ.sup y)) (Sb.bot_tensor ..)
    (fun _ _ => Sb.sup_tensor ..) _ x).symm
  refine Finset.sup_congr rfl (fun i _ => ?_)
  exact (joins (Sb.tensor (x i)) (Sb.tensor_bot ..) (Sb.tensor_sup _) _ y).symm

open FieldSetup Rates
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
variable {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [GenericKit.{0}]

variable [LocalCore C] [SemTensor C] [TailTensor C]

open BLine Cyc Filter

variable {s : Screen R p} {D : Vox R p C} {d : Diary p C}


variable {X Y : FB C}

/-- Wiring back a product input by an isomorphism. -/
def Glass.fuse (g : Glass d X) (e : IsoA X Y) : Glass d Y :=
  {g with f := (e.inv ⊗ₐ aid g.Q) ≫ₐ g.f}

lemma Glass.fuse_cost (g : Glass d X) (e : IsoA X Y) (z : Cyc.K p) (t : ℝ)
    (W : Sb (win t X)) :
    (g.fuse e).cost z t (((win t).map e.hom).push W) = g.cost z t W := by
  unfold cost
  dsimp only [fuse]
  rw [AF.map_seq,Mor.seq_push,FB.win_tensor_map,AF.map_aid,Sb.push_tensor,
    Mor.aid_push,← Mor.seq_push,← AF.map_seq,e.hom_inv,AF.map_aid,Mor.aid_push]
  rfl

namespace Lot

variable (L M : Lot S)

abbrev Both := Sum.elim L.Jobs M.Jobs

omit [GenericKit] in
lemma both_mass : ∏ i, (L.Both M i).mass = L.dose * M.dose := by
  rw [Fintype.prod_sum_type,← prod_mass,← prod_mass]; rfl

abbrev bothLab (R : RateAtlas K) := (L.lab R).prod (M.lab R)

abbrev bothParts (R : RateAtlas K) :=
  sumParts L.Jobs M.Jobs (L.staves R) (M.staves R)

lemma both_cut {q : l.Quake} {N N' : ℕ} (t : ℝ)
    (e : IsoA (L.wire D ⊗ₒ M.wire D) (D.wire (L.bothLab M R)))
    (he : ∀ x y, D.weave.mul x y = ((gen C).map e.hom).push (x.tensor y))
    (P : Fin N → Pose q) (Q : Fin N' → Pose q) :
    (Finset.univ.sup fun i : Fin N × Fin N' => genRed t
      (strum D (L.Both M) (L.bothParts M R)
        (sumRoutes _ _ (L.song (P i.1)) (M.song (Q i.2))))) =
    ((win t).map e.hom).push ((L.sum D t P).tensor (M.sum D t Q)) := by
  refine Eq.trans ?_ (tensors (fun i => genRed t (L.cut D (P i)))
    (fun i => genRed t (M.cut D (Q i))) _)
  refine Finset.sup_congr rfl (fun i _ => ?_)
  unfold Both bothParts
  rw [strum_sum,strum_cut,strum_cut,he,genRed_push
    (show e.hom.StrictMono from fun r => ((win r).iso e).hom_monic),genRed_tensor]

end Lot
end OAI.NumberTheory.Langlands.LatticeModifications.Slot
