module

public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.Porthole.Core
public import OAI.NumberTheory.Langlands.WireSys.Spectate
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-! # Rote, with unit-sized prefix battery -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Porthole

open CategoryTheory.Langlands
open scoped Ac

variable {A C : Ac.{0}} [Tensor A] [Abel C] [Measured C]
  {F : AF A C} (p : Porthole F)
  (a : A) (h : p.sys.mass a = 1)

@[instance_reducible]
def prefixPort : Porthole ((tLeft a).seq F) where
  ten := p.ten.spectate a
  W := p.W
  pos := p.pos
  unit := by
    rw [show ((tLeft a).seq F) _ = F (a ⊗ₒ tUnit A) from rfl,
      p.len_val,p.rank_tensor,p.rank_unit,← p.mass_eq,h,mul_one,mul_one]
  sz {X} P Y := by
    change (len C).sb ((F.iso (tAssoc a X Y)).hom.push (p.cyl Y P)) =
      _ * p.rank (a ⊗ₒ Y)
    rw [(len C).sb_push_monic (IsoA.hom_monic _),p.rank_tensor,← p.mass_eq,h,one_mul]
    exact p.sz ..


lemma prefix_wr {x y} (f : Mor (F (a ⊗ₒ x)) (F (a ⊗ₒ y))) (z : A) :
    p.active.wr f z ≫ₐ F.map (tAssoc a y z).hom =
    F.map (tAssoc a x z).hom ≫ₐ (p.prefixPort a h).active.wr (X := x) (X' := y) f z := by
  let l := (tLeft a).seq ((tRight z).seq F)
  let r := (tRight z).seq ((tLeft a).seq F)
  let t : AT l r := ⟨fun x => F.map (tAssoc a x z).hom, by
    intro x y g
    change F.map ((a ◁ₐ g) ▷ₐ z) ≫ₐ _ = _ ≫ₐ F.map (a ◁ₐ (g ▷ₐ z))
    rw [← F.map_seq,← F.map_seq,tAssoc_nat₂]⟩
  apply t.natural_of_graph
  change (F.map _).push (l.graphSb _) ≤ r.graphSb _
  have g : p.cyl z (((tLeft a).seq F).graphSb (X := x) (Y := y) f) =
      l.graphSb (p.active.wr f z) :=
    (p.ten.cylWireHom z).wireSb_graph_seq (tLeft a) f
  rw [← g]
  exact ((p.prefixPort a h).ten.cyl_graph f z).le

variable {B : Ac.{0}} [Tensor B] [Abel B] [Measured B] {r : TFun B A}

lemma prefix_rote (w : p.active.Rote r) : (p.prefixPort a h).active.Rote r := by
  intro x n g
  convert! w (x := a ⊗ₒ x) n g using 1
  funext q
  symm
  rw [← (len C).rk_seq_monic _ (F.iso (tAssoc a x (r q.tgt))).hom_monic]
  conv_rhs =>
    rw [← (len C).rk_epic_seq (F.iso (tAssoc a x (r q.src))).hom_epic]
  refine congrArg _ ?_
  unfold Active.trial
  change Mor.postHom _ _ = Mor.preHom _ _
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (_ ≫ₐ F.map ((a ⊗ₒ x) ◁ₐ _)) ≫ₐ F.map (tAssoc _ _ _).hom =
    F.map (tAssoc _ _ _).hom ≫ₐ _ ≫ₐ F.map (a ◁ₐ x ◁ₐ _)
  rw [Mor.seq_assoc,← F.map_seq,tAssoc_nat₃,F.map_seq,raₐ% p.prefix_wr a h]

end OAI.NumberTheory.Langlands.Porthole
