module

public import OAI.NumberTheory.Langlands.TokensStack
public import OAI.NumberTheory.Langlands.SemiAct.ProofTint.RotorTint
import OAI.NumberTheory.Langlands.RotorRank
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Stacking calculus

Context = affine matrix (ungraded).
We need three properties:
* postcomposition of a multiplier corresponds to changing the context;
* with a sum of multipliers in two slots, we can curry to put
  either one into the context;
* evaluation of pencils commutes with the same multiplier operations.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SpinFresh

open scoped Ac
open SemiAct SemiAct.ProofTint
noncomputable section

namespace Methods

variable {N : Ac} [Tensor N] {Y P : N}

structure Pen (Y : N) where
  lead : Spigot Y
  root : Mor lead.carrier (Y ⊗ₒ lead.carrier)

namespace Pen

abbrev pt (p : Pen Y) (n : ℕ) : Spigot Y := ⟨_,p.root + n • p.lead.val⟩

def post (p : Pen Y) (e : Mor Y P) : Pen P :=
  ⟨p.lead.post e,p.root ≫ₐ e ▷ₐ p.lead.carrier⟩

lemma pt_post (p : Pen Y) (e : Mor Y P) (n) :
    (p.post e).pt n = (p.pt n).post e := by
  refine congrArg (Spigot.mk _) ?_
  exact ((map_add (Mor.postHom (e ▷ₐ _)) p.root (n • p.lead.val)).trans
    (congrArg (_ + ·) (map_nsmul _ n _))).symm

variable {D E : N}

def front (E) : Mor D (Y ⊗ₒ D) →+ Mor (D ⊗ₒ E) (Y ⊗ₒ (D ⊗ₒ E)) :=
  .mk' (fun x => (Spigot.mk D x).front E) (fun x y => by rw [Spigot.front,add_tMap,Mor.add_seq])

def tailSlot (E) : Mor D (Y ⊗ₒ D) →+ Mor (E ⊗ₒ D) (Y ⊗ₒ (E ⊗ₒ D)) :=
  (Mor.preHom (tBraid E D).hom).comp
    ((Mor.postHom (Y ◁ₐ (tBraid D E).hom)).comp (front E))

def plus (p q : Pen Y) : Pen Y :=
  ⟨p.lead.plus q.lead,front _ p.root + tailSlot _ q.root⟩

private lemma combine {A B C : Type*} [AddCommMonoid A] [AddCommMonoid B] [AddCommMonoid C]
    (f : A →+ C) (g : B →+ C) (x y z w) (n : ℕ) :
    f x + g y + n • (f z + g w) = f (x + n • z) + g (y + n • w) := by
  rw [nsmul_add,map_add,map_add,map_nsmul,map_nsmul]
  exact add_add_add_comm ..

lemma pt_plus (p q : Pen Y) (n) : (p.plus q).pt n = (p.pt n).plus (q.pt n) :=
  congrArg (Spigot.mk _) (combine (front q.lead.carrier) (tailSlot p.lead.carrier)
    p.root q.root p.lead.val q.lead.val n)

def slide (v u : Spigot Y) : Pen Y :=
  ⟨⟨_,u.tailSlot v.carrier⟩,v.front u.carrier⟩

lemma pt_slide (v u : Spigot Y) (n) :
    (slide v u).pt n = v.plus ⟨_,n • u.val⟩ :=
  congrArg (Spigot.mk _) (congrArg (_ + ·) (map_nsmul (tailSlot v.carrier) n u.val).symm)

end Pen

variable {C : Ac}

structure Context (S : SemiAct C N) (Y : N) where
  X : C
  Z : C
  a : Mor X Z
  f : Mor (S X Y) Z

variable {S : SemiAct C N}

namespace Context

def pre (c : Context S Y) (e : Mor P Y) : Context S P :=
  ⟨_,_,c.a,S.map (aid _) e ≫ₐ c.f⟩

def plus (c : Context S Y) (v : Spigot Y) : Context S Y :=
  ⟨_,_,B S c.a c.f v,S.carried c.f v.carrier⟩

lemma pre_insert (c : Context S Y) (e : Mor P Y) (v : Spigot P) :
    S.insert (v.post e).val c.f = S.insert v.val (c.pre e).f := by
  change S.insert (v.val ≫ₐ e ▷ₐ _) c.f =
    S.insert v.val (S.map (aid _) e ≫ₐ c.f)
  rw [SemiAct.insert,SemiAct.insert,iwl_seq,Mor.seq_assoc,iwr_seq]
  congr 1
  apply (S.assoc _ P v.carrier).hom_isIso.cancel_left.mp
  rw [← raₐ% S.assoc_nat,IsoA.hom_inv_seq,IsoA.hom_inv_seq]

variable [Abel C]

def cost (c : Context S Y) (ℓ : Length C ℝ) (v : Spigot Y) :=
  ℓ.rk (B S c.a c.f v)

lemma cost_pre (c : Context S Y) (ℓ) (e : Mor P Y) (v : Spigot P) :
    c.cost ℓ (v.post e) = (c.pre e).cost ℓ v :=
  congrArg ℓ.rk (congrArg (_ + ·) (c.pre_insert e v))

variable (c : Context S Y)

lemma cost_eq (ℓ) (v u : Spigot Y) (e : IsoA v.carrier u.carrier)
    (h : v.val ≫ₐ Y ◁ₐ e.hom = e.hom ≫ₐ u.val) :
    c.cost ℓ v = c.cost ℓ u := by
  have t X : (S.map (aid X) e.hom).IsIso := (S.left X).map_isIso e.hom_isIso
  rw [cost,cost,B,B,
    ← ℓ.rk_seq_monic _ (t c.Z).monic,← ℓ.rk_epic_seq (t c.X).epic (B S c.a c.f u),
    Mor.add_seq,Mor.seq_add,S.iwr_slide,← insert_post,h,insert_pre]

variable {D : N}

omit [Abel C] in
lemma flip_front (v : Spigot Y) :
    v.front D ≫ₐ Y ◁ₐ (tBraid ..).hom = (tBraid ..).hom ≫ₐ v.tailSlot D := by
  rw [Spigot.tailSlot,raₐ% tSymmetry]

omit [Abel C] in
lemma flip_back (v : Spigot Y) :
    v.tailSlot D ≫ₐ Y ◁ₐ (tBraid ..).hom = (tBraid ..).hom ≫ₐ v.front D := by
  rw [Spigot.tailSlot,Mor.seq_assoc,Mor.seq_assoc,← wl_seq,tSymmetry,tMap_aid,Mor.seq_aid]

lemma cost_comm (ℓ) (v w : Spigot Y) :
    c.cost ℓ (v.plus w) = c.cost ℓ (w.plus v) := by
  unfold Spigot.plus
  refine c.cost_eq _ _ _ (tBraid ..) ?_
  dsimp only
  rw [Mor.add_seq,Mor.seq_add,flip_front,flip_back,add_comm]

variable {r} {ℓ} (spec : S.RotorSpec r ℓ)
include spec

theorem front_square (v : Spigot Y) (E : N) :
    S.map (B S c.a c.f v) (aid E) ≫ₐ (S.assoc ..).hom =
      (S.assoc ..).hom ≫ₐ B S c.a c.f ⟨_,v.front E⟩ := by
  rw [B,B,S.add_map,Mor.add_seq,iwr_assoc,insert_extend _ _ spec.coherent,
    Mor.seq_add]

theorem cost_slide (v u : Spigot Y) :
    c.cost ℓ (Pen.slide v u).lead = c.cost ℓ u * r v.carrier := by
  rw [c.cost_eq ℓ _ ⟨_,u.front v.carrier⟩ (tBraid ..) (flip_back u),cost,cost,
    ← spec.rk_right,← ℓ.rk_seq_monic _ (S.assoc c.Z u.carrier v.carrier).hom_monic,
    c.front_square spec,ℓ.rk_epic_seq (S.assoc ..).hom_epic]

theorem cost_plus (v w : Spigot Y) :
    c.cost ℓ (v.plus w) = (c.plus v).cost ℓ w := by
  dsimp only [cost,plus,Spigot.plus]
  rw [← ℓ.rk_seq_monic _ (S.assoc c.Z v.carrier w.carrier).hom_monic,
    ← ℓ.rk_epic_seq (S.assoc c.X v.carrier w.carrier).hom_epic]
  congr 1
  rw [B,B,Mor.add_seq,c.front_square spec]
  dsimp only
  rw [insert_add,← add_assoc,Mor.seq_add,carried,insert_nested _ spec.coherent,swap_ext]

lemma cost_left (v w : Spigot Y) :
    c.cost ℓ (v.plus w) = (c.plus w).cost ℓ v :=
  (c.cost_comm ℓ v w).trans (c.cost_plus spec w v)

end Context
end Methods
end
end OAI.NumberTheory.Langlands.LatticeModifications.SpinFresh
