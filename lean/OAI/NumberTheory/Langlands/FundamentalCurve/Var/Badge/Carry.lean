module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Badge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Rule
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.TensorPP.InsertPP

/-!
# Cylinder carry
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open CategoryTheory.Langlands

open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [TensorExact N]
variable {P : Palette N} {w w' : Ctx Noise} {X Y : N}

namespace Badge

open Ctx.Iso
variable {x y z : Ctx N}

abbrev put (e : x.Emb y) := place e (fun i => i)

lemma put_trans (e : x.Emb y) (f : y.Emb z) (a) :
    put (e.trans f) a = put f (put e a) :=
  (TensorPP.ofCategory N).insert_trans e f _ _

lemma put_inf (e : x.Emb y) (a b) :
    put e (a ⊓ b) = put e a ⊓ put e b :=
  (TensorPP.ofCategory N).insert_inf e _ _ _

lemma put_infs {ι : Type} (e : x.Emb y) (J : Finset ι) (a) :
    put e (J.inf a) = J.inf fun i => put e (a i) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact (TensorPP.ofCategory N).insert_top e _
  | @insert _ _ _ ih => rw [Finset.inf_insert,Finset.inf_insert,put_inf,ih]

lemma put_iso (e : x.Iso y) (a) :
    put e.emb a = (e.coh (fun i => i)).hom.push a :=
  (TensorPP.ofCategory N).insert_iso e _ _

lemma put_inl (x y : Ctx N) (a) :
    put (.inl x y) a = a.tensor ⊤ :=
  ((TensorPP.ofCategory N).insert_inl x y _ _).trans (Sb.tensor_top ..).symm

lemma put_inr (x y : Ctx N) (a) :
    put (.inr x y) a = Sb.tensor ⊤ a := by
  have e : Ctx.Emb.inr x y = (Ctx.Emb.inl y x).trans (braid y x).emb :=
    Ctx.Emb.ext (fun _ => rfl)
  rw [e, put_trans, put_inl, put_iso, coh_braid, Sb.braid_push_tensor]

abbrev cells (Y : N) (w : Ctx Noise) := w.relabel (fun _ => Y)
abbrev line (X Y : N) (w : Ctx Noise) := (Ctx.leaf X).pair (cells Y w)
abbrev along (X Y : N) (e : w.Emb w') : (line X Y w).Emb (line X Y w') :=
  (Ctx.Emb.refl _).pair (e.relabel _)

lemma along_iso (X Y : N) (e : w.Iso w') (a) :
    put (along X Y e.emb) a = (X ◁ₐ (e.coh (fun _ => Y)).hom).push a := by
  have h : along X Y e.emb = ((refl _).pair (e.relabel _)).emb := Ctx.Emb.ext (fun _ => rfl)
  rw [h, put_iso, coh_pair,coh_relabel,coh_refl]; rfl

lemma along_inl (X Y : N) (w w' : Ctx Noise) (a) :
    put (along X Y (.inl w w')) a = wing a ⊤ := by
  have h : along X Y (.inl w w') =
      (Ctx.Emb.inl _ (cells Y w')).trans
        ((assoc ..).trans ((refl _).pair (relabelPair ..))).emb :=
    Ctx.Emb.ext (by rintro (_|_) <;> rfl)
  rw [h, put_trans, put_inl, put_iso, coh_trans, coh_assoc, coh_pair, coh_refl, coh_relabelPair]
  rw [IsoA.tensor_refl, IsoA.trans_refl]; rfl

lemma along_inr (X Y : N) (w w' : Ctx Noise) (a) :
    put (along X Y (.inr w w')) a = (X ◁ₐ (tBraid ..).hom).push (wing a ⊤) := by
  have h : along X Y (.inr w w') =
      (along X Y (.inl w' w)).trans (along X Y (braid w' w).emb) :=
    Ctx.Emb.ext (by rintro (_|_) <;> rfl)
  rw [h, put_trans, along_inl, along_iso, coh_braid]

end Badge
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
