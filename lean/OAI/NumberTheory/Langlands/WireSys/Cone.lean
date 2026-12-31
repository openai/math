module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import OAI.NumberTheory.Langlands.Spec
public import OAI.NumberTheory.Langlands.PP.Prod

/-!
# Incidence category
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {N : Ac} [Tensor N] (S : WireSys N)

def coneHom (x y : Σ X : N, S.pred X) : AddSubgroup (Mor x.1 y.1) where
  carrier := {f | S.map f x.2 ≤ y.2}
  zero_mem' := (S.map_zero x.2).trans_le bot_le
  add_mem' h k := (S.map_add_le ..).trans (sup_le h k)
  neg_mem' h := (S.map_neg ..).trans_le h

/-- Incidence category of cuts and buffer morphisms respecting them. -/
def cone : Ac where
  Carrier := Σ X : N, S.pred X
  Hom x y := S.coneHom x y
  id x := ⟨aid x.1, (S.map_aid _).le⟩
  seq f g := ⟨f.val ≫ₐ g.val,
    (S.map_seq ..).trans_le ((S.map_mono _ f.2).trans g.2)⟩
  id_seq _ := Subtype.ext (Mor.aid_seq _)
  seq_id _ := Subtype.ext (Mor.seq_aid _)
  seq_assoc _ _ _ := Subtype.ext (Mor.seq_assoc ..)
  add_seq _ _ _ := Subtype.ext (Mor.add_seq ..)
  seq_add _ _ _ := Subtype.ext (Mor.seq_add ..)
  zero := ⟨0, ⊥⟩
  id_zero := Subtype.ext (Mor.aid_zero N)
  plus x y := ⟨_, S.prod x.2 y.2⟩
  fst := ⟨bip.fst, (S.map_fst_prod ..).le⟩
  snd := ⟨bip.snd, (S.map_snd_prod ..).le⟩
  inl := ⟨bip.inl, (S.gc _ _ _).mpr (S.pre_inl_prod ..).ge⟩
  inr := ⟨bip.inr, (S.gc _ _ _).mpr (S.pre_inr_prod ..).ge⟩
  inl_fst _ _ := Subtype.ext (bip.inl_fst ..)
  inr_fst _ _ := Subtype.ext (bip.inr_fst ..)
  inl_snd _ _ := Subtype.ext (bip.inl_snd ..)
  inr_snd _ _ := Subtype.ext (bip.inr_snd ..)
  total _ _ := Subtype.ext (bip.total ..)

def coneForget : AF S.cone N where
  obj x := x.1
  map f := f.1
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

lemma coneForget_inc {x y : S.cone} (f : Mor x y) :
    S.map (S.coneForget.map f) x.2 ≤ y.2 := f.2

variable {S} {T : WireSys N}

/-- Specialization preserves incidence. -/
def Spec.cone (σ : S.Spec T) : AF S.cone T.cone where
  obj x := ⟨_, σ.sp x.2⟩
  map f := ⟨_, σ.inc _ (S.coneForget_inc f)⟩
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

end OAI.NumberTheory.Langlands.WireSys
