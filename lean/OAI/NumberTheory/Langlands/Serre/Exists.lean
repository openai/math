module

public import OAI.NumberTheory.Langlands.Serre.AbelDefs
public import OAI.NumberTheory.Langlands.Covers.Cover

import OAI.NumberTheory.Langlands.Serre.Weak
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Subgroup.Defs

/-!

Arrows with null cokernel form a coverage. Realize this by an exact additive functor M to abelian
groups, making precisely the covers into surjections. Use as morphisms in the quotient the
concrete maps between M(X)'s representable as right fractions.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Serre

open scoped Ac

universe u

variable {C : Ac.{u}} [Abel C] (S : Serre C) {X Y Z : C}

def cov (f : Mor X Y) : Prop := S.null f.range.quot

lemma seq {f : Mor X Y} {g : Mor Y Z} (hf : S.cov f) (hg : S.cov g) :
    S.cov (f ≫ₐ g) := by
  let i := f.range.desc (g ≫ₐ (f ≫ₐ g).range.proj)
    (by rw [Mor.range_le_ker_iff, ← Mor.seq_assoc]; exact Mor.seq_range_proj _)
  let j := Sb.quotOfLE (f.range_seq_le g)
  have hj (z) : j ((f ≫ₐ g).range.proj z) = g.range.proj z := by
    rw [← Mor.seq_apply, Sb.proj_quotOfLE]
  refine S.of_exact (f := i) (g := j) ?_ hf hg
  intro z
  constructor
  · obtain ⟨z,rfl⟩ := (f ≫ₐ g).range.proj_epic z
    rw [hj, Sb.proj_eq_zero]
    rintro ⟨y,rfl⟩
    exact ⟨f.range.proj y, by simp [i]⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨y,rfl⟩ := f.range.proj_epic y
    rw [Sb.proj_desc_apply, Mor.seq_apply, hj, Sb.proj_eq_zero]
    exact ⟨_, rfl⟩

lemma cov_exact {f : Mor X Y} {g : Mor Y Z} (e : ExactA f g)
    (h : S.null Z) : S.cov f := by
  unfold cov
  rw [e.range]
  exact (S.iso g.quotKerIsoRange).mpr (S.of_monic g.range.incl_monic h)

open bip

lemma base {f : Mor X Y} (hf : S.cov f) (g : Mor Z Y) :
    ∃ (A : C) (i : Mor A (bip X Z)), i.Monic ∧ S.cov (i ≫ₐ snd) ∧
      (i ≫ₐ fst) ≫ₐ f = (i ≫ₐ snd) ≫ₐ g := by
  let d := fst ≫ₐ f - snd ≫ₐ g
  let i := d.ker.incl
  have e : (i ≫ₐ fst) ≫ₐ f = (i ≫ₐ snd) ≫ₐ g :=
    sub_eq_zero.mp (by rw [Mor.seq_assoc, Mor.seq_assoc, ← Mor.seq_sub]; exact d.ker_incl_seq)
  refine ⟨_, i, d.ker.incl_monic, S.cov_exact (g := g ≫ₐ f.range.proj) ?_ hf, e⟩
  intro z
  rw [Mor.seq_apply, Sb.proj_eq_zero]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨a,ha⟩ := d.exact_ker.exists_of_eq_zero
      (show d (pair x z) = 0 by simp [d, hx])
    exact ⟨a, by simp [i, ha]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨(i ≫ₐ fst) a, by rw [← Mor.seq_apply, e, Mor.seq_apply]⟩

def covers : Covers C where
  cov := S.cov
  id _ := S.quot_epic (Mor.IsIso.aid _).epic
  seq := S.seq
  cancel {X Y Z f g} := S.of_epic (Sb.quotOfLE_epic (f.range_seq_le g))
  base h g := by
    obtain ⟨_, _, _, he, e⟩ := S.base h g
    exact ⟨_, _, _, he, e⟩

variable {S} {M : ModelA.{u,u} C} (r : S.covers.Realizes M)

open Function

omit [Abel C] in
lemma az (M : ModelA C) (x : M.El X) : M.act (0 : Mor X Y) x = 0 :=
  add_left_cancel ((M.act_add (0 : Mor X Y) 0 x).symm.trans (by simp))

include r

lemma surj (f : Mor X Y) : Surjective (M.act f) ↔ S.cov f := by
  have h := r (0 : Mor Y Y) (aid Y) f
  simp only [az, ModelA.act_aid, Mor.seq_zero, Mor.seq_aid, true_implies] at h
  rw [show Surjective (M.act f) ↔ _ from h]
  constructor
  · intro hh
    obtain ⟨_, _, _, hs, e⟩ := hh Y (aid Y)
    rw [Mor.seq_aid] at e
    exact S.covers.cancel (e.symm ▸ hs)
  · exact fun hf _ p => S.covers.base hf p

lemma epic {f : Mor X Y} (hf : f.Epic) : Surjective (M.act f) :=
  (surj r f).mpr (S.quot_epic hf)

lemma mexact {f : Mor X Y} {g : Mor Y Z} (e : ExactA f g)
    (y : M.El Y) : M.act g y = 0 ↔ ∃ x, M.act f x = y := by
  constructor
  · have h := r g (aid Y) f
    simp only [ModelA.act_aid, Mor.seq_aid] at h
    refine h.mpr ?_ y
    intro T p hp
    let l := f.range.lift p (by rw [e.range, Mor.range_le_ker_iff]; exact hp)
    obtain ⟨A, a, b, ha, he⟩ := S.covers.base (S.quot_epic f.factor_epic) l
    refine ⟨A, a, b, ha, ?_⟩
    simpa [l] using Mor.post he f.range.incl
  · rintro ⟨x,rfl⟩
    rw [← M.act_seq, e.seq_eq_zero, az]

lemma monic {f : Mor X Y} (hf : f.Monic) : Injective (M.act f) := by
  intro x y h
  obtain ⟨z,hz⟩ := (mexact r f.exact_ker (x-y)).mp (by simp [h])
  rw [f.exact_ker.monic_iff.mp hf, az] at hz
  exact sub_eq_zero.mp hz.symm

lemma null_coord (X : C) : S.null X ↔ ∀ x : M.El X, x = 0 := by
  let f : Mor X X := 0
  constructor
  · intro h x
    obtain ⟨y,rfl⟩ := (surj r f).mpr (S.of_epic f.range.proj_epic h) x
    exact az _ _
  · intro h
    have hf := (surj r f).mp fun x => ⟨0, by rw [map_zero, h x]⟩
    exact S.of_monic (f.exact_range.monic_iff.mpr rfl) hf

lemma ore {s : Mor X Y} (hs : Bijective (M.act s)) (g : Mor Z Y) :
    ∃ (A : C) (t : Mor A Z) (a : Mor A X), Bijective (M.act t) ∧ a ≫ₐ s = t ≫ₐ g := by
  obtain ⟨A, i, hi, ht, e⟩ := S.base ((surj r s).mp hs.2) g
  refine ⟨_, _, _, ⟨?_, (surj r _).mpr ht⟩, e⟩
  intro x y h
  have h' : M.act (i ≫ₐ fst) x = M.act (i ≫ₐ fst) y := hs.1 (by
    rw [← M.act_seq, ← M.act_seq, e, M.act_seq, M.act_seq _ g, h])
  apply monic r hi
  rw [via_inl_inr i]
  simp only [← Mor.seq_assoc, M.act_add]
  rw [M.act_seq, M.act_seq _ inr, h, h']
  simp

omit r

def Roof (a : M.El X →+ M.El Y) : Prop :=
  ∃ (A : C) (s : Mor A X) (f : Mor A Y), Bijective (M.act s) ∧
    ∀ x, a (M.act s x) = M.act f x

omit [Abel C] in
lemma roof_act (f : Mor X Y) : Roof (M.act f) :=
  ⟨X, aid X, f, by
    rw [show ⇑(M.act (aid X)) = id from funext fun x => by simp]
    exact bijective_id, by simp⟩

omit [Abel C] in
lemma seq_bij {s : Mor X Y} {t : Mor Y Z}
    (hs : Bijective (M.act s)) (ht : Bijective (M.act t)) :
    Bijective (M.act (s ≫ₐ t)) := by
  rw [show ⇑(M.act (s ≫ₐ t)) = (M.act t) ∘ (M.act s) from funext (M.act_seq s t)]
  exact ht.comp hs

include r

lemma roof_comp {a : M.El X →+ M.El Y} {b : M.El Y →+ M.El Z}
    (ha : Roof a) (hb : Roof b) : Roof (b.comp a) := by
  obtain ⟨A, s, f, hs, ha⟩ := ha
  obtain ⟨B, t, g, ht, hb⟩ := hb
  obtain ⟨P, p, q, hp, e⟩ := ore r ht f
  refine ⟨_, p ≫ₐ s, q ≫ₐ g, seq_bij hp hs, fun x => ?_⟩
  rw [AddMonoidHom.comp_apply, M.act_seq, ha, ← M.act_seq, ← e, M.act_seq, hb, M.act_seq]

def hom (X Y : C) : AddSubgroup (M.El X →+ M.El Y) where
  carrier := { a | Roof a }
  zero_mem' := by
    rw [show (0 : M.El X →+ M.El Y) = M.act 0 from DFunLike.ext _ _ fun x => (az M x).symm]
    exact roof_act _
  neg_mem' := by
    rintro a ⟨A, s, f, hs, ha⟩
    refine ⟨A, s, -f, hs, fun x => ?_⟩
    rw [AddMonoidHom.neg_apply, ha]
    exact add_left_cancel (by rw [add_neg_cancel, ← M.act_add, add_neg_cancel, az])
  add_mem' := by
    rintro a b ⟨A, s, f, hs, ha⟩ ⟨B, t, g, ht, hb⟩
    obtain ⟨P, p, q, hp, e⟩ := ore r ht s
    refine ⟨_, _, p ≫ₐ f + q ≫ₐ g, seq_bij hp hs, fun x => ?_⟩
    rw [AddMonoidHom.add_apply, M.act_seq, ha, ← M.act_seq p s, ← e, M.act_seq, hb]
    simp

lemma ext_hom {a b : hom r X Y} (h : ∀ x, a.val x = b.val x) : a = b :=
  Subtype.ext (DFunLike.ext _ _ h)

def data : Data C where
  Hom X Y := hom r X Y
  seq a b := ⟨b.val.comp a.val, roof_comp r a.property b.property⟩
  map f := ⟨M.act f, roof_act f⟩
  map_seq f g := ext_hom r (M.act_seq f g)
  map_add f g := ext_hom r (M.act_add f g)
  id_seq a := ext_hom r fun x => congrArg a.val (M.act_aid x)
  seq_id _ := ext_hom r fun _ => M.act_aid _
  seq_assoc _ _ _ := rfl
  add_seq _ _ b := ext_hom r fun _ => b.val.map_add _ _
  seq_add _ _ _ := rfl

set_option backward.isDefEq.respectTransparency.types false in
def val {A B : (data r).cat} (a : Mor A B) : M.El A →+ M.El B := a.val

def model : ModelA (data r).cat where
  El := M.El
  group := M.group
  act := val r
  act_aid := M.act_aid
  act_seq _ _ _ := rfl
  act_add _ _ _ := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma good : (model r).Good where
  faithful _ _ h := ext_hom r h
  hasKer := by
    intro X Y a
    obtain ⟨A, s, f, hs, ha⟩ := a.property
    refine ⟨_, (data r).F.map (f.ker.incl ≫ₐ s), ?_, ?_⟩
    · change Injective (M.act (f.ker.incl ≫ₐ s))
      intro x y h
      rw [M.act_seq, M.act_seq] at h
      exact monic r f.ker.incl_monic (hs.1 h)
    · intro x
      obtain ⟨x,rfl⟩ := hs.2 x
      change a.val (M.act s x) = 0 ↔ ∃ y, M.act (f.ker.incl ≫ₐ s) y = M.act s x
      simp only [ha, mexact r f.exact_ker x, M.act_seq, hs.1.eq_iff]
  hasCoker := by
    intro X Y a
    obtain ⟨A, s, f, hs, ha⟩ := a.property
    refine ⟨_, (data r).F.map f.range.proj, epic r f.range.proj_epic, fun y => ?_⟩
    change M.act f.range.proj y = 0 ↔ ∃ x, a.val x = y
    rw [mexact r f.exact_range y]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_, ha x⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := hs.2 x
      exact ⟨_, (ha x).symm⟩
  reflects := by
    intro X Y a h
    change Bijective a.val at h
    obtain ⟨A, s, f, hs, ha⟩ := a.property
    let e := AddEquiv.ofBijective a.val h
    have he : Roof e.symm.toAddMonoidHom := by
      refine ⟨A, f, s, ?_, fun x => ?_⟩
      · rw [show ⇑(M.act f) = a.val ∘ M.act s from (funext ha).symm]
        exact h.comp hs
      · rw [← ha]
        exact e.symm_apply_apply _
    exact ⟨⟨_, he⟩, ext_hom r fun x => (e.symm_apply_apply x).trans (M.act_aid x).symm,
      ext_hom r fun x => (e.apply_symm_apply x).trans (M.act_aid x).symm⟩

def mkQuo : S.Quo :=
  letI : Abel (data r).cat := ⟨model r, good r⟩
  { data := data r
    exact' := fun _ _ _ _ _ e => ⟨monic r e.monic, mexact r e.exact, epic r e.epic⟩
    null_iff' := fun X => by
      rw [null_coord r]
      exact (IsZeroA.iff_elements (X := (data r).F X)).symm
    roof' := fun a => by
      obtain ⟨_, _, _, hs, ha⟩ := a.property
      exact ⟨_, _, _, hs, ext_hom r ha⟩ }

omit r

/-- Existence of Serre quotients, assuming the realization theorem on covers. -/
public theorem available_of_realization [Covers.Realization.{u}] : Available.{u} where
  exists_quo _ _ S := by
    obtain ⟨M, r⟩ := S.covers.exists_model
    exact ⟨mkQuo r⟩

end OAI.NumberTheory.Langlands.Serre
