module

public import OAI.NumberTheory.Langlands.LMS.Mix.Mass
public import OAI.NumberTheory.Langlands.LMS.StableDefs
public import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.LMSStable

/-!
# Grade slices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Mix

open scoped Ac

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] [Rows.Mixable C]
  {X Y Z : C} {A B D : Row C} {g : Rows.Grade C}
  {S : LMS C}

def Fiber (S : LMS C) (g : Rows.Grade C) (X : C) : Type u :=
  ∀ h : PLift (g ∈ supp X), S (compRow h.down)

namespace Fiber

instance : Lattice (Fiber S g X) := by unfold Fiber; infer_instance
instance : Zero (Fiber S g X) := ⟨fun _ => 0⟩

def offset (x : Fiber S g X) (t : ℝ) : Fiber S g X := fun h => shift (x h) t

theorem sub (hx : g ∉ supp X) : Subsingleton (Fiber S g X) :=
  ⟨fun _ _ => funext fun h => (hx h.down).elim⟩

def atIso (S : LMS C) (h : g ∈ supp X) : Fiber S g X ≃o S (compRow h) where
  toFun x := x ⟨h⟩
  invFun y _ := y
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun k _ => k, fun k => k ⟨h⟩⟩

def read (S : LMS C) (p : Part g X A) : Fiber S g X ≃o S A :=
  (atIso S p.mem).trans (S.actIso ((compPart p.mem).change p))

theorem read_zero (p : Part g X A) : read S p 0 = 0 := S.act_zero _

theorem read_offset (p : Part g X A) (x : Fiber S g X) (t : ℝ) :
    read S p (x.offset t) = shift (read S p x) t :=
  S.act_shift _ _ _

theorem read_change (p : Part g X A) (q : Part g X B) (x : Fiber S g X) :
    S.act (p.change q) (read S p x) = read S q x := by
  change S.act _ (S.act _ (x _)) = S.act _ (x _)
  rw [← S.act_trans]
  have he : ((compPart p.mem).change p).trans (p.change q) = (compPart p.mem).change q := by
    apply Row.Iso.ext
    change (compPart p.mem).map p (aid X) ≫ₐ p.map q (aid X) = _
    rw [← Part.map_seq, Mor.aid_seq]
    rfl
  rw [he]

theorem read_comp (h : g ∈ supp X) (x : Fiber S g X) :
    read S (compPart h) x = x ⟨h⟩ := by
  have he : (compPart h).change (compPart h) = Row.Iso.refl _ :=
    Row.Iso.ext (compPart h).map_id
  change S.act _ _ = _
  rw [he, S.act_refl]
  rfl

open Classical in
def val (x : Fiber S g X) : ℝ :=
  if h : g ∈ supp X then (compRow h).dim * rk (x ⟨h⟩) else 0

open Classical in
def dsq (x y : Fiber S g X) : ℝ :=
  if h : g ∈ supp X then (compRow h).dim * dist (x ⟨h⟩) (y ⟨h⟩) ^ 2 else 0

theorem val_off (h : g ∉ supp X) (x : Fiber S g X) : x.val = 0 := dite_eq_right h

theorem dsq_off (h : g ∉ supp X) (x y : Fiber S g X) : x.dsq y = 0 := dite_eq_right h

theorem val_eq (p : Part g X A) (x : Fiber S g X) :
    x.val = A.dim * rk (read S p x) := by
  rw [val, dite_eq_left p.mem, ((compPart _).change p).dim_eq]
  exact congrArg _ (S.rk_act _ _).symm

theorem dsq_eq (p : Part g X A) (x y : Fiber S g X) :
    x.dsq y = A.dim * dist (read S p x) (read S p y) ^ 2 := by
  rw [dsq, dite_eq_left p.mem, ((compPart _).change p).dim_eq]
  change _ = _ * dist (S.act _ _) (S.act _ _) ^ 2
  rw [S.dist_act]
  rfl

def Arr (x : Fiber S g X) (f : Mor X Y) (y : Fiber S g Y) : Prop :=
  ∀ A B (p : Part g X A) (q : Part g Y B),
    S.Stable (p.same q) (read S p x) (p.map q f) (read S q y)

variable {x : Fiber S g X} {y : Fiber S g Y} {z : Fiber S g Z} {f : Mor X Y}

theorem arr_iff (p : Part g X A) (q : Part g Y B) :
    x.Arr f y ↔ S.Stable (p.same q) (read S p x) (p.map q f) (read S q y) := by
  refine ⟨fun h => h _ _ p q, fun h _ _ j k => ?_⟩
  rw [← read_change p j, ← read_change q k]
  exact (S.stable_act_iff _ _ _ (f := p.map q f) _ _ (by
    change p.map q f ≫ₐ q.map k (aid Y) = p.map j (aid X) ≫ₐ j.map k f
    simp [← Part.map_seq])).mpr h

theorem arr_left (hx : g ∉ supp X) : x.Arr f y := fun _ _ p => (hx p.mem).elim

theorem arr_right (hy : g ∉ supp Y) : x.Arr f y := fun _ _ _ q => (hy q.mem).elim

theorem arr_zero : x.Arr 0 y := fun _ _ _ _ => by rw [Part.map_zero]; exact S.stable_zero ..

theorem arr_zero_zero (f : Mor X Y) : Arr (0 : Fiber S g X) f 0 :=
  fun _ _ _ _ => by rw [read_zero, read_zero]; exact S.stable_zero_zero ..

theorem Arr.add (hf : x.Arr f y) {h} (hh : x.Arr h y) : x.Arr (f + h) y :=
  fun _ _ p q => by rw [Part.map_add]; exact (hf _ _ p q).add (hh _ _ p q)

theorem Arr.seq (hf : x.Arr f y) {h} (hh : y.Arr h z) : x.Arr (f ≫ₐ h) z := by
  intro _ _ p r
  rcases cases_part Y g with ⟨_, ⟨q⟩⟩ | hy
  · rw [p.map_seq q r]
    exact (hf _ _ p q).seq (hh _ _ q r)
  · have he : p.inc ≫ₐ f = 0 := vanish_in (by rwa [p.grade]) _
    rw [Part.map, Mor.seq_assoc f, ← Mor.seq_assoc p.inc, he, Mor.zero_seq]
    exact S.stable_zero ..

theorem arr_id {x' : Fiber S g X} : x.Arr (aid X) x' ↔ x ≤ x' := by
  rcases cases_part X g with ⟨_, ⟨p⟩⟩ | hx
  · simp [arr_iff p p]
  · exact iff_of_true (arr_left hx) ((sub hx).elim ..).le

theorem Arr.offset (hf : x.Arr f y) (t) : (x.offset t).Arr f (y.offset t) :=
  fun _ _ p q => by rw [read_offset, read_offset]; exact (hf _ _ p q).shift _

theorem Arr.sup (hf : x.Arr f y) {x' y'} (hf' : Arr x' f y') : (x ⊔ x').Arr f (y ⊔ y') :=
  fun _ _ p q => by rw [map_sup, map_sup]; exact (hf _ _ p q).sup (hf' _ _ p q)

theorem exists_transport (e : IsoA X Y) (x : Fiber S g X) :
    ∃ y, x.Arr e.hom y ∧ Arr y e.inv x := by
  rcases cases_part X g with ⟨_, ⟨p⟩⟩ | hx
  · let q := p.tr e
    obtain ⟨y, hy⟩ := (read S q).surjective (S.act (p.iso q e) (read S p x))
    exact ⟨y, by
      rw [arr_iff p q, arr_iff q p, hy]
      exact ⟨S.stable_act _ (p.iso q e), S.stable_act_inv _ (p.iso q e)⟩⟩
  · exact ⟨0, arr_left hx, arr_right hx⟩

def tr (e : IsoA X Y) (x : Fiber S g X) : Fiber S g Y :=
  (exists_transport e x).choose

theorem tr_hom (e : IsoA X Y) (x : Fiber S g X) : x.Arr e.hom (tr e x) :=
  (exists_transport e x).choose_spec.1

theorem tr_inv (e : IsoA X Y) (x : Fiber S g X) : (tr e x).Arr e.inv x :=
  (exists_transport e x).choose_spec.2

theorem read_tr (p : Part g X A) (q : Part g Y B) (e : IsoA X Y) (x : Fiber S g X) :
    read S q (tr e x) = S.act (p.iso q e) (read S p x) := by
  have h := tr_hom e x _ _ p q
  have k := tr_inv e x _ _ q p
  let i := p.iso q e
  change S.Stable _ _ i.hom _ at h
  change S.Stable _ _ i.inv _ at k
  apply le_antisymm
  · simpa using k.seq (S.stable_act _ i)
  · simpa using (S.stable_act_inv _ i).seq h

theorem read_tr_same (p : Part g X A) (e : IsoA X Y) (x : Fiber S g X) :
    read S (p.tr e) (tr e x) = read S p x := by
  have he : p.iso (p.tr e) e = Row.Iso.refl A := Row.Iso.ext (p.map_tr e)
  rw [read_tr p, he, S.act_refl]

theorem val_tr (e : IsoA X Y) (x : Fiber S g X) : (tr e x).val = x.val := by
  rcases cases_part X g with ⟨_, ⟨p⟩⟩ | hx
  · rw [val_eq (p.tr e), val_eq p, read_tr_same]
  · rw [val_off (by rwa [← supp_iso e]), val_off hx]

end Fiber
end OAI.NumberTheory.Langlands.LMS.Mix
