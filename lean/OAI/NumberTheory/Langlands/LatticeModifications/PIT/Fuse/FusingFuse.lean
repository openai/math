module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.Seam
public import OAI.NumberTheory.Langlands.CubeGap

/-!
# Fusing finite PP constructions

Unseamed formulas (computing in the target of `F.af` literally). The
families are specified by pointwise operations. See also
`Seam`, on which this relies, for more flexible variants
and their chaining API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse

open scoped Ac

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)]
  {D : Ac.{0}} [Abel D] {F : Fuse C D}
  {X Y Z : ∀ i, C i} {x y z : D}

namespace Seam

variable {a : F.Seam X x} {b : F.Seam Y y} {c : F.Seam Z z}
  {f g : ∀ i, Mor (X i) (Y i)} {f' g' : Mor x y}
  {S T : ∀ i, Sb (X i)} {s t : Sb x}

theorem Cut.obj_iso (h : a.Cut S s) :
    Nonempty (IsoA (F.obj (fun i => (S i).obj)) s.obj) :=
  h.incl.elim fun b _ => ⟨b.iso⟩

theorem Cut.quot_iso (h : a.Cut S s) :
    Nonempty (IsoA (F.obj (fun i => (S i).quot)) s.quot) :=
  h.proj.elim fun b _ => ⟨b.iso⟩

theorem Cut.defect_iso (h : a.Cut S s) (k : a.Cut T t) :
    Nonempty (IsoA (F.obj (fun i => (S i).defect (T i))) (s.defect t)) := by
  obtain ⟨_, u⟩ := k.proj
  exact (u.push h).obj_iso

end Seam

variable (F) (f g : ∀ i, Mor (X i) (Y i)) (S T : ∀ i, Sb (X i))

theorem map_zero (X Y : ∀ i, C i) : F.map (X := X) (Y := Y) (fun _ => 0) = 0 :=
  (F.arrow_map _).eq (Seam.zero_arrow ..)

theorem map_aid (X : ∀ i, C i) : F.map (X := X) (Y := X) (fun _ => aid _) = aid _ :=
  (F.arrow_map _).eq (Seam.aid_arrow ..)

theorem map_seq (h : ∀ i, Mor (Y i) (Z i)) :
    F.map (fun i => f i ≫ₐ h i) = F.map f ≫ₐ F.map h :=
  (F.arrow_map _).eq ((F.arrow_map f).seq (F.arrow_map h))

theorem map_add : F.map (fun i => f i + g i) = F.map f + F.map g :=
  (F.arrow_map _).eq ((F.arrow_map f).add (F.arrow_map g))

theorem map_neg : F.map (fun i => -f i) = - F.map f :=
  (F.arrow_map _).eq (F.arrow_map f).neg

theorem cut_mono {S T : ∀ i, Sb (X i)} (h : ∀ i, S i ≤ T i) : F.cut S ≤ F.cut T :=
  (F.cut_cut S).le (F.cut_cut T) h

theorem cut_top (X : ∀ i, C i) : F.cut (X := X) (fun _ => ⊤) = ⊤ :=
  (F.cut_cut _).eq (Seam.top_cut _)

theorem cut_bot (X : ∀ i, C i) : F.cut (X := X) (fun _ => ⊥) = ⊥ :=
  (F.cut_cut _).eq (Seam.bot_cut _)

theorem cut_inf : F.cut (fun i => S i ⊓ T i) = F.cut S ⊓ F.cut T :=
  (F.cut_cut _).eq ((F.cut_cut S).inf (F.cut_cut T))

theorem cut_sup : F.cut (fun i => S i ⊔ T i) = F.cut S ⊔ F.cut T :=
  (F.cut_cut _).eq ((F.cut_cut S).sup (F.cut_cut T))

theorem cut_push (S : ∀ i, Sb (X i)) :
    F.cut (fun i => (f i).push (S i)) = (F.map f).push (F.cut S) :=
  (F.cut_cut _).eq ((F.arrow_map f).push (F.cut_cut S))

theorem cut_pull (S : ∀ i, Sb (Y i)) :
    F.cut (fun i => (f i).pull (S i)) = (F.map f).pull (F.cut S) :=
  (F.cut_cut _).eq ((F.arrow_map f).pull (F.cut_cut S))

theorem cut_ker : F.cut (fun i => (f i).ker) = (F.map f).ker :=
  (F.cut_cut _).eq (F.arrow_map f).ker

theorem cut_range : F.cut (fun i => (f i).range) = (F.map f).range :=
  (F.cut_cut _).eq (F.arrow_map f).range

theorem obj_iso :
    Nonempty (IsoA (F.obj (fun i => (S i).obj)) (F.cut S).obj) :=
  (F.cut_cut S).obj_iso

theorem quot_iso :
    Nonempty (IsoA (F.obj (fun i => (S i).quot)) (F.cut S).quot) :=
  (F.cut_cut S).quot_iso

theorem defect_iso :
    Nonempty (IsoA (F.obj (fun i => (S i).defect (T i))) ((F.cut S).defect (F.cut T))) :=
  (F.cut_cut S).defect_iso (F.cut_cut T)

theorem ker_iso :
    Nonempty (IsoA (F.obj (fun i => (f i).ker.obj)) (F.map f).ker.obj) :=
  (F.arrow_map f).ker.obj_iso

theorem coker_iso :
    Nonempty (IsoA (F.obj (fun i => (f i).range.quot)) (F.map f).range.quot) :=
  (F.arrow_map f).range.quot_iso

theorem iso_obj_of_iso {X Y : ∀ i, C i} (h : ∀ i, Nonempty (IsoA (X i) (Y i))) :
    Nonempty (IsoA (F.obj X) (F.obj Y)) :=
  ⟨F.af.iso (Ac.piIso fun i => (h i).some)⟩

theorem isZero_obj (h : ∀ i, IsZeroA (X i)) : IsZeroA (F.obj X) :=
  (Seam.aid_arrow (F.link X)).eq_of_eq (Seam.zero_arrow ..) h

variable {ι : Type*}

theorem cut_finset_inf (I' : Finset ι) (S : ∀ i, ι → Sb (X i)) :
    F.cut (fun i => I'.inf (S i)) = I'.inf (fun j => F.cut (fun i => S i j)) := by
  classical
  induction I' using Finset.induction_on with
  | empty => simpa only [Finset.inf_empty] using F.cut_top X
  | insert _ _ _ ih =>
      simp only [Finset.inf_insert]
      rw [F.cut_inf, ih]

theorem cut_finset_sup (I' : Finset ι) (S : ∀ i, ι → Sb (X i)) :
    F.cut (fun i => I'.sup (S i)) = I'.sup (fun j => F.cut (fun i => S i j)) := by
  classical
  induction I' using Finset.induction_on with
  | empty => simpa only [Finset.sup_empty] using F.cut_bot X
  | insert _ _ _ ih =>
      simp only [Finset.sup_insert]
      rw [F.cut_sup, ih]

theorem map_sum (I' : Finset ι) (f : ∀ i, ι → Mor (X i) (Y i)) :
    F.map (fun i => ∑ j ∈ I', f i j) = ∑ j ∈ I', F.map (fun i => f i j) := by
  classical
  induction I' using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using F.map_zero X Y
  | insert _ _ h ih =>
      simp only [Finset.sum_insert h]
      rw [F.map_add, ih]

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse
