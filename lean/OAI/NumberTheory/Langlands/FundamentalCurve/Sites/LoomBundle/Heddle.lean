module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle.Sheets
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SliceModel
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Alignment

/-!
# Families of sections over the slice
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle

open CategoryTheory

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

variable {ι j n : Type}

open scoped Matrix
open Pre

variable {S : Type} {P : Sheet D S}


abbrev Slice (P : Sheet D S) := P.slices.site

abbrev base (P : Sheet D S) : DisplayMap (Slice P) D := P.slices.proj

def color (A : (Slice P).Test) : A.base.space → S :=
  (P.slices.label A).down.val

theorem lc_color (A : (Slice P).Test) : IsLocallyConstant (color A) :=
  (P.slices.label A).down.property

theorem color_map {A B : (Slice P).Test} (g : A ⟶ B) (y) :
    color A y = P.trans ((base P).map g) y (color B (locMap g y)) :=
  (P.slices_matches ..).mp (P.slices.proj_matches g) y

/-- Sheet in reference test X. -/
def dye (A : (Slice P).Test) (f : (base P).obj A ⟶ X) (x : A.base.space) : S :=
  (P.trans f x)⁻¹ (color A x)

theorem lc_dye (A : (Slice P).Test) (f : (base P).obj A ⟶ X) :
    IsLocallyConstant (dye A f) :=
  ((locallyDiscrete (P.trans f).continuous).prodMk (lc_color A)).comp (fun p => p.1⁻¹ p.2)


variable {A B C : (Slice P).Test}

@[simp] theorem dye_id (A : (Slice P).Test) (x) :
    dye A (𝟙 _) x = color A x := by simp [dye]

theorem dye_comp (A : (Slice P).Test) (f : (base P).obj A ⟶ X) (h : X ⟶ Y) (x) :
    dye A (f ≫ h) x = (P.trans h (locMap f x))⁻¹ (dye A f x) := by
  simp [dye]

theorem dye_map (g : A ⟶ B) (f : (base P).obj B ⟶ X) (x) :
    dye A ((base P).map g ≫ f) x = dye B f (locMap g x) := by
  rw [dye_comp,dye,color_map g,Shuffle.inv_apply_apply]
  rfl

abbrev plain (P : Sheet D S) (X : D.Test) (s : S) : (Slice P).Test :=
  P.slices.test X ⟨fun _ => s, .const _⟩

def deliver (A : (Slice P).Test) (f : (base P).obj A ⟶ X) {s}
    (h : ∀ x, dye A f x = s) :
    A ⟶ plain P X s :=
  P.slices.arr f ((P.slices_matches ..).mpr fun x => by
    change color A x = P.trans f x s
    rw [← h x,dye,Shuffle.apply_inv_apply])


/-- Choose the sheet s with respect to f. -/
abbrev bank (P : Sheet D S) (f : X ⟶ Y) (s : S) : (Slice P).Test :=
  P.slices.test X ⟨fun x => P.trans f x s,
    (locallyDiscrete (P.trans f).continuous).comp (fun p => p s)⟩

@[simp] theorem bank_dye (P : Sheet D S) (f : X ⟶ Y) (s x) :
    dye (bank P f s) f x = s :=
  Shuffle.inv_apply_apply ..

theorem bank_lift (A : (Slice P).Test) (f : X ⟶ Y)
    (b : (base P).obj A ⟶ X) (s) :
    (∃ a : A ⟶ bank P f s, (base P).map a = b) ↔
      ∀ x, dye A (b ≫ f) x = s := by
  constructor
  · rintro ⟨a,rfl⟩ x
    rw [dye_map,bank_dye]
  intro h
  refine ⟨P.slices.arr b ((P.slices_matches ..).mpr fun x => ?_), rfl⟩
  change color A x = P.trans b x (P.trans f (locMap b x) s)
  rw [← Shuffle.mul_apply, ← P.trans_comp, ← h x,dye,Shuffle.apply_inv_apply]

abbrev Fam (F : Pre (Slice P)) := box (base P) (star _) F

variable {F : Pre (Slice P)} [IsSite D]

theorem fam_sheafy (h : F.Sheafy) : (Fam F).Sheafy :=
  box_sheafy _ _ h

private def tatter (h : F.Sheafy) (f : X ⟶ Y) (w : ∀ s, F.obj (bank P f s))
    (A : (Slice P).Test) (b : (base P).obj A ⟶ X) : F.Patch A where
  at_ {B} g v := ∃ (s : S) (a : B ⟶ bank P f s),
    (base P).map a = (base P).map g ≫ b ∧ v = F.res a (w s)
  stable := by
    rintro B C g _ ⟨s,a,h,rfl⟩ i
    exact ⟨s,i ≫ a,by simp [h],(F.res_comp ..).symm⟩
  unique := by
    rintro B g _ _ ⟨s,a,ha,rfl⟩ ⟨t,d,hd,rfl⟩
    rcases isEmpty_or_nonempty B.base.space with hh|⟨⟨x⟩⟩
    · have := PrimeSpectrum.isEmpty_iff_subsingleton.mp hh
      exact h.ext Locally.of_empty
    have hs := (bank_lift B ..).mp ⟨a,ha⟩ x
    have ht := (bank_lift B ..).mp ⟨d,hd⟩ x
    have e := hs.symm.trans ht
    cases e
    have : a = d := P.slices.hom_ext (ha.trans hd.symm)
    rw [this]
  covers := by
    refine (locally_const (lc_dye A (b ≫ f))).mono ?_
    rintro B g ⟨s,h⟩
    obtain ⟨a,ha⟩ := (bank_lift B f ((base P).map g ≫ b) s).mpr fun x => by
      rw [Category.assoc,dye_map,h]
    exact ⟨_,s,a,ha,rfl⟩

theorem fam_exists (h : F.Sheafy) (f : X ⟶ Y) (w : ∀ s, F.obj (bank P f s)) :
    Nonempty ((Fam F).obj X) := by
  choose t fit un using fun A b => h.patch (tatter h f w A b)
  refine ⟨⟨fun {A} b _ => t A b, ?_⟩⟩
  intro A B g b _
  apply un
  rintro C i _ ⟨s,a,ha,rfl⟩
  rw [← F.res_comp]
  exact fit _ b (i ≫ g) _ ⟨s,a,by simp [ha],rfl⟩

private theorem bank_exists
    (loc : ∀ A, Locally A (fun B _ => Nonempty (F.obj B)))
    (X : D.Test) (s : S) :
    Locally X (fun _ f => Nonempty (F.obj (bank P f s))) := by
  refine (loc (plain P X s)).map (base P) ?_
  rintro A g ⟨v⟩ Y b
  let f := (base P).map g
  let B := bank P (b ≫ f) s
  let i : B ⟶ A := P.slices.arr b ((P.slices_matches ..).mpr fun x => by
    change P.trans (b ≫ f) x s = P.trans b x (color A (locMap b x))
    rw [P.trans_comp,color_map g]
    rfl)
  exact ⟨F.res i v⟩

theorem fam_locally [Finite S] (h : F.Sheafy)
    (loc : ∀ A, Locally A (fun B _ => Nonempty (F.obj B))) (X : D.Test) :
    Locally X (fun Y _ => Nonempty ((Fam F).obj Y)) := by
  classical
  cases nonempty_fintype S
  have all (t : Finset S) : Locally X (fun _ f => ∀ s ∈ t, Nonempty (F.obj (bank P f s))) := by
    induction t using Finset.induction_on with
    | empty => exact Locally.all (by simp)
    | @insert s t _ ih =>
      refine ((bank_exists loc X s).and ih).mono ?_
      rintro Y f ⟨hs,ht⟩ u hu
      rcases Finset.mem_insert.mp hu with rfl|h
      · exact hs
      exact ht u h
  exact (all Finset.univ).mono fun _ f hs =>
    fam_exists h f (fun s => (hs s (Finset.mem_univ _)).some)


/-- The section on the constant sheet determines the value at that dye. -/
theorem one_dye {M : Type*}
    (k : (A : (Slice P).Test) → ((base P).obj A ⟶ X) → A.base.space → M)
    (nat : ∀ {A B} (g : A ⟶ B) f x,
      k A ((base P).map g ≫ f) x = k B f (locMap g x))
    (A) (f : (base P).obj A ⟶ X) (x) :
    k A f x = k (plain P X (dye A f x)) (𝟙 X) (locMap f x) := by
  obtain ⟨B,g,y,rfl,h⟩ := freeze _ (lc_dye A f) x
  rw [← nat g]
  let i := deliver B ((base P).map g ≫ f) (fun z => by rw [dye_map,h z])
  have e := nat i (𝟙 X) y
  rw [Category.comp_id] at e
  change k _ _ _ = k (plain P X _) _ (locMap ((base P).map g ≫ f) y) at e
  rw [locMap_comp] at e
  exact e

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle
