module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag.Local
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag.Tropical
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Charges

/-!
# Tropical transport on meromorphic rings; cost
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag

open CategoryTheory

variable {k l : Type} [Field k] [Field l] (e : Retag k l)
  {R S T : CommAlgCat.{0} k}


open Forms

variable {A B : CommAlgCat.{0} l}

theorem tmap_comp (f : R ⟶ S) (g : S ⟶ T) (a) :
    Trop.map (f ≫ g).hom a = Trop.map g.hom (Trop.map f.hom a) := Trop.map_comp _ _ _

def tropIso (i : R ≅ S) : Trop k R ≃ₗ[ℚ] Trop k S where
  toLinearMap := Trop.map i.hom.hom
  invFun := Trop.map i.inv.hom
  left_inv a := by
    change Trop.map i.inv.hom (Trop.map i.hom.hom a) = _
    rw [← tmap_comp,i.hom_inv_id]; exact Trop.map_id _
  right_inv a := by
    change Trop.map i.hom.hom (Trop.map i.inv.hom a) = _
    rw [← tmap_comp,i.inv_hom_id]; exact Trop.map_id _

def tropicAt (i : e.al R ≅ A) : Trop k R ≃ₗ[ℚ] Trop l A :=
  (e.tropic R).trans (tropIso i)

theorem tropicAt_apply (i : e.al R ≅ A) (a) :
    e.tropicAt i a = Trop.map i.hom.hom (e.tropic R a) := rfl

theorem tropicAt_map {i : e.al R ≅ A} {j : e.al S ≅ B}
    {f : R ⟶ S} {g : A ⟶ B}
    (h : e.via f ≫ j.hom = i.hom ≫ g) (a) :
    e.tropicAt j (Trop.map f.hom a) = Trop.map g.hom (e.tropicAt i a) := by
  rw [tropicAt_apply,tropicAt_apply,tropic_map,← tmap_comp,← tmap_comp,h]


theorem tropicAt_abs (i : e.al R ≅ A) (a) :
    e.tropicAt i |a| = |e.tropicAt i a| := by
  rw [tropicAt_apply,tropic_abs,Trop.map_abs,tropicAt_apply]

def merTropic (d : Deco (e.al R)) := e.tropicAt (e.merIso d)

theorem merTropic_abs (d : Deco (e.al R)) (a) :
    e.merTropic d |a| = |e.merTropic d a| := tropicAt_abs ..

theorem merTropic_map {d : Deco (e.al R)} {d' : Deco (e.al S)} {f}
    (h : (e.deco d).Hom (e.deco d') f) (a) :
    e.merTropic d' (Trop.map h.merMap.hom a) =
      Trop.map (e.deco_hom.mp h).merMap.hom (e.merTropic d a) :=
  e.tropicAt_map (e.merIso_natural h) a

abbrev tuples (R : CommAlgCat.{0} k) {ι : Type*} [Finite ι] (v : ι → R) (h) := Trop.of_tuple k v h

theorem merTropic_of_tuple (d : Deco (e.al R)) {ι : Type*} [Finite ι]
    (v : ι → (e.deco d).Mer) (h) :
    e.merTropic d (Trop.of_tuple k v h) = tuples d.Mer v h := by
  rw [merTropic,tropicAt_apply,tropic_of_tuple,Trop.map_of_tuple]
  rfl

def cost : Cost R ≃ Cost (e.al R) where
  toFun c := { c with }
  invFun c := { c with }
  left_inv _ := rfl
  right_inv _ := rfl

theorem approved (d : Deco (e.al R)) (s) :
    Cost.Approved (e.deco d) s ↔ Cost.Approved d s := by
  constructor
  · intro h
    induction h with
    | pack h g => exact .pack h g
    | empty => exact .empty
    | union _ _ h g => exact .union h g
  · revert s
    intro (s : Set (e.al R × ℝ)) h
    induction h with
    | pack h g => exact .pack h g
    | empty => exact .empty
    | union _ _ h g => exact .union h g

theorem cost_valid (c : Cost R) (d : Deco (e.al R)) :
    c.Valid (e.deco d) ↔ (e.cost c).Valid d := approved ..

private theorem chargesBack (s : Set (e.al R × ℝ)) (f : R ⟶ S) (a t)
    (h : Charges s (e.via f) a t) : Charges (R := R) s f ((e.tropic S).symm a) t := by
  induction h with
  | @pair _ _ _ h g u _ i v j k =>
    have : (e.tropic S).symm (Trop.pair l v) = Trop.pair (R := S) _ v :=
      by apply (e.tropic S).injective; rw [LinearEquiv.apply_symm_apply,tropic_pair]
    rw [this]
    exact .pair (R := R) (f := f) h g u i j k
  | nonpos h g =>
    refine .nonpos (e.tropic_le_iff.mp ?_) g
    rwa [LinearEquiv.apply_symm_apply,map_zero]
  | add _ _ h g => rw [map_add]; exact .add h g
  | smul _ h g => rw [map_smul]; exact .smul g h

theorem charges (s : Set (R × ℝ)) (f : R ⟶ S) (a t) :
    Charges s f a t ↔ Charges (R := e.al R) s (e.via f) (e.tropic S a) t := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  swap
  · have hh := e.chargesBack (R := R) s f _ _ h
    rwa [LinearEquiv.symm_apply_apply] at hh
  induction h with
  | pair h g u i j k => rw [tropic_pair]; exact .pair (R := e.al R) (f := e.via f) h g u i j k
  | nonpos h g => exact .nonpos (by simpa only [map_zero] using e.tropic_le_iff.mpr h) g
  | add _ _ h g => rw [map_add]; exact .add h g
  | smul _ h g => rw [map_smul]; exact .smul g h

theorem covers (c : Cost R) (f : R ⟶ S) (a t) :
    c.Covers f a t ↔ (e.cost c).Covers (e.via f) (e.tropic S a) t :=
  and_congr_right' (e.charges c.entries f ..)

private theorem coversPost (c : Cost R) (f : R ⟶ S) (i : S ≅ T) (a t) :
    c.Covers f a t ↔ c.Covers (f ≫ i.hom) (Trop.map i.hom.hom a) t := by
  refine ⟨fun h => h.post _, fun h => ?_⟩
  have g := h.post i.inv
  rw [Category.assoc, ← tmap_comp, i.hom_inv_id, Category.comp_id] at g
  rwa [show Trop.map (CommAlgCat.Hom.hom (𝟙 S)) a = a from Trop.map_id _] at g

theorem covers_mer (c : Cost R) (f : R ⟶ S) (d : Deco (e.al S)) (a t) :
    c.Covers (f ≫ (e.deco d).mer) a t ↔
    (e.cost c).Covers (e.via f ≫ d.mer) (e.merTropic d a) t := by
  rw [e.covers, coversPost _ _ (e.merIso d), via_comp,
    Category.assoc, merIso_under]
  rfl

theorem covers_mer' (c : Cost R) (d : Deco (e.al R)) (a t) :
    c.Covers (e.deco d).mer a t ↔
    (e.cost c).Covers d.mer (e.merTropic d a) t := e.covers_mer c (𝟙 _) d a t

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag
