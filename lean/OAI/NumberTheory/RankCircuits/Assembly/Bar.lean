/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.HX.BarExact
public import OAI.NumberTheory.RankCircuits.HX.Iso

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

namespace HX

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} [C.Rolls]
variable {X Y Z : C.Obj} {s : Obs G} {a b : G.R}

namespace Obj

/-- Prefix quotient. -/
@[implicit_reducible] def bar (X : C.Obj) (a : G.R) := (X.rollIm a).quo

def toBar (X : C.Obj) (a : G.R) : X ⟶ₕ X.bar a := (X.rollIm a).proj

@[legal] theorem legal_bar : Legal (@bar G _ C _) := by unfold bar; legal
@[legal] theorem legal_toBar : Legal (@toBar G _ C _) := by unfold toBar; legal

theorem bar_dim (X : C.Obj) (a : G.R) : (X.bar a).dim = X.depth a :=
  Sub.dim_quo _

theorem Free.bar {B m} (h : X.Free B m) (lo : 0 ≤ a) (hi : a ≤ B) :
    (X.bar a).Free a m := h.quo_prefix lo hi

theorem Sub.Free.image_toBar {B m v} {U : X.Sub} (h : U.Free B v)
    (hX : X.Free B m) (lo : 0 ≤ a) (hi : a ≤ B) :
    ((X.toBar a).image U).Free a v := h.proj_prefix hX lo hi

@[simp] theorem toBar_surjective (X : C.Obj) (a : G.R) :
    (X.toBar a).Surjective := Sub.proj_surjective _

@[simp] theorem toBar_ker (X : C.Obj) (a : G.R) :
    (X.toBar a).ker = X.rollIm a := Sub.proj_ker _

theorem toBar_ext {f g : X.bar a ⟶ₕ Y}
    (h : ∀ x : X.El ⊤, f (X.toBar a x) = g (X.toBar a x)) : f = g := by
  ext x
  obtain ⟨x,rfl⟩ := X.toBar_surjective a x; exact h x

theorem toBar_eq_zero (x : X.El s) :
    X.toBar a x = 0 ↔ x ∈ₕ X.rollIm a := Sub.proj_eq_zero _

end Obj

namespace Hom

variable (f : X ⟶ₕ Y)

def barDesc (h : X.rollIm a ≤ f.ker) : X.bar a ⟶ₕ Y := f.desc _ h

@[legal] theorem legal_barDesc : Legal (@barDesc G _ C _) := by unfold barDesc; legal

@[simp] theorem barDesc_toBar (h : X.rollIm a ≤ f.ker) (x : X.El s) :
    f.barDesc h (X.toBar a x) = f x := f.desc_proj ..

def bar (a : G.R) : X.bar a ⟶ₕ Y.bar a :=
  f.quoMap _ _ (by rw [image_rollIm]; exact Sub.roll_le_rollIm ..)

@[legal] theorem legal_bar : Legal (@bar G _ C _) := by unfold bar; legal

@[simp] theorem bar_toBar (a : G.R) (x : X.El s) :
    f.bar a (X.toBar a x) = Y.toBar a (f x) := f.quoMap_proj ..

theorem bar_comp_toBar (a : G.R) :
    (f.bar a).comp (X.toBar a) = (Y.toBar a).comp f := by ext; simp

theorem bar_image_toBar (a : G.R) (U) :
    (f.bar a).image ((X.toBar a).image U) = (Y.toBar a).image (f.image U) := by
  rw [← image_comp, bar_comp_toBar,image_comp]

theorem bar_comp (g : Y ⟶ₕ Z) (a : G.R) :
    (g.comp f).bar a = (g.bar a).comp (f.bar a) := toBar_ext (by simp)

@[simp] theorem bar_id (a : G.R) : (Hom.id X).bar a = Hom.id _ := toBar_ext (by simp)

@[simp] theorem bar_zero (a : G.R) : (0 : X ⟶ₕ Y).bar a = 0 := toBar_ext (by simp)
theorem bar_add (g : X ⟶ₕ Y) (a : G.R) : (f+g).bar a = f.bar a + g.bar a :=
  toBar_ext (by simp)

theorem Surjective.bar {f : X ⟶ₕ Y} (h : f.Surjective) (a : G.R) :
    (f.bar a).Surjective := by
  intro s y
  obtain ⟨y,rfl⟩ := Y.toBar_surjective a y
  obtain ⟨x,rfl⟩ := h y
  exact ⟨_,bar_toBar ..⟩

end Hom

namespace Obj.Iso

def bar (f : X ≃ₕ Y) (a : G.R) : X.bar a ≃ₕ Y.bar a :=
  ⟨f.hom.bar a, Hom.bijective_of_inverse (f.symm.hom.bar a)
    (by intro x; obtain ⟨x,rfl⟩ := X.toBar_surjective a x; simp)
    (by intro y; obtain ⟨y,rfl⟩ := Y.toBar_surjective a y; simp)⟩

@[legal] theorem legal_bar : Legal (@bar G _ C _) := by unfold bar; legal

theorem bar_hom (f : X ≃ₕ Y) (a : G.R) : (f.bar a).hom = f.hom.bar a := rfl

@[simp] theorem bar_toBar (f : X ≃ₕ Y) (a : G.R) (x : X.El s) :
    f.bar a (X.toBar a x) = Y.toBar a (f x) := Hom.bar_toBar ..

end Obj.Iso

namespace Obj

def barCut (X : C.Obj) (h : a ≤ b) : X.bar b ⟶ₕ X.bar a :=
  (X.toBar a).barDesc (by rw [toBar_ker]; exact X.rollIm_anti h)

@[legal] theorem legal_barCut : Legal (@barCut G _ C _) := by unfold barCut; legal

variable (X) (h : a ≤ b)

@[simp] theorem barCut_toBar (x : X.El s) :
    X.barCut h (X.toBar b x) = X.toBar a x := Hom.barDesc_toBar ..

theorem barCut_comp_toBar :
    (X.barCut h).comp (X.toBar b) = X.toBar a := by ext; simp

@[simp] theorem barCut_image_toBar (U) :
    (X.barCut h).image ((X.toBar b).image U) = (X.toBar a).image U := by
  rw [← Hom.image_comp,barCut_comp_toBar]

@[simp] theorem barCut_surjective : (X.barCut h).Surjective := by
  intro s y
  obtain ⟨x,rfl⟩ := X.toBar_surjective a y
  exact ⟨_,barCut_toBar ..⟩

@[simp] theorem barCut_ker : (X.barCut h).ker = (X.bar b).rollIm a := by
  ext y
  rw [Hom.mem_ker, mem_rollIm]
  constructor
  · obtain ⟨x,rfl⟩ := X.toBar_surjective b y
    rw [barCut_toBar,toBar_eq_zero,mem_rollIm]
    rintro ⟨x,rfl⟩; rw [Hom.apply_roll]; exact ⟨_,rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨x,rfl⟩ := X.toBar_surjective b y
    rw [← Hom.apply_roll,barCut_toBar,toBar_eq_zero]
    exact roll_mem_rollIm x a
