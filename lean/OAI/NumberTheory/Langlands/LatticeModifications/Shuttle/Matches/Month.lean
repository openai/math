module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.League
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Yard
public import OAI.CategoryTheory.Langlands.CatRat

/-!
# Germs of heart arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open _root_.CategoryTheory DG

open scoped Ac

open Filter

variable {I : Type} {U : UFrame I} {A B : I → Heart}

structure Month (_U : UFrame I) (A : I → Heart) where
  val : Entries A

namespace Month

variable {X Y Z : Month U A}

section
local instance : CategoryStruct (Month U A) where
  Hom X Y := Jet U (fun i => Mor (X.val i) (Y.val i))
  id _ := Jet.mk U fun _ => aid _
  comp f g := Jet.mk U fun i => f.atY i ≫ₐ g.atY i

def ink (f : X ⟶ Y) (i) : Mor (X.val i) (Y.val i) := Jet.atY f i

lemma ext {f g : X ⟶ Y} (h : ∀ᶠ i in U.f, ink f i = ink g i) : f = g := Jet.ext h

lemma ink_id (X : Month U A) : ∀ᶠ i in U.f, ink (𝟙 X) i = aid _ := Jet.atY_mk ..
lemma ink_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∀ᶠ i in U.f, ink (f ≫ g) i = ink f i ≫ₐ ink g i := Jet.atY_mk ..

instance : Category (Month U A) where
  id_comp f := ext (by
    filter_upwards [ink_comp (𝟙 _) f, ink_id _] with i e w
    rw [e,w]; simp)
  comp_id f := ext (by
    filter_upwards [ink_comp f (𝟙 _), ink_id _] with i e w
    rw [e,w]; simp)
  assoc f g h := ext (by
    filter_upwards [ink_comp (f ≫ g) h, ink_comp f g, ink_comp f (g ≫ h),
      ink_comp g h] with i e w u v
    rw [e,w,u,v]; simp)

end

section
local instance : AddCommGroup (X ⟶ Y) := inferInstanceAs (AddCommGroup (Jet ..))

lemma ink_add (f g : X ⟶ Y) : ∀ᶠ i in U.f, ink (f + g) i = ink f i + ink g i :=
  Jet.atY_add ..

instance : Preadditive (Month U A) where
  comp_add _ _ _ f g h := ext (by
    filter_upwards [ink_comp f (g+h), ink_add g h, ink_add (f ≫ g) (f ≫ h),
      ink_comp f g,ink_comp f h] with i e w u v s
    rw [e,w,u,v,s,Mor.seq_add])
  add_comp _ _ _ f g h := ext (by
    filter_upwards [ink_comp (f+g) h, ink_add f g, ink_add (f ≫ h) (g ≫ h),
      ink_comp f h,ink_comp g h] with i e w u v s
    rw [e,w,u,v,s,Mor.add_seq])

end

instance : Linear ℚ (Month U A) :=
  @Yard.ofModule _ _ _ (fun _ _ => inferInstanceAs (Module ℚ (Jet ..)))

def jot (X Y : Month U A) (f : ∀ i, Mor (X.val i) (Y.val i)) : X ⟶ Y :=
  Jet.mk U f
lemma ink_jot (X Y : Month U A) (f : ∀ i, Mor (X.val i) (Y.val i)) :
    ∀ᶠ i in U.f, ink (jot X Y f) i = f i := Jet.atY_mk ..

variable (e : Test A B)

abbrev sample (X : Month U A) : Month U B := ⟨fun i => e i (X.val i)⟩

def smear (f : X ⟶ Y) : sample e X ⟶ sample e Y :=
  jot _ _ fun i => (e i).map (ink f i)

lemma ink_smear (f : X ⟶ Y) :
    ∀ᶠ i in U.f, ink (smear e f) i = (e i).map (ink f i) :=
  ink_jot ..

@[instance_reducible] def read : Month U A ⥤ Month U B where
  obj := sample e
  map := smear e
  map_id X := ext (by
    filter_upwards [ink_smear e (𝟙 X),ink_id X,ink_id (sample e X)] with i a b c
    rw [a,b,c,AF.map_aid])
  map_comp f g := ext (by
    filter_upwards [ink_smear e (f ≫ g),ink_comp f g,ink_comp (smear e f) (smear e g),
      ink_smear e f,ink_smear e g] with i a b c d k
    rw [a,b,c,d,k,AF.map_seq])

lemma ink_read (f : X ⟶ Y) :
    ∀ᶠ i in U.f, ink ((read e).map f) i = (e i).map (ink f i) := ink_smear ..

instance : (read (U := U) e).Additive where
  map_add {X Y f g} := ext (by
    filter_upwards [ink_read e (f+g),ink_add f g,ink_add ((read e).map f) ((read e).map g),
      ink_read e f,ink_read e g] with i a b c d k
    rw [a,b,c,d,k,AF.map_add])

variable {e} {e' : Test A B}

def wave (g : ∀ i, AT (e i) (e' i)) :
    read (U := U) e ⟶ read e' where
  app X := jot _ _ fun i => (g i).app (X.val i)
  naturality {X Y} f := by
    let h Z : (read e).obj Z ⟶ (read (U := U) e').obj Z :=
      jot _ _ fun i => (g i).app (Z.val i)
    have w Z : ∀ᶠ i in U.f, ink (h Z) i = (g i).app (Z.val i) := ink_jot ..
    change (read e).map f ≫ h Y = h X ≫ (read e').map f
    apply ext
    filter_upwards [ink_comp ((read e).map f) (h Y),ink_comp (h X) ((read e').map f),
      ink_read e f,ink_read e' f,w X,w Y] with i a b c d k j
    rw [a,b,c,d,k,j]; exact (g i).natural _

lemma ink_wave (g : ∀ i, AT (e i) (e' i)) (X : Month U A) :
    ∀ᶠ i in U.f, ink ((wave g).app X) i = (g i).app (X.val i) := ink_jot ..

end Month
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
