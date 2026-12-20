module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits


@[expose] public section
noncomputable section
universe u v

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces

open CategoryTheory MonoidalCategory CartesianMonoidalCategory CategoryTheory.Limits

variable {M : Type*} {N : Type*}
  [Category.{v} M] [Category.{v} N]

/-- The mixed site for the change-of-fiber functor `g`. Object
`⟨D,X⟩` is the product of the model object `D` and generic object `X`. -/
structure MixedSite (g : M ⥤ N) where
  D : M
  X : N

namespace MixedSite

variable {g : M ⥤ N}
variable [CartesianMonoidalCategory N]

/-- Total generic part of a mixed object. -/
abbrev gen (U : MixedSite g) : N := g.obj U.D ⊗ U.X

/-- Maps between mixed objects: a model map, and a generic map from
the total generic part to the generic factor. -/
structure Hom (U V : MixedSite g) where
  m : U.D ⟶ V.D
  x : U.gen ⟶ V.X

variable {U V W : MixedSite g}

theorem ext' {f f' : Hom U V} (h : f.m = f'.m) (k : f.x = f'.x) : f = f' := by
  cases f; cases f'; cases h; cases k; rfl

/-- Total generic map. -/
def Hom.gen (f : Hom U V) : U.gen ⟶ V.gen :=
  lift (fst _ _ ≫ g.map f.m) f.x

instance : Category (MixedSite g) where
  Hom := Hom
  id U := ⟨𝟙 _, snd _ _⟩
  comp f g := ⟨f.m ≫ g.m, f.gen ≫ g.x⟩
  id_comp _ := ext' (Category.id_comp _) (by simp [Hom.gen])
  comp_id _ := ext' (Category.comp_id _) (by simp [Hom.gen])
  assoc _ _ _ := ext' (Category.assoc _ _ _) (by
    simp [Hom.gen, ← Category.assoc, comp_lift])

@[ext] theorem Hom.ext {f f' : U ⟶ V} (h : f.m = f'.m) (k : f.x = f'.x) : f = f' :=
  ext' h k

@[reassoc (attr := simp)] theorem gen_fst (f : U ⟶ V) :
    f.gen ≫ fst _ _ = fst _ _ ≫ g.map f.m := lift_fst ..

@[reassoc (attr := simp)] theorem gen_snd (f : U ⟶ V) :
    f.gen ≫ snd _ _ = f.x := lift_snd ..

@[simp] theorem id_m : (𝟙 U : U ⟶ U).m = 𝟙 _ := rfl
@[simp] theorem id_x : (𝟙 U : U ⟶ U).x = snd _ _ := rfl
@[simp] theorem id_gen : (𝟙 U : U ⟶ U).gen = 𝟙 _ := by simp [Hom.gen]

@[simp] theorem comp_m (f : U ⟶ V) (h : V ⟶ W) : (f ≫ h).m = f.m ≫ h.m := rfl
@[simp] theorem comp_x (f : U ⟶ V) (h : V ⟶ W) : (f ≫ h).x = f.gen ≫ h.x := rfl
@[simp] theorem comp_gen (f : U ⟶ V) (h : V ⟶ W) : (f ≫ h).gen = f.gen ≫ h.gen := by
  ext <;> simp

/-- Projection to model factor. -/
@[simps] def model (g : M ⥤ N) : MixedSite g ⥤ M where
  obj U := U.D
  map f := f.m

/-- Total generic part. -/
@[simps] def total (g : M ⥤ N) : MixedSite g ⥤ N where
  obj U := U.gen
  map f := f.gen

/-- Model factor inclusion. -/
@[implicit_reducible] def b (g : M ⥤ N) : M ⥤ MixedSite g where
  obj D := ⟨D, 𝟙_ N⟩
  map f := ⟨f,toUnit _⟩
  map_id _ := Hom.ext rfl (toUnit_unique ..)
  map_comp _ _ := Hom.ext rfl (toUnit_unique ..)

def toB (U : MixedSite g) (D : M) (f : U.D ⟶ D) : U ⟶ (b g).obj D :=
  ⟨f,toUnit _⟩

theorem toB_ext {D : M} {f f' : U ⟶ (b g).obj D} (h : f.m = f'.m) : f = f' :=
  Hom.ext h (toUnit_unique (X := _ ) f.x f'.x)

@[simp] theorem toB_m (D : M) (f : U.D ⟶ D) : (toB U D f).m = f := rfl

instance : (b g).Faithful := ⟨fun h => congrArg Hom.m h⟩
instance : (b g).Full := ⟨fun f => ⟨f.m, toB_ext rfl⟩⟩

/-- Maps both of whose components are independent (separated maps). -/
def box {U V : MixedSite g} (f : U.D ⟶ V.D) (k : U.X ⟶ V.X) : U ⟶ V :=
  ⟨f, snd _ _ ≫ k⟩

@[simp] theorem box_m (f : U.D ⟶ V.D) (k : U.X ⟶ V.X) :
    (box f k : U ⟶ V).m = f := rfl
@[simp] theorem box_x (f : U.D ⟶ V.D) (k : U.X ⟶ V.X) :
    (box f k : U ⟶ V).x = snd _ _ ≫ k := rfl

@[simp high] theorem comp_box_x (f : U ⟶ V) (h : V.D ⟶ W.D) (k : V.X ⟶ W.X) :
    (f ≫ (box h k : V ⟶ W)).x = f.x ≫ k := gen_snd_assoc f k

/-- A separated isomorphism. -/
def boxIso (i : U.D ≅ V.D) (j : U.X ≅ V.X) : U ≅ V where
  hom := box i.hom j.hom
  inv := box i.inv j.inv
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

variable [CartesianMonoidalCategory M]

/-- Generic factor inclusion. -/
@[implicit_reducible] def a (g : M ⥤ N) : N ⥤ MixedSite g where
  obj X := ⟨𝟙_ M,X⟩
  map f := ⟨𝟙 _, snd _ _ ≫ f⟩
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp [Hom.gen]

def toA (U : MixedSite g) (X : N) (f : U.gen ⟶ X) : U ⟶ (a g).obj X :=
  ⟨toUnit _,f⟩

theorem toA_ext {X : N} {f f' : U ⟶ (a g).obj X} (h : f.x = f'.x) : f = f' :=
  Hom.ext (toUnit_unique ..) h

@[simp] theorem toA_x (X : N) (f : U.gen ⟶ X) : (toA U X f).x = f := rfl

omit [CartesianMonoidalCategory M] in
@[simp] theorem b_map_m {D E : M} (f : D ⟶ E) : ((b g).map f).m = f := rfl
@[simp] theorem a_map_x {X Y : N} (f : X ⟶ Y) : ((a g).map f).x = snd _ _ ≫ f := rfl

@[simp high] theorem comp_a_x {X Y : N} (f : U ⟶ (a g).obj X) (k : X ⟶ Y) :
    (f ≫ (a g).map k).x = f.x ≫ k :=
  gen_snd_assoc f k

theorem sp_natural {D E : M} (f : D ⟶ E) :
    (b g).map f ≫ toA _ (g.obj E) (fst _ _) =
    toA _ (g.obj D) (fst _ _) ≫ (a g).map (g.map f) := by
  apply toA_ext; simp

/-- Specialization into generic fibers. -/
def sp (g : M ⥤ N) : b g ⟶ g ⋙ a g where
  app _ := toA _ _ (fst _ _)
  naturality _ _ f := sp_natural f

@[simp] theorem sp_x (D : M) : ((sp g).app D).x = fst _ _ := rfl

/-! ### Cartesian structure -/

namespace Aux

def terminal : IsTerminal (mk (𝟙_ M) (𝟙_ N) : MixedSite g) :=
  .ofUniqueHom (fun _ => ⟨toUnit _, toUnit _⟩)
    (fun _ _ => Hom.ext (toUnit_unique ..) (toUnit_unique ..))

abbrev prod (V W : MixedSite g) : MixedSite g :=
  ⟨V.D ⊗ W.D, V.X ⊗ W.X⟩

def p (V W : MixedSite g) : prod V W ⟶ V := box (fst _ _) (fst _ _)
def q (V W : MixedSite g) : prod V W ⟶ W := box (snd _ _) (snd _ _)

def pair (f : U ⟶ V) (k : U ⟶ W) : U ⟶ prod V W :=
  ⟨lift f.m k.m, lift f.x k.x⟩

theorem pf (f : U ⟶ V) (k : U ⟶ W) : pair f k ≫ p _ _ = f :=
  Hom.ext (lift_fst _ _) ((comp_box_x ..).trans (lift_fst _ _))

theorem qf (f : U ⟶ V) (k : U ⟶ W) : pair f k ≫ q _ _ = k :=
  Hom.ext (lift_snd _ _) ((comp_box_x ..).trans (lift_snd _ _))

theorem ext (a b : U ⟶ prod V W)
    (h : a ≫ p _ _ = b ≫ p _ _) (k : a ≫ q _ _ = b ≫ q _ _) : a = b :=
  Hom.ext
    (CartesianMonoidalCategory.hom_ext _ _ (congrArg Hom.m h) (congrArg Hom.m k))
    (CartesianMonoidalCategory.hom_ext _ _
      ((comp_box_x ..).symm.trans ((congrArg Hom.x h).trans (comp_box_x ..)))
      ((comp_box_x ..).symm.trans ((congrArg Hom.x k).trans (comp_box_x ..))))

def binary (V W : MixedSite g) :
    IsLimit (BinaryFan.mk (p V W) (q V W)) :=
  BinaryFan.IsLimit.mk _ pair pf qf (fun _ _ _ h k =>
    ext _ _ (h.trans (pf _ _).symm) (k.trans (qf _ _).symm))

end Aux

instance : CartesianMonoidalCategory (MixedSite g) :=
  .ofChosenFiniteProducts ⟨_, Aux.terminal⟩ (fun V W => ⟨_, Aux.binary V W⟩)

instance : BraidedCategory (MixedSite g) := .ofCartesianMonoidalCategory

@[simp] theorem fst_m : (fst V W).m = fst _ _ := rfl
@[simp] theorem snd_m : (snd V W).m = snd _ _ := rfl

@[simp high] theorem comp_fst_x (f : U ⟶ V ⊗ W) :
    (f ≫ fst V W).x = f.x ≫ fst _ _ := comp_box_x ..
@[simp high] theorem comp_snd_x (f : U ⟶ V ⊗ W) :
    (f ≫ snd V W).x = f.x ≫ snd _ _ := comp_box_x ..

@[simp] theorem lift_m (f : U ⟶ V) (k : U ⟶ W) : (lift f k).m = lift f.m k.m := rfl

@[simp] theorem lift_x (f : U ⟶ V) (k : U ⟶ W) : (lift f k).x = lift f.x k.x := rfl

/-- Projection to the model factor. -/
def pb (U : MixedSite g) : U ⟶ (b g).obj U.D := toB _ _ (𝟙 _)
/-- Projection to the generic factor. -/
def pa (U : MixedSite g) : U ⟶ (a g).obj U.X := toA _ _ (snd _ _)

omit [CartesianMonoidalCategory M] in
@[simp] theorem pb_m : (pb U).m = 𝟙 _ := rfl
@[simp] theorem pa_x : (pa U).x = snd _ _ := rfl

theorem pbpa_ext (f k : U ⟶ V) (h : f ≫ pb V = k ≫ pb V)
    (j : f ≫ pa V = k ≫ pa V) : f = k := by
  exact Hom.ext (by simpa using congrArg Hom.m h) (by simpa using congrArg Hom.x j)

def split (U : MixedSite g) : U ≅ (b g).obj U.D ⊗ (a g).obj U.X :=
  boxIso (ρ_ _).symm (λ_ _).symm

def badj (g : M ⥤ N) : model g ⊣ b g :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun U D =>
        ⟨toB U D, Hom.m, fun _ => rfl, fun _ => toB_ext rfl⟩
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => toB_ext rfl }

def aadj (g : M ⥤ N) : total g ⊣ a g :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun U X =>
        ⟨toA U X, Hom.x, fun _ => rfl, fun _ => toA_ext rfl⟩
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun f k => toA_ext (comp_a_x (toA _ _ f) k).symm }

instance : (b g).IsRightAdjoint := (badj g).isRightAdjoint
instance : (a g).IsRightAdjoint := (aadj g).isRightAdjoint

instance [BraidedCategory M] : (b g).Braided := .ofChosenFiniteProducts _
instance [BraidedCategory N] : (a g).Braided := .ofChosenFiniteProducts _

/-! ### Change of sites -/

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

section

variable {M' : Type*} {N' : Type*} [Category.{v} M'] [Category.{v} N']
    [CartesianMonoidalCategory M'] [CartesianMonoidalCategory N']
    {g' : M' ⥤ N'} (F : M ⥤ M') (G : N ⥤ N') (s : F ⋙ g' ⟶ g ⋙ G)
    [G.Monoidal]

section
omit [CartesianMonoidalCategory M] [CartesianMonoidalCategory M']

namespace Push

abbrev obj (g' : M' ⥤ N') (F : M ⥤ M') (G : N ⥤ N') (U : MixedSite g) : MixedSite g' :=
  ⟨F.obj U.D,G.obj U.X⟩

def base (D : M) : g'.obj (F.obj D) ⟶ G.obj (g.obj D) := s.app D

def comp (U : MixedSite g) : (obj g' F G U).gen ⟶ G.obj U.gen :=
  base F G s U.D ▷ _ ≫ μ G _ _

def map (f : U ⟶ V) : obj g' F G U ⟶ obj g' F G V :=
  ⟨F.map f.m, comp F G s U ≫ G.map f.x⟩

@[reassoc] lemma fst_comp (U : MixedSite g) :
    comp F G s U ≫ G.map (fst (g.obj U.D) U.X) = fst _ _ ≫ base F G s U.D := by
  simp [comp]

@[reassoc] lemma snd_comp (U : MixedSite g) :
    comp F G s U ≫ G.map (snd (g.obj U.D) U.X) = snd _ _ := by
  simp [comp]

@[reassoc] lemma gen_comp (f : U ⟶ V) :
    (map F G s f).gen ≫ comp F G s V = comp F G s U ≫ G.map f.gen := by
  have nat : g'.map (map F G s f).m ≫ base F G s V.D =
      base F G s U.D ≫ G.map (g.map f.m) := s.naturality f.m
  apply (cancel_mono (δ G (g.obj V.D) V.X)).1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, δ_fst, Category.assoc, fst_comp,
      gen_fst_assoc, nat, Category.assoc, δ_fst, ← G.map_comp, gen_fst,
      G.map_comp, fst_comp_assoc]
  · rw [Category.assoc, Category.assoc, δ_snd, Category.assoc, snd_comp,
      gen_snd, Category.assoc, δ_snd, ← G.map_comp, gen_snd]
    rfl

theorem id_map : map F G s (𝟙 U) = 𝟙 _ :=
  Hom.ext (F.map_id _) (snd_comp ..)

theorem comp_map (f : U ⟶ V) (k : V ⟶ W) :
    map F G s (f ≫ k) = map F G s f ≫ map F G s k := by
  refine Hom.ext (F.map_comp ..) ?_
  change comp _ _ _ _ ≫ G.map (f.gen ≫ k.x) =
    (map F G s f).gen ≫ comp _ _ _ _ ≫ G.map k.x
  rw [gen_comp_assoc, G.map_comp]

end Push

/-- Push mixed objects along a map of sites with comparison. -/
@[implicit_reducible] def push : MixedSite g ⥤ MixedSite g' where
  obj := Push.obj g' F G
  map := Push.map F G s
  map_id _ := Push.id_map ..
  map_comp _ _ := Push.comp_map ..

theorem push_box (f : U.D ⟶ V.D) (k : U.X ⟶ V.X) :
    (push F G s).map (box f k : U ⟶ V) = box (F.map f) (G.map k) := by
  refine Hom.ext rfl ?_
  change Push.comp F G s U ≫ G.map (snd _ _ ≫ k) = snd _ _ ≫ G.map k
  rw [G.map_comp, Push.snd_comp_assoc]

end

variable [F.Monoidal]

def pushBP (U V : MixedSite g) :
    (push F G s).obj (U ⊗ V) ≅ (push F G s).obj U ⊗ (push F G s).obj V :=
  boxIso (μIso F U.D V.D).symm (μIso G U.X V.X).symm

theorem pushBP_hom (U V : MixedSite g) : (pushBP F G s U V).hom =
    CartesianMonoidalCategory.prodComparison (push F G s) U V := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [CartesianMonoidalCategory.prodComparison_fst]
    rw [show fst U V = box (fst _ _) (fst _ _) from rfl, push_box]
    apply Hom.ext
    · exact δ_fst ..
    · rw [comp_fst_x]
      exact (Category.assoc ..).trans (congrArg _ (δ_fst ..))
  · rw [CartesianMonoidalCategory.prodComparison_snd]
    rw [show snd U V = box (snd _ _) (snd _ _) from rfl, push_box]
    apply Hom.ext
    · exact δ_snd ..
    · rw [comp_snd_x]
      exact (Category.assoc ..).trans (congrArg _ (δ_snd ..))

instance : (push F G s).Braided :=
  have : IsIso (CartesianMonoidalCategory.terminalComparison (push F G s)) := by
    let e : (push F G s).obj (𝟙_ _) ≅ 𝟙_ _ := boxIso (εIso F).symm (εIso G).symm
    rw [toUnit_unique (CartesianMonoidalCategory.terminalComparison (push F G s)) e.hom]
    infer_instance
  have (U V : MixedSite g) : IsIso
      (CartesianMonoidalCategory.prodComparison (push F G s) U V) := by
    rw [← pushBP_hom]
    infer_instance
  have := preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison (push F G s)
  have := CartesianMonoidalCategory.preservesLimit_empty_of_isIso_terminalComparison
    (push F G s)
  have := preservesLimitsOfShape_pempty_of_preservesTerminal (push F G s)
  have := PreservesFiniteProducts.of_preserves_binary_and_terminal (push F G s)
  .ofChosenFiniteProducts _

def pushBObj (D : M) : (push F G s).obj ((b g).obj D) ≅ (b g').obj (F.obj D) :=
  boxIso (Iso.refl _) (εIso G).symm

def pushB : b g ⋙ push F G s ≅ F ⋙ b g' :=
  NatIso.ofComponents (pushBObj F G s) (fun f =>
    toB_ext ((Category.comp_id (F.map f)).trans (Category.id_comp _).symm))

def pushAObj (X : N) : (push F G s).obj ((a g).obj X) ≅ (a g').obj (G.obj X) :=
  boxIso (εIso F).symm (Iso.refl _)

theorem pushAObj_x (X : N) :
    (pushAObj F G s X).hom.x = snd _ _ := Category.comp_id _

theorem pushAObj_comp_x {X : N} {W : MixedSite g'}
    (f : W ⟶ (push F G s).obj ((a g).obj X)) :
    (f ≫ (pushAObj F G s X).hom).x = f.x := by
  rw [comp_x, pushAObj_x]
  exact gen_snd _

theorem pushA_nat {X Y : N} (f : X ⟶ Y) :
    (push F G s).map ((a g).map f) ≫ (pushAObj F G s Y).hom =
    (pushAObj F G s X).hom ≫ (a g').map (G.map f) := by
  apply toA_ext
  rw [pushAObj_comp_x, comp_a_x, pushAObj_x]
  exact congrArg Hom.x (push_box (U := (a g).obj X) (V := (a g).obj Y)
    F G s (𝟙 _) f)

def pushA : a g ⋙ push F G s ≅ G ⋙ a g' :=
  NatIso.ofComponents (pushAObj F G s) (fun f => pushA_nat F G s f)

def spD (g : M ⥤ N) (D : M) : (b g).obj D ⟶ (a g).obj (g.obj D) :=
  (sp g).app D

theorem push_sp' (D : M) :
    (push F G s).map (spD g D) ≫ (pushAObj F G s (g.obj D)).hom =
    ((pushBObj F G s D).hom ≫ spD g' (F.obj D)) ≫
      (a g').map (Push.base F G s D) := by
  apply toA_ext
  rw [pushAObj_comp_x, comp_a_x]
  exact (Push.fst_comp F G s ((b g).obj D)).trans
    (congrArg (· ≫ _) ((gen_fst (pushBObj F G s D).hom).trans
      ((congrArg (fst _ _ ≫ ·) (g'.map_id (F.obj D))).trans
        (Category.comp_id _))).symm)

theorem push_sp (D : M) :
    (push F G s).map ((sp g).app D) ≫ (pushA F G s).hom.app (g.obj D) =
    (pushB F G s).hom.app D ≫ (sp g').app (F.obj D) ≫ (a g').map (s.app D) :=
  (push_sp' F G s D).trans (Category.assoc ..)

end

end MixedSite
end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces
