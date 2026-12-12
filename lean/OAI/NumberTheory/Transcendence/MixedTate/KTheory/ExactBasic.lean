module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ExactBiprod
public import Mathlib.Algebra.Category.Grp.Preadditive

/-!
# Probed exact categories

Our K calculations use categories of modules and diagrams thereof.
Rather than abstract over all exact categories we only need this
setting: a preadditive category with a jointly faithful family of
additive functors to abelian groups, the 'probes'. We also require
that factorization through a given probe-injection or probe-surjection
can be checked after probing.

`SES` is detected probe-wise. We call the category exact (`IsExact`)
if the maps which occur as the left half of a SES are closed under
compositions, and likewise on the right, and the category has finite
biproducts. We prove the needed exact-category API directly in this setting.

`IsExactFn` means additive and sending SES to SES (independent of
whether the categories themselves are exact).
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory

class Probes (C : Type) [SmallCategory C] [Preadditive C] where
  Index : Type
  probe : Index → C ⥤ AddCommGrpCat.{0}
  additive (i : Index) : (probe i).Additive
  faithful {X Y : C} {f g : X ⟶ Y}
    (h : ∀ i x, (probe i).map f x = (probe i).map g x) : f = g
  lift {X Y Z : C} (f : X ⟶ Y) (g : Z ⟶ Y)
    (mono : ∀ i, Function.Injective ((probe i).map f))
    (range : ∀ i z, ∃ x, (probe i).map f x = (probe i).map g z) :
    ∃ t, t ≫ f = g
  descend {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z)
    (epi : ∀ i, Function.Surjective ((probe i).map f))
    (kernel : ∀ i x, (probe i).map f x = 0 → (probe i).map g x = 0) :
    ∃ t, f ≫ t = g

attribute [instance] Probes.additive

variable {C : Type} [SmallCategory C] [Preadditive C] [Probes C] {X Y Z W : C}
variable {D : Type} [SmallCategory D] [Preadditive D] [Probes D]

export Probes (probe)

abbrev pobj (i : Probes.Index C) (X : C) : AddCommGrpCat.{0} := (probe i).obj X

def pmap (i : Probes.Index C) (f : X ⟶ Y) : pobj i X →+ pobj i Y :=
  ((probe i).map f).hom

section

variable (i : Probes.Index C)

@[simp] lemma pmap_id (x : pobj i X) : pmap i (𝟙 X) x = x := by
  unfold pmap; rw [(probe i).map_id]; rfl

@[simp] lemma pmap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : pobj i X) :
    pmap i (f ≫ g) x = pmap i g (pmap i f x) := by
  unfold pmap; rw [Functor.map_comp]; rfl

@[simp] lemma pmap_zero (x : pobj i X) : pmap i (0 : X ⟶ Y) x = 0 := by
  unfold pmap; rw [Functor.map_zero]; rfl

@[simp] lemma pmap_add (f g : X ⟶ Y) (x : pobj i X) :
    pmap i (f + g) x = pmap i f x + pmap i g x := by
  unfold pmap; rw [Functor.map_add]; rfl

@[simp] lemma pmap_sub (f g : X ⟶ Y) (x : pobj i X) :
    pmap i (f - g) x = pmap i f x - pmap i g x := by
  unfold pmap; rw [Functor.map_sub]; rfl

@[simp] lemma pmap_neg (f : X ⟶ Y) (x : pobj i X) :
    pmap i (-f) x = - (pmap i f x) := by
  unfold pmap; rw [Functor.map_neg]; rfl


end

lemma probe_ext {f g : X ⟶ Y} (h : ∀ i x, pmap i f x = pmap i g x) : f = g :=
  Probes.faithful h

def Pmono (f : X ⟶ Y) : Prop := ∀ i, Function.Injective (pmap i f)
def Pepi (f : X ⟶ Y) : Prop := ∀ i, Function.Surjective (pmap i f)

structure SES (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  inj : Pmono f
  surj : Pepi g
  exact : ∀ i y, pmap i g y = 0 ↔ ∃ x, pmap i f x = y

def AdMono (f : X ⟶ Y) : Prop := ∃ (Z : C) (g : Y ⟶ Z), SES f g
def AdEpi (f : X ⟶ Y) : Prop := ∃ (Z : C) (g : Z ⟶ X), SES g f

/-- A concrete exact category in our sense. -/
class IsExact (C : Type) [SmallCategory C] [Preadditive C] [Probes C] : Prop where
  zero : HasZeroObject C
  biprods : HasBinaryBiproducts C
  comp_mono {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    AdMono f → AdMono g → AdMono (f ≫ g)
  comp_epi {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    AdEpi f → AdEpi g → AdEpi (f ≫ g)

/-- An additive functor preserving SES. -/
structure IsExactFn (F : C ⥤ D) : Prop where
  add : F.Additive
  map {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} :
    SES f g → SES (F.map f) (F.map g)


-- Low-priority scoped fallbacks.
attribute [scoped instance 25] IsExact.zero IsExact.biprods

lemma pmono_iff (f : X ⟶ Y) : Pmono f ↔ ∀ i x, pmap i f x = 0 → x = 0 :=
  forall_congr' (fun _ => injective_iff_map_eq_zero _)

lemma Pmono.zero {f : X ⟶ Y} (hf : Pmono f) (i : Probes.Index C) (x : pobj i X)
    (h : pmap i f x = 0) : x = 0 := (pmono_iff _).mp hf i x h

lemma Pmono.mono {f : X ⟶ Y} (hf : Pmono f) : Mono f :=
  ⟨fun _ _ e => probe_ext (fun i x => hf i (by rw [← pmap_comp, ← pmap_comp, e]))⟩

lemma Pepi.epi {f : X ⟶ Y} (hf : Pepi f) : Epi f :=
  ⟨fun _ _ e => probe_ext fun i y => by
    obtain ⟨x, rfl⟩ := hf i y
    rw [← pmap_comp, ← pmap_comp, e]⟩

lemma Pmono.cancel {f : X ⟶ Y} (hf : Pmono f) {g h : Z ⟶ X} :
    g ≫ f = h ≫ f ↔ g = h := by have := hf.mono; exact cancel_mono f

lemma Pepi.cancel {f : X ⟶ Y} (hf : Pepi f) {g h : Y ⟶ Z} :
    f ≫ g = f ≫ h ↔ g = h := by have := hf.epi; exact cancel_epi f

lemma Pmono.lift {f : X ⟶ Y} (hf : Pmono f) (g : Z ⟶ Y)
    (h : ∀ i z, ∃ x, pmap i f x = pmap i g z) : ∃ t, t ≫ f = g :=
  Probes.lift f g hf h

lemma Pepi.descend {f : X ⟶ Y} (hf : Pepi f) (g : X ⟶ Z)
    (h : ∀ i x, pmap i f x = 0 → pmap i g x = 0) : ∃ t, f ≫ t = g :=
  Probes.descend f g hf h

lemma isIso_of_probe {f : X ⟶ Y} (hinj : Pmono f) (hsurj : Pepi f) : IsIso f := by
  obtain ⟨g, hg⟩ := hinj.lift (𝟙 Y) (fun i y => hsurj i _)
  exact ⟨g, hinj.cancel.mp (by simp [hg]), hg⟩

lemma Pmono.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Pmono f) (hg : Pmono g) : Pmono (f ≫ g) := by
  intro i x y h
  rw [pmap_comp, pmap_comp] at h
  exact hf i (hg i h)

lemma Pepi.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : Pepi f) (hg : Pepi g) : Pepi (f ≫ g) := by
  intro i z
  obtain ⟨y, rfl⟩ := hg i z
  obtain ⟨x, rfl⟩ := hf i y
  exact ⟨x, by simp⟩

lemma Pmono.left {f : X ⟶ Y} {g : Y ⟶ Z} (h : Pmono (f ≫ g)) : Pmono f :=
  fun i _ _ e => h i (by simp [e])

lemma Pepi.right {f : X ⟶ Y} {g : Y ⟶ Z} (h : Pepi (f ≫ g)) : Pepi g := by
  intro i z
  obtain ⟨x, rfl⟩ := h i z
  rw [pmap_comp]
  exact ⟨_, rfl⟩

lemma pmono_id (X : C) : Pmono (𝟙 X) :=
  fun _ _ _ h => by simpa using h

lemma pepi_id (X : C) : Pepi (𝟙 X) :=
  fun _ x => ⟨x, by simp⟩

lemma Pmono.of_retraction {f : X ⟶ Y} (g : Y ⟶ X) (h : f ≫ g = 𝟙 X) : Pmono f :=
  Pmono.left (g := g) (h.symm ▸ pmono_id X)

lemma Pepi.of_section {f : X ⟶ Y} (g : Y ⟶ X) (h : g ≫ f = 𝟙 Y) : Pepi f :=
  Pepi.right (f := g) (h.symm ▸ pepi_id Y)

lemma Pmono.of_iso (f : X ⟶ Y) [IsIso f] : Pmono f :=
  .of_retraction (inv f) (by simp)

lemma Pepi.of_iso (f : X ⟶ Y) [IsIso f] : Pepi f :=
  .of_section (inv f) (by simp)

lemma probe_zero (h : IsZero X) {i : Probes.Index C} (x : pobj i X) : x = 0 := by
  rw [← pmap_id i x, h.eq_of_src (𝟙 X) 0, pmap_zero]

lemma probe_isZero (h : ∀ i (x : pobj i X), x = 0) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  exact probe_ext fun i x => by simpa using h i x

lemma Pmono.of_isZero (h : IsZero X) (f : X ⟶ Y) : Pmono f :=
  (pmono_iff _).mpr fun _ x _ => probe_zero h x

lemma Pepi.of_isZero (h : IsZero Y) (f : X ⟶ Y) : Pepi f :=
  fun _ y => ⟨0, by rw [map_zero, probe_zero h y]⟩

lemma Pmono.isZero {f : X ⟶ Y} (hf : Pmono f) (h : IsZero Y) : IsZero X :=
  probe_isZero fun i x => hf.zero i x (probe_zero h _)

lemma Pepi.isZero {f : X ⟶ Y} (hf : Pepi f) (h : IsZero X) : IsZero Y :=
  probe_isZero fun i y => by
    obtain ⟨x, rfl⟩ := hf i y
    rw [probe_zero h x, map_zero]

namespace SES

variable {f : X ⟶ Y} {g : Y ⟶ Z} (s : SES f g)
include s

lemma van (i : Probes.Index C) (x : pobj i X) :
    pmap i g (pmap i f x) = 0 := (s.exact i _).mpr ⟨_, rfl⟩

@[reassoc] lemma comp_zero : f ≫ g = 0 :=
  probe_ext fun i _ => by rw [pmap_comp, s.van, pmap_zero]

lemma fill {i : Probes.Index C} {y : pobj i Y} (h : pmap i g y = 0) :
    ∃ x, pmap i f x = y := (s.exact i y).mp h

lemma lift (a : W ⟶ Y) (h : a ≫ g = 0) : ∃ b, b ≫ f = a :=
  s.inj.lift a fun _ _ => s.fill (by rw [← pmap_comp, h, pmap_zero])

lemma descend (a : Y ⟶ W) (h : f ≫ a = 0) : ∃ b, g ≫ b = a :=
  s.surj.descend a fun _ _ e => by
    obtain ⟨x, rfl⟩ := s.fill e
    rw [← pmap_comp, h, pmap_zero]

lemma isZero_left (hg : Pmono g) : IsZero X :=
  probe_isZero fun i x => s.inj.zero i x (hg.zero i _ (s.van i x))

lemma isZero_right (hf : Pepi f) : IsZero Z :=
  probe_isZero fun i z => by
    obtain ⟨y, rfl⟩ := s.surj i z
    obtain ⟨x, rfl⟩ := hf i y
    rw [s.van]

lemma isIso_fst (hz : IsZero Z) : IsIso f :=
  isIso_of_probe s.inj fun _ _ => s.fill (probe_zero hz _)

lemma isIso_snd (hx : IsZero X) : IsIso g := by
  refine isIso_of_probe ?_ s.surj
  rw [pmono_iff]
  intro i y e
  obtain ⟨x, rfl⟩ := s.fill e
  rw [probe_zero hx x, map_zero]

lemma adMono : AdMono f := ⟨_, _, s⟩
lemma adEpi : AdEpi g := ⟨_, _, s⟩

end SES

lemma SES.mk' {f : X ⟶ Y} {g : Y ⟶ Z} (inj : Pmono f) (surj : Pepi g)
    (zero : f ≫ g = 0)
    (ex : ∀ i y, pmap i g y = 0 → ∃ x, pmap i f x = y) : SES f g :=
  ⟨inj, surj, fun i y => ⟨ex i y, by
    rintro ⟨x, rfl⟩; rw [← pmap_comp, zero, pmap_zero]⟩⟩

lemma SES.of_zero_left (h : IsZero X) (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso g] :
    SES f g :=
  .mk' (.of_isZero h f) (.of_iso g) (h.eq_of_src ..) fun i y e =>
    ⟨0, by rw [map_zero, (Pmono.of_iso g).zero i y e]⟩

lemma SES.of_zero_right (h : IsZero Z) (f : X ⟶ Y) [IsIso f] (g : Y ⟶ Z) :
    SES f g :=
  .mk' (.of_iso f) (.of_isZero h g) (h.eq_of_tgt ..) fun i y _ => Pepi.of_iso f i y

lemma AdMono.inj {f : X ⟶ Y} (h : AdMono f) : Pmono f := by
  obtain ⟨_, _, s⟩ := h; exact s.inj

lemma AdEpi.surj {f : X ⟶ Y} (h : AdEpi f) : Pepi f := by
  obtain ⟨_, _, s⟩ := h; exact s.surj

lemma AdMono.comp [IsExact C] {f : X ⟶ Y} {g : Y ⟶ Z} (hf : AdMono f) (hg : AdMono g) :
    AdMono (f ≫ g) := IsExact.comp_mono hf hg

lemma AdEpi.comp [IsExact C] {f : X ⟶ Y} {g : Y ⟶ Z} (hf : AdEpi f) (hg : AdEpi g) :
    AdEpi (f ≫ g) := IsExact.comp_epi hf hg

lemma AdMono.of_iso [HasZeroObject C] (f : X ⟶ Y) [IsIso f] : AdMono f :=
  (SES.of_zero_right (isZero_zero C) f 0).adMono

lemma AdEpi.of_iso [HasZeroObject C] (f : X ⟶ Y) [IsIso f] : AdEpi f :=
  (SES.of_zero_left (isZero_zero C) 0 f).adEpi

lemma AdMono.of_isZero (h : IsZero X) (f : X ⟶ Y) : AdMono f :=
  (SES.of_zero_left h f (𝟙 _)).adMono

lemma AdEpi.of_isZero (h : IsZero Y) (f : X ⟶ Y) : AdEpi f :=
  (SES.of_zero_right h (𝟙 _) f).adEpi

lemma IsExactFn.id : IsExactFn (𝟭 C) := ⟨inferInstance, fun h => h⟩

variable {E : Type} [SmallCategory E] [Preadditive E] [Probes E]

lemma IsExactFn.comp {F : C ⥤ D} {G : D ⥤ E} (h : IsExactFn F) (h' : IsExactFn G) :
    IsExactFn (F ⋙ G) :=
  ⟨by have := h.add; have := h'.add; infer_instance, fun s => h'.map (h.map s)⟩

lemma AdMono.map {f : X ⟶ Y} (hf : AdMono f) {F : C ⥤ D} (h : IsExactFn F) :
    AdMono (F.map f) := by obtain ⟨_, _, s⟩ := hf; exact (h.map s).adMono

lemma AdEpi.map {f : X ⟶ Y} (hf : AdEpi f) {F : C ⥤ D} (h : IsExactFn F) :
    AdEpi (F.map f) := by obtain ⟨_, _, s⟩ := hf; exact (h.map s).adEpi

section

variable {X' Y' Z' : C} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma pmap_sq {u : X ⟶ Y} {v : Y ⟶ Z} {w : X ⟶ W} {t : W ⟶ Z} (h : u ≫ v = w ≫ t)
    (i : Probes.Index C) (x : pobj i X) :
    pmap i v (pmap i u x) = pmap i t (pmap i w x) := by rw [← pmap_comp, h, pmap_comp]

lemma SES.of_iso (s : SES f g) {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z')
    [IsIso u] [IsIso v] [IsIso w] (l : f ≫ v = u ≫ f') (r : g ≫ w = v ≫ g') :
    SES f' g' := by
  refine .mk' ?_ ?_ ?_ ?_
  · have : inv u ≫ f ≫ v = f' := by rw [l]; simp
    rw [← this]
    exact (Pmono.of_iso _).comp (s.inj.comp (.of_iso _))
  · apply Pepi.right (f := v)
    rw [← r]
    exact s.surj.comp (.of_iso _)
  · rw [← cancel_epi u, ← Category.assoc, ← l, Category.assoc, ← r]
    simp [s.comp_zero_assoc]
  · intro i y e
    obtain ⟨y, rfl⟩ := Pepi.of_iso v i y
    obtain ⟨x, rfl⟩ := s.fill ((Pmono.of_iso w).zero i _ ((pmap_sq r i y).trans e))
    exact ⟨_, (pmap_sq l i x).symm⟩

lemma SES.pre (s : SES f g) (u : X' ⟶ X) [IsIso u] : SES (u ≫ f) g :=
  s.of_iso (inv u) (𝟙 _) (𝟙 _) (by simp) (by simp)

lemma SES.post (s : SES f g) (w : Z ⟶ Z') [IsIso w] : SES f (g ≫ w) :=
  s.of_iso (𝟙 _) (𝟙 _) w (by simp) (by simp)

lemma SES.mid (s : SES f g) (v : Y ⟶ Y') [IsIso v] : SES (f ≫ v) (inv v ≫ g) :=
  s.of_iso (𝟙 _) v (𝟙 _) (by simp) (by simp)

end

lemma IsExactFn.of_iso {F G : C ⥤ D} (h : IsExactFn F) (e : F ≅ G) : IsExactFn G :=
  ⟨by have := h.add; exact CategoryTheory.Functor.additive_of_iso e,
    fun s => (h.map s).of_iso _ _ _ (e.hom.naturality _) (e.hom.naturality _)⟩

lemma BiprodData.ses (b : BiprodData X Y Z) : SES b.inl b.snd := by
  refine .mk' (.of_retraction _ b.inl_fst) (.of_section _ b.inr_snd) b.inl_snd ?_
  intro i z hz
  exact ⟨pmap i b.fst z, by
    have e := congrArg (fun f => pmap i f z) b.total
    simpa [hz] using e⟩

/-- All SES split. -/
def SplitExact (C : Type) [SmallCategory C] [Preadditive C] [Probes C] : Prop :=
  ∀ ⦃X Y Z : C⦄ ⦃f : X ⟶ Y⦄ ⦃g : Y ⟶ Z⦄, SES f g → ∃ r, r ≫ g = 𝟙 Z

lemma SES.split {f : X ⟶ Y} {g : Y ⟶ Z} (s : SES f g)
    (r : Z ⟶ Y) (hr : r ≫ g = 𝟙 Z) :
    ∃ b : BiprodData X Z Y, b.inl = f ∧ b.snd = g ∧ b.inr = r := by
  obtain ⟨p, hp⟩ := s.lift (𝟙 Y - g ≫ r) (by simp [hr])
  have := s.inj.mono
  refine ⟨⟨f, r, p, g, ?_, s.comp_zero, ?_, hr, ?_⟩, rfl, rfl, rfl⟩
  · rw [← cancel_mono f]
    simp [hp, s.comp_zero_assoc]
  · rw [← cancel_mono f]
    simp [hp, reassoc_of% hr]
  · rw [hp, sub_add_cancel]

lemma IsExactFn.of_split (F : C ⥤ D) [F.Additive] (h : SplitExact C) : IsExactFn F := by
  refine ⟨inferInstance, ?_⟩
  intro _ _ _ _ _ s
  obtain ⟨r, hr⟩ := h s
  obtain ⟨b, rfl, rfl, -⟩ := s.split r hr
  exact (b.push F).ses

end OAI.NumberTheory.Transcendence.MixedTate.KTheory
