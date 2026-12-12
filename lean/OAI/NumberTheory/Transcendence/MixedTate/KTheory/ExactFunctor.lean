module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ExactBundled

/-!
# Exact structure on functor categories

Probes are given by evaluations followed by probes.
Consequently all of the diagram lemmas also apply on diagrams
(providing e.g. functorial pullbacks along admissible epis).
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory

variable {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
  {D : Type} [SmallCategory D] [Preadditive D] [Probes D]
  {I J : Type} [SmallCategory I] [SmallCategory J]

instance : Probes (J ⥤ C) where
  Index := J × Probes.Index C
  probe i := (evaluation J C).obj i.1 ⋙ probe i.2
  additive _ := by infer_instance
  faithful h := by ext j; exact probe_ext (fun i => h (j, i))
  lift f g mono range := by
    have m j : Pmono (f.app j) := fun i => mono (j, i)
    choose a h using fun j => (m j).lift (g.app j) (fun i => range (j, i))
    exact ⟨⟨a, fun j k _ => (m k).cancel.mp (by simp [h, reassoc_of% h])⟩, by ext; exact h _⟩
  descend f g epi ker := by
    have e j : Pepi (f.app j) := fun i => epi (j, i)
    choose a h using fun j => (e j).descend (g.app j) (fun i => ker (j, i))
    exact ⟨⟨a, fun j k _ => (e j).cancel.mp (by
      rw [← Category.assoc, ← f.naturality, Category.assoc, h,
        ← Category.assoc (f.app _), h, g.naturality])⟩, by ext; exact h _⟩


section

variable {X Y Z : J ⥤ C}

lemma pmono_app_iff (f : X ⟶ Y) : Pmono f ↔ ∀ j, Pmono (f.app j) :=
  ⟨fun h j i => h (j, i), fun h _ => h _ _⟩

lemma pepi_app_iff (f : X ⟶ Y) : Pepi f ↔ ∀ j, Pepi (f.app j) :=
  ⟨fun h j i => h (j, i), fun h _ => h _ _⟩

lemma ses_app_iff (f : X ⟶ Y) (g : Y ⟶ Z) :
    SES f g ↔ ∀ j, SES (f.app j) (g.app j) :=
  ⟨fun s j => ⟨(pmono_app_iff _).mp s.inj j, (pepi_app_iff _).mp s.surj j,
    fun i => s.exact (j, i)⟩,
   fun s => ⟨fun _ => (s _).inj _, fun _ => (s _).surj _, fun _ => (s _).exact _⟩⟩

lemma SES.app {f : X ⟶ Y} {g : Y ⟶ Z} (s : SES f g) (j : J) :
    SES (f.app j) (g.app j) := (ses_app_iff ..).mp s j

lemma exactSq_app_iff {W : J ⥤ C} (t : X ⟶ Y) (l : X ⟶ Z) (r : Y ⟶ W) (b : Z ⟶ W) :
    ExactSq t l r b ↔ ∀ j, ExactSq (t.app j) (l.app j) (r.app j) (b.app j) :=
  ⟨fun s j => ⟨NatTrans.congr_app s.comm j,
    fun {i} => s.ext (i := (j, i)),
    fun {i} => s.fill (i := (j, i)),
    fun {i} => s.surj (i := (j, i))⟩,
   fun s => ⟨by ext j; exact (s j).comm,
      fun {_} => (s _).ext, fun {_} => (s _).fill, fun {_} => (s _).surj⟩⟩

lemma ExactSq.app {W : J ⥤ C} {t : X ⟶ Y} {l : X ⟶ Z} {r : Y ⟶ W} {b : Z ⟶ W}
    (s : ExactSq t l r b) (j : J) :
    ExactSq (t.app j) (l.app j) (r.app j) (b.app j) := (exactSq_app_iff ..).mp s j

end

lemma IsExactFn.eval (j : J) : IsExactFn ((evaluation J C).obj j) :=
  ⟨inferInstance, fun s => s.app j⟩

lemma isExactFn_eval_iff (F : D ⥤ J ⥤ C) :
    IsExactFn F ↔ ∀ j, IsExactFn (F ⋙ (evaluation J C).obj j) :=
  ⟨fun h j => h.comp (.eval j), fun h =>
    ⟨⟨by intros; ext j; exact (h j).add.map_add⟩,
      fun s => (ses_app_iff ..).mpr (fun j => (h j).map s)⟩⟩

open CategoryTheory.Functor (whiskeringLeft whiskeringRight)

lemma IsExactFn.before (F : I ⥤ J) : IsExactFn ((whiskeringLeft I J C).obj F) :=
  (isExactFn_eval_iff _).mpr fun i => IsExactFn.eval (F.obj i)

lemma IsExactFn.after {F : C ⥤ D} (h : IsExactFn F) :
    IsExactFn ((whiskeringRight J C D).obj F) :=
  (isExactFn_eval_iff _).mpr fun j => (IsExactFn.eval j).comp h

lemma IsExactFn.const : IsExactFn (Functor.const J : C ⥤ J ⥤ C) :=
  (isExactFn_eval_iff _).mpr fun _ => IsExactFn.id

/-! ## Pointwise sub/quotient data -/

structure StableSub (X : J ⥤ C) {Y : J → C} (i : ∀ j, Y j ⟶ X.obj j) : Prop where
  inj : ∀ j, Pmono (i j)
  stable {a b : J} (f : a ⟶ b) : ∃ g, g ≫ i b = i a ≫ X.map f

structure StableQuot (X : J ⥤ C) {Y : J → C} (q : ∀ j, X.obj j ⟶ Y j) : Prop where
  surj : ∀ j, Pepi (q j)
  stable {a b : J} (f : a ⟶ b) : ∃ g, q a ≫ g = X.map f ≫ q b

namespace StableSub

variable {X : J ⥤ C} {Y : J → C} {i : ∀ j, Y j ⟶ X.obj j} (s : StableSub X i)

def map {a b : J} (f : a ⟶ b) : Y a ⟶ Y b :=
  (s.stable f).choose

@[reassoc] lemma map_i {a b : J} (f : a ⟶ b) :
    s.map f ≫ i b = i a ≫ X.map f :=
  (s.stable f).choose_spec

def diagram : J ⥤ C where
  obj := Y
  map := s.map
  map_id _ := (s.inj _).cancel.mp (by simp [map_i])
  map_comp _ _ := (s.inj _).cancel.mp (by simp [map_i, map_i_assoc])

def inc : s.diagram ⟶ X :=
  ⟨i, fun _ _ => s.map_i⟩

lemma pmono : Pmono s.inc := (pmono_app_iff _).mpr s.inj

lemma of_kernel {Z : J ⥤ C} (q : X ⟶ Z)
    (h : ∀ j, SES (i j) (q.app j)) : StableSub X i where
  inj j := (h j).inj
  stable f := (h _).lift _ (by simp [(h _).comp_zero_assoc])

lemma of_image {Z : J ⥤ C} (f : Z ⟶ X)
    (p : ∀ j, Z.obj j ⟶ Y j)
    (hp : ∀ j, Pepi (p j)) (hi : ∀ j, Pmono (i j))
    (e : ∀ j, p j ≫ i j = f.app j) : StableSub X i where
  inj := hi
  stable {a b} g := by
    obtain ⟨_, -, w⟩ := (hp a).orth (hi b) (a := Z.map g ≫ p b)
      (b := i a ≫ X.map g) (by simp [e, reassoc_of% e])
    exact ⟨_, w⟩

def lift {Z : J ⥤ C} (f : Z ⟶ X)
    (p : ∀ j, Z.obj j ⟶ Y j)
    (e : ∀ j, p j ≫ i j = f.app j) : Z ⟶ s.diagram where
  app := p
  naturality _ _ _ := (s.inj _).cancel.mp (by simp [diagram, map_i, e, reassoc_of% e])

end StableSub

namespace StableQuot

variable {X : J ⥤ C} {Y : J → C} {q : ∀ j, X.obj j ⟶ Y j} (s : StableQuot X q)

def map {a b : J} (f : a ⟶ b) : Y a ⟶ Y b :=
  (s.stable f).choose

@[reassoc] lemma q_map {a b : J} (f : a ⟶ b) :
    q a ≫ s.map f = X.map f ≫ q b :=
  (s.stable f).choose_spec

def diagram : J ⥤ C where
  obj := Y
  map := s.map
  map_id _ := (s.surj _).cancel.mp (by simp [q_map])
  map_comp _ _ := (s.surj _).cancel.mp (by simp [q_map, q_map_assoc])

def proj : X ⟶ s.diagram :=
  ⟨q, fun _ _ f => (s.q_map f).symm⟩

lemma pepi : Pepi s.proj := (pepi_app_iff _).mpr s.surj

lemma of_cokernel {Z : J ⥤ C} (i : Z ⟶ X)
    (h : ∀ j, SES (i.app j) (q j)) : StableQuot X q where
  surj j := (h j).surj
  stable f := (h _).fillRight (h _) (i.naturality f).symm

end StableQuot

/-! ## Exactness -/

section
variable {X Y : J ⥤ C}

lemma adMono_app_iff (i : X ⟶ Y) : AdMono i ↔ ∀ j, AdMono (i.app j) := by
  refine ⟨fun h j => h.map (.eval j), fun h => ?_⟩
  choose Z q s using h
  exact ⟨_, (StableQuot.of_cokernel i s).proj, (ses_app_iff ..).mpr s⟩

lemma adEpi_app_iff (q : X ⟶ Y) : AdEpi q ↔ ∀ j, AdEpi (q.app j) := by
  refine ⟨fun h j => h.map (.eval j), fun h => ?_⟩
  choose Z i s using h
  exact ⟨_, (StableSub.of_kernel q s).inc, (ses_app_iff ..).mpr s⟩

lemma AdMono.app {i : X ⟶ Y} (h : AdMono i) (j : J) : AdMono (i.app j) :=
  h.map (.eval j)

lemma AdEpi.app {q : X ⟶ Y} (h : AdEpi q) (j : J) : AdEpi (q.app j) :=
  h.map (.eval j)
end

instance [IsExact C] : IsExact (J ⥤ C) where
  zero := inferInstance
  biprods := ⟨fun X Y => (stdSumData X Y).hasBinaryBiproduct⟩
  comp_mono h k := (adMono_app_iff _).mpr (fun j => (h.app j).comp (k.app j))
  comp_epi h k := (adEpi_app_iff _).mpr (fun j => (h.app j).comp (k.app j))

instance [HasAllImages C] : HasAllImages (J ⥤ C) where
  factor f := by
    choose I p i hp hi e using fun j => HasAllImages.factor (f.app j)
    have s := StableSub.of_image f p (fun j => (hp j).surj) (fun j => (hi j).inj) e
    exact ⟨_, s.lift f p e, s.inc, (adEpi_app_iff _).mpr hp, (adMono_app_iff _).mpr hi,
      by ext j; exact e j⟩

/-! ## SES of functors -/

/-- If the source has biproducts, preservation of SES implies additivity. -/
lemma IsExactFn.mk_of_map [HasBinaryBiproducts C] (F : C ⥤ D)
    (h : ∀ ⦃X Y Z : C⦄ ⦃i : X ⟶ Y⦄ ⦃q : Y ⟶ Z⦄,
      SES i q → SES (F.map i) (F.map q)) : IsExactFn F where
  map s := h s
  add := by
    constructor
    intro X Y f g
    let b := BiprodData.std Y Y
    have s := h b.ses
    let a := b.lift f g
    have u : F.map a = F.map f ≫ F.map b.inl + F.map g ≫ F.map b.inr := by
      let e := F.map a - F.map g ≫ F.map b.inr
      obtain ⟨z, hz⟩ := s.lift e (by simp only [e, Preadditive.sub_comp, ← F.map_comp]; simp [a])
      have zero : F.map b.inr ≫ F.map b.fst = 0 := (h b.swap.ses).comp_zero
      have zz : z = F.map f := by
        calc
          z = z ≫ F.map b.inl ≫ F.map b.fst := by simp [← F.map_comp]
          _ = F.map a ≫ F.map b.fst := by rw [← Category.assoc, hz]; simp [e, zero]
          _ = _ := by simp [← F.map_comp, a]
      exact (sub_eq_iff_eq_add.mp (by rw [← zz]; exact hz.symm))
    let d := b.desc (𝟙 Y) (𝟙 Y)
    have : a ≫ d = f + g := by simp [a, d]
    rw [← this, F.map_comp, u]
    simp only [Preadditive.add_comp, ← F.map_comp]
    simp [d]

namespace SES

variable {F G H : C ⥤ D} {u : F ⟶ G} {v : G ⟶ H} (s : SES u v)
include s

lemma exactLeft (hG : IsExactFn G) (hH : IsExactFn H) : IsExactFn F where
  add := by
    have := hG.add
    constructor
    intro x y i j
    exact (s.app y).inj.cancel.mp (by simp)
  map t := (s.app _).nineLeft (s.app _) (s.app _)
    (u.naturality _).symm (v.naturality _).symm
    (u.naturality _).symm (v.naturality _).symm (hG.map t) (hH.map t)

lemma exactRight (hF : IsExactFn F) (hG : IsExactFn G) : IsExactFn H where
  add := by
    have := hG.add
    constructor
    intro x y i j
    exact (s.app x).surj.cancel.mp (by
      rw [Preadditive.comp_add, ← v.naturality, ← v.naturality, ← v.naturality]
      rw [G.map_add, Preadditive.add_comp])
  map t := (s.app _).nineRight (s.app _) (s.app _)
    (u.naturality _).symm (v.naturality _).symm
    (u.naturality _).symm (v.naturality _).symm (hF.map t) (hG.map t)

lemma exactMid [HasBinaryBiproducts C] (hF : IsExactFn F) (hH : IsExactFn H) :
    IsExactFn G := by
  refine .mk_of_map _ ?_
  intro x y z _ _ t
  refine (s.app _).nineMid (s.app _) (s.app _)
    (u.naturality _).symm (v.naturality _).symm
    (u.naturality _).symm (v.naturality _).symm (hF.map t) (hH.map t) ?_
  rw [← G.map_comp, t.comp_zero]
  have := hF.add
  have := hH.add
  obtain ⟨a, e⟩ := (s.app y).lift (G.map (0 : x ⟶ y)) (by simp)
  rw [show (0 : x ⟶ z) = (0 : x ⟶ y) ≫ 0 by simp, G.map_comp, ← e, Category.assoc,
    ← u.naturality]
  simp
end SES

end OAI.NumberTheory.Transcendence.MixedTate.KTheory
