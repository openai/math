module

public import OAI.NumberTheory.Transcendence.Geo.Point.SFT

/-! # Product and base change for SFT schemes

Main objects and elementary API:

* `base S`: terminal; `prod A B`: product with `fst`, `snd`
* `Cart u A B`: cartesian arrow with respect to a morphism of bases `u`
* `baseChange` with chosen cartesian arrow `cart`
* `post`: change of base by postcomposing

We provide projected-product and cartesian-square calculations separately
from their pointwise counterparts (in further modules). In particular,
calculations without points may be done mainly with `simp` and the various
`ext` lemmas here.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.SFT

universe u
variable {S T U V : Scheme.{u}} {A B C D E : SFT S}

/-! ## Terminal -/

abbrev base (S : Scheme.{u}) : SFT S := ⟨S, 𝟙 S⟩

def toBase (A : SFT S) : A ⟶ base S := ⟨A.π, Category.comp_id _⟩
@[simp] lemma toBase_hom : A.toBase.hom = A.π := rfl

lemma hom_base (f : A ⟶ base S) : f = A.toBase :=
  Hom.ext <| (Category.comp_id _).symm.trans f.over

instance : Subsingleton (A ⟶ base S) := ⟨fun f g => (hom_base f).trans (hom_base g).symm⟩

def isTerminal (S : Scheme.{u}) : IsTerminal (base S) :=
  .ofUniqueHom toBase (fun _ => hom_base)

/-! ## Product -/

def prod (A B : SFT S) : SFT S :=
  ⟨pullback A.π B.π, pullback.fst _ _ ≫ A.π⟩

def fst (A B : SFT S) : A.prod B ⟶ A :=
  ⟨pullback.fst _ _, rfl⟩

def snd (A B : SFT S) : A.prod B ⟶ B :=
  ⟨pullback.snd _ _, pullback.condition.symm⟩

theorem prod_pb (A B : SFT S) : IsPullback (fst A B).hom (snd A B).hom A.π B.π :=
  IsPullback.of_hasPullback A.π B.π

theorem prod_ext {f g : A ⟶ B.prod C} (h₁ : f ≫ fst _ _ = g ≫ fst _ _)
    (h₂ : f ≫ snd _ _ = g ≫ snd _ _) : f = g :=
  Hom.ext <| (prod_pb B C).hom_ext (congrArg Hom.hom h₁) (congrArg Hom.hom h₂)

def pair (f : A ⟶ B) (g : A ⟶ C) : A ⟶ B.prod C where
  hom := (prod_pb B C).lift f.hom g.hom (by rw [f.over, g.over])
  over := by rw [← (fst B C).over, (prod_pb B C).lift_fst_assoc, f.over]

@[reassoc (attr := simp)] theorem pair_fst (f : A ⟶ B) (g : A ⟶ C) :
    pair f g ≫ fst _ _ = f :=
  Hom.ext <| (prod_pb B C).lift_fst _ _ _

@[reassoc (attr := simp)] theorem pair_snd (f : A ⟶ B) (g : A ⟶ C) :
    pair f g ≫ snd _ _ = g :=
  Hom.ext <| (prod_pb B C).lift_snd _ _ _

@[simp] theorem pair_fst_snd (A B : SFT S) : pair (fst A B) (snd A B) = 𝟙 _ := by
  apply prod_ext <;> simp

theorem comp_pair (f : A ⟶ B) (g : B ⟶ C) (h : B ⟶ D) :
    f ≫ pair g h = pair (f ≫ g) (f ≫ h) := by
  apply prod_ext <;> simp

def prodIsLimit (A B : SFT S) :
    IsLimit (BinaryFan.mk (fst A B) (snd A B)) :=
  BinaryFan.IsLimit.mk _ pair pair_fst pair_snd
    (fun _ _ _ h k => prod_ext (h.trans (pair_fst _ _).symm) (k.trans (pair_snd _ _).symm))

def prodMap (f : A ⟶ B) (g : C ⟶ D) : A.prod C ⟶ B.prod D :=
  pair (fst _ _ ≫ f) (snd _ _ ≫ g)

@[reassoc (attr := simp)] theorem prodMap_fst (f : A ⟶ B) (g : C ⟶ D) :
    prodMap f g ≫ fst _ _ = fst _ _ ≫ f := pair_fst _ _

@[reassoc (attr := simp)] theorem prodMap_snd (f : A ⟶ B) (g : C ⟶ D) :
    prodMap f g ≫ snd _ _ = snd _ _ ≫ g := pair_snd _ _

@[simp] theorem prodMap_id (A B : SFT S) : prodMap (𝟙 A) (𝟙 B) = 𝟙 _ := by
  apply prod_ext <;> simp

theorem prodMap_comp {F : SFT S} (f : A ⟶ B) (f' : B ⟶ C)
    (g : D ⟶ E) (g' : E ⟶ F) :
    prodMap (f ≫ f') (g ≫ g') = prodMap f g ≫ prodMap f' g' := by
  apply prod_ext <;> simp

def prodFunctor (S : Scheme.{u}) : SFT S × SFT S ⥤ SFT S where
  obj A := A.1.prod A.2
  map f := prodMap f.1 f.2
  map_id _ := prodMap_id _ _
  map_comp _ _ := prodMap_comp _ _ _ _

@[simp] lemma prodFunctor_obj (A : SFT S × SFT S) :
    (prodFunctor S).obj A = A.1.prod A.2 := rfl

@[simp] lemma prodFunctor_map {A B : SFT S × SFT S} (f : A ⟶ B) :
    (prodFunctor S).map f = prodMap f.1 f.2 := rfl

@[simps hom inv] def prodIso (e : A ≅ B) (d : C ≅ D) : A.prod C ≅ B.prod D where
  hom := prodMap e.hom d.hom
  inv := prodMap e.inv d.inv
  hom_inv_id := by rw [← prodMap_comp, e.hom_inv_id, d.hom_inv_id, prodMap_id]
  inv_hom_id := by rw [← prodMap_comp, e.inv_hom_id, d.inv_hom_id, prodMap_id]

instance (f : A ⟶ B) (g : C ⟶ D) [IsIso f] [IsIso g] : IsIso (prodMap f g) :=
  (prodIso (asIso f) (asIso g)).isIso_hom

/-! ## Cartesian arrows -/

@[ext] structure Cart (u : S ⟶ T) (A : SFT S) (B : SFT T) where
  hom : A.X ⟶ B.X
  pb : IsPullback hom A.π B.π u

variable {A' B' C' : SFT T} {u : S ⟶ T}

namespace Cart

@[reassoc (attr := simp)] lemma over (a : Cart u A A') :
    a.hom ≫ A'.π = A.π ≫ u := a.pb.w

/-- Two maps are compatible with base change. -/
def Comm (a : Cart u A A') (b : Cart u B B') (f : A ⟶ B) (g : A' ⟶ B') : Prop :=
  f.hom ≫ b.hom = a.hom ≫ g.hom

variable {a : Cart u A A'} {b : Cart u B B'} {c : Cart u C C'}
  {f : A ⟶ B} {g : A' ⟶ B'}

@[reassoc] lemma Comm.eq (h : a.Comm b f g) : f.hom ≫ b.hom = a.hom ≫ g.hom := h

lemma comm_id (a : Cart u A A') : a.Comm a (𝟙 _) (𝟙 _) := by simp [Comm]

lemma Comm.comp {f' : B ⟶ C} {g' : B' ⟶ C'} (h : a.Comm b f g) (h' : b.Comm c f' g') :
    a.Comm c (f ≫ f') (g ≫ g') := by simp [Comm, h'.eq, h.eq_assoc]

lemma Comm.pb (h : a.Comm b f g) : IsPullback a.hom f.hom g.hom b.hom :=
  .of_bot (by simpa only [f.over, g.over] using a.pb) h.eq.symm b.pb

lemma hom_ext (b : Cart u B B') {f₁ f₂ : A ⟶ B}
    (h : f₁.hom ≫ b.hom = f₂.hom ≫ b.hom) : f₁ = f₂ :=
  Hom.ext <| b.pb.hom_ext h (f₁.over.trans f₂.over.symm)

lemma Comm.unique {f₁ : A ⟶ B} (h : a.Comm b f g) (k : a.Comm b f₁ g) : f = f₁ :=
  b.hom_ext (h.eq.trans k.eq.symm)

def liftMap (a : Cart u A A') (b : Cart u B B') (g : A' ⟶ B') : A ⟶ B where
  hom := b.pb.lift (a.hom ≫ g.hom) A.π (by simp)
  over := b.pb.lift_snd _ _ _

lemma comm_liftMap (a : Cart u A A') (b : Cart u B B') (g : A' ⟶ B') :
    a.Comm b (a.liftMap b g) g :=
  b.pb.lift_fst _ _ _

@[reassoc (attr := simp)] lemma liftMap_hom (a : Cart u A A') (b : Cart u B B') (g : A' ⟶ B') :
    (a.liftMap b g).hom ≫ b.hom = a.hom ≫ g.hom :=
  (a.comm_liftMap b g).eq

lemma Comm.liftMap_eq (h : a.Comm b f g) : a.liftMap b g = f :=
  (a.comm_liftMap b g).unique h

@[simp] lemma liftMap_id (a : Cart u A A') :
    a.liftMap a (𝟙 _) = 𝟙 _ := a.comm_id.liftMap_eq

@[reassoc] lemma liftMap_comp (a : Cart u A A') (b : Cart u B B') (c : Cart u C C')
    (g : A' ⟶ B') (h : B' ⟶ C') :
    a.liftMap b g ≫ b.liftMap c h = a.liftMap c (g ≫ h) :=
  ((a.comm_liftMap b g).comp (b.comm_liftMap c h)).liftMap_eq.symm

def liftIso (a : Cart u A A') (b : Cart u B B') (e : A' ≅ B') : A ≅ B where
  hom := a.liftMap b e.hom
  inv := b.liftMap a e.inv
  hom_inv_id := by rw [liftMap_comp, e.hom_inv_id, liftMap_id]
  inv_hom_id := by rw [liftMap_comp, e.inv_hom_id, liftMap_id]

instance (a : Cart u A A') (b : Cart u B B') (g : A' ⟶ B') [IsIso g] :
    IsIso (a.liftMap b g) :=
  (a.liftIso b (asIso g)).isIso_hom

def iso (a : Cart u A A') (b : Cart u B A') : A ≅ B :=
  a.liftIso b (Iso.refl _)

lemma comm_iso (a : Cart u A A') (b : Cart u B A') :
    a.Comm b (a.iso b).hom (𝟙 _) := a.comm_liftMap b _

@[reassoc (attr := simp)] lemma iso_hom (a : Cart u A A') (b : Cart u B A') :
    (a.iso b).hom.hom ≫ b.hom = a.hom := by rw [(a.comm_iso b).eq, id_hom, Category.comp_id]

@[reassoc (attr := simp)] lemma iso_inv (a : Cart u A A') (b : Cart u B A') :
    (a.iso b).inv.hom ≫ a.hom = b.hom := b.iso_hom a

variable {v : T ⟶ U} {A'' B'' : SFT U}

def id (A : SFT S) : Cart (𝟙 S) A A := ⟨𝟙 _, .id_horiz _⟩

@[simp] lemma id_hom : (id A).hom = 𝟙 _ := rfl

def ofIso (e : A ≅ B) : Cart (𝟙 S) A B :=
  ⟨e.hom.hom, .of_horiz_isIso ⟨by rw [e.hom.over, Category.comp_id]⟩⟩

instance (a : Cart u A A') [IsIso u] : IsIso a.hom :=
  a.pb.isIso_fst_of_isIso

def comp (a : Cart u A A') (a' : Cart v A' A'') : Cart (u ≫ v) A A'' :=
  ⟨a.hom ≫ a'.hom, a.pb.paste_horiz a'.pb⟩

@[simp] lemma comp_hom (a : Cart u A A') (a' : Cart v A' A'') :
    (a.comp a').hom = a.hom ≫ a'.hom := rfl

lemma comm_refl (f : A ⟶ B) : (id A).Comm (id B) f f := by simp [Comm]

lemma Comm.trans {a' : Cart v A' A''} {b' : Cart v B' B''} {g' : A'' ⟶ B''}
    (h : a.Comm b f g) (k : a'.Comm b' g g') :
    (a.comp a').Comm (b.comp b') f g' := by simp [Comm, h.eq_assoc, k.eq]

def cast (a : Cart u A A') {u' : S ⟶ T} (e : u = u') : Cart u' A A' :=
  ⟨a.hom, e ▸ a.pb⟩

@[simp] lemma cast_hom (a : Cart u A A') {u' : S ⟶ T} (e : u = u') :
    (a.cast e).hom = a.hom := rfl

lemma Comm.cast (h : a.Comm b f g) {u' : S ⟶ T} (e : u = u') :
    (a.cast e).Comm (b.cast e) f g := h

end Cart

/-! ## Base change -/

def baseChange (A : SFT T) (u : S ⟶ T) : SFT S :=
  ⟨pullback A.π u, pullback.snd A.π u⟩

def cart (A : SFT T) (u : S ⟶ T) : Cart u (A.baseChange u) A :=
  ⟨pullback.fst A.π u, .of_hasPullback A.π u⟩

def Hom.baseChange (f : A' ⟶ B') (u : S ⟶ T) : A'.baseChange u ⟶ B'.baseChange u :=
  (A'.cart u).liftMap (B'.cart u) f

lemma comm_baseChange (f : A' ⟶ B') (u : S ⟶ T) :
    (A'.cart u).Comm (B'.cart u) (f.baseChange u) f :=
  (A'.cart u).comm_liftMap (B'.cart u) f

@[reassoc (attr := simp)] lemma baseChange_cart (f : A' ⟶ B') (u : S ⟶ T) :
    (f.baseChange u).hom ≫ (B'.cart u).hom = (A'.cart u).hom ≫ f.hom :=
  (comm_baseChange f u).eq

@[simp] lemma baseChange_id :
    Hom.baseChange (𝟙 A') u = 𝟙 _ :=
  (A'.cart u).liftMap_id

@[simp] lemma baseChange_comp (f : A' ⟶ B') (g : B' ⟶ C') (u : S ⟶ T) :
    (f ≫ g).baseChange u = f.baseChange u ≫ g.baseChange u :=
  ((A'.cart u).liftMap_comp (B'.cart u) (C'.cart u) f g).symm

@[simps obj map] def baseChangeFunctor (u : S ⟶ T) : SFT T ⥤ SFT S where
  obj A := A.baseChange u
  map f := f.baseChange u
  map_id _ := baseChange_id
  map_comp _ _ := baseChange_comp _ _ u

instance (f : A' ⟶ B') (u : S ⟶ T) [IsIso f] : IsIso (f.baseChange u) :=
  inferInstanceAs (IsIso ((baseChangeFunctor u).map f))

/-! ## Postcomposition -/

abbrev post (A : SFT S) (u : S ⟶ T) [IsSFT u] : SFT T :=
  ⟨A.X, A.π ≫ u⟩

def Hom.post (f : A ⟶ B) (u : S ⟶ T) [IsSFT u] : A.post u ⟶ B.post u :=
  ⟨f.hom, f.over_assoc u⟩

@[simp] lemma post_X (u : S ⟶ T) [IsSFT u] : (A.post u).X = A.X := rfl
@[simp] lemma post_π (u : S ⟶ T) [IsSFT u] : (A.post u).π = A.π ≫ u := rfl
@[simp] lemma post_hom (f : A ⟶ B) (u : S ⟶ T) [IsSFT u] :
    (f.post u).hom = f.hom := rfl

@[simp] lemma post_id (u : S ⟶ T) [IsSFT u] : Hom.post (𝟙 A) u = 𝟙 _ := rfl
@[simp] lemma post_comp (f : A ⟶ B) (g : B ⟶ C) (u : S ⟶ T) [IsSFT u] :
    (f ≫ g).post u = f.post u ≫ g.post u := rfl

@[simps obj map] def postFunctor (u : S ⟶ T) [IsSFT u] : SFT S ⥤ SFT T where
  obj A := A.post u
  map f := f.post u
  map_id _ := rfl
  map_comp _ _ := rfl

instance (f : A ⟶ B) (u : S ⟶ T) [IsSFT u] [IsIso f] : IsIso (f.post u) :=
  inferInstanceAs (IsIso ((postFunctor u).map f))

/-! ## Products and base change -/

namespace Cart

def base (u : S ⟶ T) : Cart u (SFT.base S) (SFT.base T) :=
  ⟨u, .id_vert u⟩

@[simp] lemma base_hom : (base u).hom = u := rfl

lemma comm_toBase (a : Cart u A A') : a.Comm (base u) A.toBase A'.toBase :=
  a.over.symm

variable (a : Cart u A A') (b : Cart u B B')

def prodHom : (A.prod B).X ⟶ (A'.prod B').X :=
  (prod_pb A' B').lift ((fst A B).hom ≫ a.hom) ((snd A B).hom ≫ b.hom) (by simp)

lemma prodHom_fst :
    a.prodHom b ≫ (fst _ _).hom = (fst _ _).hom ≫ a.hom :=
  (prod_pb A' B').lift_fst _ _ _

lemma prodHom_snd :
    a.prodHom b ≫ (snd _ _).hom = (snd _ _).hom ≫ b.hom :=
  (prod_pb A' B').lift_snd _ _ _

lemma prodHom_pb_fst :
    IsPullback (a.prodHom b) (fst _ _).hom (fst _ _).hom a.hom := by
  refine IsPullback.of_right ?_ (a.prodHom_fst b) (prod_pb A' B').flip
  rw [prodHom_snd, a.over]
  exact (prod_pb A B).flip.paste_horiz b.pb

def prod : Cart u (A.prod B) (A'.prod B') where
  hom := a.prodHom b
  pb := by
    rw [← (fst A B).over, ← (fst A' B').over]
    exact (a.prodHom_pb_fst b).paste_vert a.pb

lemma comm_fst : (a.prod b).Comm a (fst _ _) (fst _ _) := (a.prodHom_fst b).symm
lemma comm_snd : (a.prod b).Comm b (snd _ _) (snd _ _) := (a.prodHom_snd b).symm

@[reassoc (attr := simp)] lemma prod_fst :
    (a.prod b).hom ≫ (fst _ _).hom = (fst _ _).hom ≫ a.hom := a.prodHom_fst b

@[reassoc (attr := simp)] lemma prod_snd :
    (a.prod b).hom ≫ (snd _ _).hom = (snd _ _).hom ≫ b.hom := a.prodHom_snd b

end Cart

@[reassoc (attr := simp)] lemma pair_fst_hom (f : A ⟶ B) (g : A ⟶ C) :
    (pair f g).hom ≫ (fst _ _).hom = f.hom := by rw [← comp_hom, pair_fst]

@[reassoc (attr := simp)] lemma pair_snd_hom (f : A ⟶ B) (g : A ⟶ C) :
    (pair f g).hom ≫ (snd _ _).hom = g.hom := by rw [← comp_hom, pair_snd]

@[reassoc (attr := simp)] lemma prodMap_fst_hom (f : A ⟶ B) (g : C ⟶ D) :
    (prodMap f g).hom ≫ (fst _ _).hom = (fst _ _).hom ≫ f.hom := by
  rw [← comp_hom, prodMap_fst, comp_hom]

@[reassoc (attr := simp)] lemma prodMap_snd_hom (f : A ⟶ B) (g : C ⟶ D) :
    (prodMap f g).hom ≫ (snd _ _).hom = (snd _ _).hom ≫ g.hom := by
  rw [← comp_hom, prodMap_snd, comp_hom]

variable {D' : SFT T} {a : Cart u A A'} {b : Cart u B B'} {c : Cart u C C'} {d : Cart u D D'}

lemma Cart.Comm.pair {f : A ⟶ B} {f' : A' ⟶ B'} {g : A ⟶ C} {g' : A' ⟶ C'}
    (h : a.Comm b f f') (k : a.Comm c g g') :
    a.Comm (b.prod c) (pair f g) (pair f' g') := by
  apply (prod_pb B' C').hom_ext
  · simp [h.eq]
  · simp [k.eq]

lemma Cart.Comm.prodMap {f : A ⟶ B} {f' : A' ⟶ B'} {g : C ⟶ D} {g' : C' ⟶ D'}
    (h : a.Comm b f f') (k : c.Comm d g g') :
    (a.prod c).Comm (b.prod d) (prodMap f g) (prodMap f' g') :=
  ((a.comm_fst c).comp h).pair ((a.comm_snd c).comp k)

/-! ## Coherence isomorphisms -/

lemma Cart.comm_iso_inv (a : Cart u A A') (b : Cart u B A') :
    b.Comm a (a.iso b).inv (𝟙 _) := b.comm_iso a

namespace Cart

lemma Comm.iso_natural {c : Cart u C A'} {d : Cart u D B'}
    {f : A ⟶ B} {g : C ⟶ D} {f' : A' ⟶ B'}
    (h : a.Comm b f f') (k : c.Comm d g f') :
    f ≫ (b.iso d).hom = (a.iso c).hom ≫ g := by
  apply d.hom_ext
  simp [h.eq, k.eq]

lemma Comm.inv {f : A ≅ B} {f' : A' ≅ B'} (h : a.Comm b f.hom f'.hom) :
    b.Comm a f.inv f'.inv := by
  unfold Comm
  calc
    _ = f.inv.hom ≫ a.hom ≫ f'.hom.hom ≫ f'.inv.hom := by simp
    _ = _ := by rw [← h.eq_assoc]; simp

end Cart

def baseChangeBaseIso (u : S ⟶ T) : (base T).baseChange u ≅ base S :=
  ((base T).cart u).iso (Cart.base u)

def baseChangeProdIso (A B : SFT T) (u : S ⟶ T) :
    (A.prod B).baseChange u ≅ (A.baseChange u).prod (B.baseChange u) :=
  ((A.prod B).cart u).iso ((A.cart u).prod (B.cart u))

@[reassoc (attr := simp)] lemma baseChangeProdIso_hom_fst (A B : SFT T) (u : S ⟶ T) :
    (baseChangeProdIso A B u).hom ≫ fst _ _ = (fst A B).baseChange u := by
  have h := (((A.prod B).cart u).comm_iso _).comp ((A.cart u).comm_fst (B.cart u))
  rw [Category.id_comp] at h
  exact h.unique (comm_baseChange _ _)

@[reassoc (attr := simp)] lemma baseChangeProdIso_hom_snd (A B : SFT T) (u : S ⟶ T) :
    (baseChangeProdIso A B u).hom ≫ snd _ _ = (snd A B).baseChange u := by
  have h := (((A.prod B).cart u).comm_iso _).comp ((A.cart u).comm_snd (B.cart u))
  rw [Category.id_comp] at h
  exact h.unique (comm_baseChange _ _)

@[reassoc (attr := simp)] lemma baseChangeProdIso_inv_fst (A B : SFT T) (u : S ⟶ T) :
    (baseChangeProdIso A B u).inv ≫ (fst A B).baseChange u = fst _ _ := by
  rw [← baseChangeProdIso_hom_fst, Iso.inv_hom_id_assoc]

@[reassoc (attr := simp)] lemma baseChangeProdIso_inv_snd (A B : SFT T) (u : S ⟶ T) :
    (baseChangeProdIso A B u).inv ≫ (snd A B).baseChange u = snd _ _ := by
  rw [← baseChangeProdIso_hom_snd, Iso.inv_hom_id_assoc]

lemma baseChangeProdIso_naturality (f : A' ⟶ B') (g : C' ⟶ D') (u : S ⟶ T) :
    (prodMap f g).baseChange u ≫ (baseChangeProdIso _ _ _).hom =
    (baseChangeProdIso _ _ _).hom ≫ prodMap (f.baseChange u) (g.baseChange u) :=
  (comm_baseChange _ _).iso_natural ((comm_baseChange _ _).prodMap (comm_baseChange _ _))

def baseChangeIdIso (A : SFT S) : A.baseChange (𝟙 S) ≅ A :=
  (A.cart (𝟙 S)).iso (Cart.id A)

@[reassoc] lemma baseChangeIdIso_naturality (f : A ⟶ B) :
    f.baseChange (𝟙 S) ≫ B.baseChangeIdIso.hom = A.baseChangeIdIso.hom ≫ f :=
  (comm_baseChange f _).iso_natural (Cart.comm_refl f)

@[simp] lemma baseChangeIdIso_hom (A : SFT S) :
    A.baseChangeIdIso.hom.hom = (A.cart (𝟙 S)).hom := by
  simpa [baseChangeIdIso] using (A.cart (𝟙 S)).iso_hom (Cart.id A)

def baseChangeCompIso (A : SFT U) (u : S ⟶ T) (v : T ⟶ U)
    (w : S ⟶ U) (e : u ≫ v = w) :
    (A.baseChange v).baseChange u ≅ A.baseChange w :=
  ((((A.baseChange v).cart u).comp (A.cart v)).cast e).iso (A.cart w)

variable {G H : SFT U} (u : S ⟶ T) (v : T ⟶ U) (w : S ⟶ U)

@[reassoc] lemma baseChangeCompIso_naturality (e : u ≫ v = w) (f : G ⟶ H) :
    (f.baseChange v).baseChange u ≫ (H.baseChangeCompIso u v w e).hom =
    (G.baseChangeCompIso u v w e).hom ≫ f.baseChange w :=
  (((comm_baseChange _ u).trans (comm_baseChange f v)).cast e).iso_natural
    (comm_baseChange f w)

@[reassoc (attr := simp)] lemma baseChangeCompIso_hom (e : u ≫ v = w) :
    (G.baseChangeCompIso u v w e).hom.hom ≫ (G.cart w).hom =
    ((G.baseChange v).cart u).hom ≫ (G.cart v).hom :=
  Cart.iso_hom _ _

@[reassoc (attr := simp)] lemma baseChangeCompIso_inv (e : u ≫ v = w) :
    (G.baseChangeCompIso u v w e).inv.hom ≫ ((G.baseChange v).cart u).hom ≫ (G.cart v).hom =
    (G.cart w).hom :=
  Cart.iso_inv _ _

end AlgebraicGeometry.SFT
