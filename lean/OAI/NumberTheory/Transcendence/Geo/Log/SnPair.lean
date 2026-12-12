module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange
public import OAI.NumberTheory.Transcendence.Deep.Frob.Units

/-!
# Log structure of a good pair

Use the divisorial log structure (functions invertible over the open).
Functorial in arbitrary pair maps, not just those respecting labels.

Warning: this is defined over arbitrary bases but only expected to give
the intended coordinates over e.g. fields. In general the log structure can
be larger than desired and base-change maps needn't be strict.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.SnPair

open LogSch LogFam

variable {S T : Scheme.{0}} {X Y : SnPair S}

@[implicit_reducible]
def family (X : SnPair S) : LogFam (units S) where
  total := divisorial X.bar.X (Set.range X.j.hom)
  π := toUnits _ X.bar.π

@[simp] lemma family_total (X : SnPair S) :
    X.family.total = divisorial X.bar.X (Set.range X.j.hom) := rfl
@[simp] lemma family_π_hom (X : SnPair S) :
    X.family.π.hom = X.bar.π := rfl

lemma family_injective (X : SnPair S) : X.family.log.Injective :=
  divisorial_injective _ _

lemma Hom.mapsTo_range (f : X ⟶ Y) :
    Set.MapsTo f.bar.hom (Set.range X.j.hom) (Set.range Y.j.hom) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, congrArg (fun h => h x) f.comm_hom⟩

def Hom.log (f : X ⟶ Y) : X.family ⟶ Y.family :=
  homMk (divisorialMap f.bar.hom f.mapsTo_range) (toUnits_ext f.bar.over)

@[simp] lemma Hom.log_hom_hom (f : X ⟶ Y) : f.log.hom.hom = f.bar.hom := rfl

@[implicit_reducible]
def log (S : Scheme.{0}) : SnPair S ⥤ LogFam (units S) where
  obj := family
  map := Hom.log
  map_id _ := hom_ext (fromDivisorial_ext rfl)
  map_comp _ _ := hom_ext (fromDivisorial_ext rfl)

@[simp] lemma log_obj (X : SnPair S) : (log S).obj X = X.family := rfl
@[simp] lemma log_map (f : X ⟶ Y) : (log S).map f = f.log := rfl

variable (X) in
def logJ : (ofSFT S).obj X.U ⟶ X.family :=
  homMk
    (fromUnits _ X.j.hom (fun x => trivialAt_divisorial _ ⟨x, rfl⟩))
    (toUnits_ext X.j.over)

@[simp] lemma logJ_hom_hom (X : SnPair S) : X.logJ.hom.hom = X.j.hom := rfl

lemma logJ_strict (X : SnPair S) : X.logJ.hom.IsStrict :=
  strict_from_units _

def logForget (X : SnPair S) : X.family ⟶ (ofSFT S).obj X.bar :=
  homMk (toUnits _ (𝟙 _)) (toUnits_ext (Category.id_comp _))

@[simp] lemma logForget_hom_hom (X : SnPair S) : X.logForget.hom.hom = 𝟙 X.bar.X := rfl

lemma logJ_logForget (X : SnPair S) : X.logJ ≫ X.logForget = (ofSFT S).map X.j :=
  hom_ext (toUnits_ext (Category.comp_id _))

instance (X : SnPair S) [IsIso X.j] : IsIso X.logJ := by
  let g := (ofSFT S).map (inv X.j)
  refine ⟨X.logForget ≫ g, ?_, hom_ext (fromDivisorial_ext ?_)⟩
  · rw [← Category.assoc, logJ_logForget, ← Functor.map_comp, IsIso.hom_inv_id]
    exact (ofSFT S).map_id _
  · change (𝟙 _ ≫ (inv X.j).hom) ≫ X.j.hom = 𝟙 _
    rw [Category.id_comp]
    exact congrArg SFT.Hom.hom (IsIso.inv_hom_id X.j)

instance (X : SnPair S) [IsIso X.j] : IsIso X.logForget :=
  IsIso.of_isIso_fac_left (X.logJ_logForget)

def logJNat (S : Scheme.{0}) : openF S ⋙ ofSFT S ⟶ log S where
  app X := X.logJ
  naturality _ _ f := hom_ext (fromUnits_ext f.comm_hom)

def logForgetNat (S : Scheme.{0}) : log S ⟶ barF S ⋙ ofSFT S where
  app X := X.logForget
  naturality _ _ f := hom_ext (toUnits_ext
    ((Category.comp_id f.bar.hom).trans (Category.id_comp _).symm))

@[simp] lemma logJNat_app (X : SnPair S) : (logJNat S).app X = X.logJ := rfl
@[simp] lemma logForgetNat_app (X : SnPair S) : (logForgetNat S).app X = X.logForget := rfl

variable {u : S ⟶ T} {X' Y' : SnPair T}

lemma Cart.mapsTo_range (a : Cart u X X') :
    Set.MapsTo a.bar.hom (Set.range X.j.hom) (Set.range X'.j.hom) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, congrArg (fun h => h x) a.comm.eq.symm⟩

def Cart.log (a : Cart u X X') : X.family.Map X'.family (unitsMap u) where
  hom := divisorialMap a.bar.hom a.mapsTo_range
  w := toUnits_ext a.bar.over

@[simp] lemma Cart.log_hom_hom (a : Cart u X X') : a.log.hom.hom = a.bar.hom := rfl

lemma Cart.Comm.log {a : Cart u X X'} {b : Cart u Y Y'} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : a.Comm b f f') :
    f.log.hom ≫ b.log.hom = a.log.hom ≫ f'.log.hom :=
  fromDivisorial_ext h.bar.eq

def logBase (u : S ⟶ T) :
    DMap (baseChangeFunctor u ⋙ log S) (log T) (unitsMap u) where
  app X := (X.cart u).log
  naturality f := (comm_baseChange f u).log

@[simp] lemma logBase_app (u : S ⟶ T) (X : SnPair T) :
    (logBase u).app X = (X.cart u).log := rfl

end OAI.NumberTheory.Transcendence.SnPair
