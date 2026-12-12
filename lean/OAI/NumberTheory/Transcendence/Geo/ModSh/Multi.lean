module

public import OAI.NumberTheory.Transcendence.Geo.ModSh.Pi
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Coact
public import OAI.NumberTheory.Transcendence.Deep.Comonad.Finite
public import Mathlib.LinearAlgebra.Alternating.Basic

/-!
# Multilinear operations on sheaves

We define `ModSh.Multi` and `ModSh.Alt` bundling multilinear (resp. alternating)
operations. We also show `Site.G` preserves such operations on pointwise modules;
this enables constructing tensor powers and exterior powers via coactions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X : Site} {ι : Type*} [Finite ι]

namespace Site.G

variable {A : ι → X.pt → Type*} {p : X.pt}

lemma bundle_update [DecidableEq ι] (x : ∀ i, G (A i) p) (i : ι) (y : G (A i) p) :
    bundle (Function.update x i y) =
      map₂ (fun _ v => Function.update v i) (bundle x) y := by
  rw [← bundle_split (map₂ ..)]
  congr 1
  rw [← split_bundle x, bundle_split]
  induction bundle x, y using inductionOn₂
  funext j
  by_cases e : j = i
  · subst j; simp [split]
  · simp [split, e]

variable {R : X.pt → Type*} [∀ q, Semiring (R q)]
  {C : X.pt → Type*} [∀ q, AddCommMonoid (C q)] [∀ q, Module (R q) (C q)]

section

variable [∀ i q, AddCommMonoid (A i q)] [∀ i q, Module (R q) (A i q)]
  (f : ∀ q, MultilinearMap (R q) (fun i ↦ A i q) (C q))

def mapMulti : MultilinearMap (G R p) (fun i ↦ G (A i) p) (G C p) where
  toFun x := map (fun q ↦ f q) (bundle x)
  map_update_add' x i y z := by
    simp only [bundle_update]
    induction bundle x, y, z using inductionOn₃
    simp [← germ_add, MultilinearMap.map_update_add]
  map_update_smul' x i c y := by
    simp only [bundle_update]
    induction bundle x, c, y using inductionOn₃
    simp [← germ_smul, MultilinearMap.map_update_smul]

lemma mapMulti_apply (x : ∀ i, G (A i) p) :
    mapMulti f x = map (fun q ↦ f q) (bundle x) := rfl

end

variable {B : X.pt → Type*} [∀ q, AddCommMonoid (B q)] [∀ q, Module (R q) (B q)]
  (g : ∀ q, B q [⋀^ι]→ₗ[R q] C q)

def mapAlt : G B p [⋀^ι]→ₗ[G R p] G C p where
  toMultilinearMap := mapMulti (A := fun _ ↦ B) (fun q ↦ (g q).toMultilinearMap)
  map_eq_zero_of_eq' x i j h ne := by
    let b := bundle (B := fun _ ↦ B) x
    have e : Pred (fun _ y ↦ y i = y j) b := by
      rw [pred_eq_iff]
      change b.split i = b.split j
      simpa [b]
    have d := (pred_eq_iff (fun q ↦ g q) (fun _ _ ↦ 0) b).mp
      (e.mono fun q y he ↦ (g q).map_eq_zero_of_eq y he ne)
    change map (fun q ↦ g q) b = 0
    rw [d]
    induction b using inductionOn
    simp [germ_zero]

lemma mapAlt_apply (x : ι → G B p) :
    mapAlt g x = map (fun q ↦ g q) (bundle (B := fun _ ↦ B) x) := rfl

end Site.G

namespace ModSh

open Site (G)

variable {R : RingSh X}

lemma coact_pi (M : ι → ModSh R) (p : X.pt) (x : ∀ i, M i p) :
    (pi M).coact p x = G.bundle fun i ↦ (M i).coact p (x i) := by
  rw [← G.bundle_split ((pi M).coact p x)]
  congr 1
  funext i
  exact ((proj M i).good.coact p x).symm

@[ext] structure Multi (M : ι → ModSh R) (N : ModSh R) where
  stalk (p : X.pt) : MultilinearMap (R p) (fun i ↦ M i p) (N p)
  good : (pi M).sheets.Map N.sheets (fun p ↦ stalk p)

@[ext] structure Alt (M : ModSh R) (N : ModSh R) (ι : Type*) [Finite ι] where
  stalk (p : X.pt) : M p [⋀^ι]→ₗ[R p] N p
  good : (pi (fun _ : ι ↦ M)).sheets.Map N.sheets (fun p ↦ stalk p)

variable {M : ι → ModSh R} {N : ModSh R}

namespace Multi

instance : CoeFun (Multi M N) (fun _ ↦ ∀ p, MultilinearMap (R p) (fun i ↦ M i p) (N p)) :=
  ⟨stalk⟩

variable (f : Multi M N)

lemma map_good {U : X.Obj} {s : ∀ i, (M i).Fam U} (hs : ∀ i, (M i).Good (s i)) :
    N.Good (fun p x ↦ f p (fun i ↦ s i p x)) :=
  f.good hs

lemma coact (p : X.pt) (x : ∀ i, M i p) :
    N.coact p (f p x) = G.mapMulti f (fun i ↦ (M i).coact p (x i)) := by
  rw [G.mapMulti_apply, ← coact_pi]
  exact f.good.coact p x

variable {M' : ι → ModSh R} {N' : ModSh R}

def precomp (g : ∀ i, (M' i).Hom (M i)) : Multi M' N where
  stalk p := (f p).compLinearMap (fun i ↦ g i p)
  good := f.good.comp (Hom.piMap g).good

def postcomp (g : N.Hom N') : Multi M N' where
  stalk p := (g p).compMultilinearMap (f p)
  good := g.good.comp f.good

@[simp] lemma precomp_stalk (g : ∀ i, (M' i).Hom (M i)) (p : X.pt) :
    f.precomp g p = (f p).compLinearMap (fun i ↦ g i p) := rfl

@[simp] lemma postcomp_stalk (g : N.Hom N') (p : X.pt) :
    f.postcomp g p = (g p).compMultilinearMap (f p) := rfl

section

variable {D : X.pt → Type*} (d : Sheets D)

omit [Finite ι] in
private lemma over_update [DecidableEq ι] (s : ∀ i, (M i).Over d) (i : ι) (y : (M i).Over d)
    (p : X.pt) (x : D p) :
    (fun j ↦ Function.update s i y j p x) =
      Function.update (fun j ↦ s j p x) i (y p x) :=
  funext (Function.apply_update (fun j (z : (M j).Over d) ↦ z p x) s i y)
def over : MultilinearMap (R.Over d) (fun i ↦ (M i).Over d) (N.Over d) where
  toFun s := ⟨fun p x ↦ f p (fun i ↦ s i p x),
    fun _ _ h ↦ f.good (fun i ↦ (s i).map h)⟩
  map_update_add' s i y z := by
    ext p x
    simp [over_update, MultilinearMap.map_update_add]
  map_update_smul' s i c y := by
    ext p x
    simp [over_update, MultilinearMap.map_update_smul]

def sections : MultilinearMap R.Sections (fun i ↦ (M i).Sections) N.Sections :=
  f.over _

def sec (U : X.Obj) : MultilinearMap (R.Sec U) (fun i ↦ (M i).Sec U) (N.Sec U) :=
  f.over _

@[simp] lemma over_apply (s : ∀ i, (M i).Over d) (p : X.pt) (x : D p) :
    f.over d s p x = f p (fun i ↦ s i p x) := rfl

@[simp] lemma sections_apply (s : ∀ i, (M i).Sections) (p : X.pt) (x : Unit) :
    f.sections s p x = f p (fun i ↦ s i p x) := rfl

@[simp] lemma sec_apply (U : X.Obj) (s : ∀ i, (M i).Sec U) (p : X.pt) (x : X.ptOver U p) :
    f.sec U s p x = f p (fun i ↦ s i p x) := rfl

end

end Multi

namespace Alt

variable {L : ModSh R}

instance : CoeFun (Alt L N ι) (fun _ ↦ ∀ p, L p [⋀^ι]→ₗ[R p] N p) := ⟨stalk⟩

variable (f : Alt L N ι)

def toMulti : Multi (fun _ : ι ↦ L) N where
  stalk p := (f p).toMultilinearMap
  good := f.good

@[simp] lemma toMulti_stalk (p : X.pt) : f.toMulti p = (f p).toMultilinearMap := rfl

lemma map_good {U : X.Obj} {s : ι → L.Fam U} (hs : ∀ i, L.Good (s i)) :
    N.Good (fun p x ↦ f p (fun i ↦ s i p x)) :=
  f.good hs

lemma coact (p : X.pt) (x : ι → L p) :
    N.coact p (f p x) = G.mapAlt f (fun i ↦ L.coact p (x i)) :=
  f.toMulti.coact p x

variable {L' : ModSh R} {N' : ModSh R}

def precomp (g : L'.Hom L) : Alt L' N ι where
  stalk p := (f p).compLinearMap (g p)
  good := (f.toMulti.precomp (fun _ ↦ g)).good

def postcomp (g : N.Hom N') : Alt L N' ι where
  stalk p := (g p).compAlternatingMap (f p)
  good := g.good.comp f.good

@[simp] lemma precomp_stalk (g : L'.Hom L) (p : X.pt) :
    f.precomp g p = (f p).compLinearMap (g p) := rfl

@[simp] lemma postcomp_stalk (g : N.Hom N') (p : X.pt) :
    f.postcomp g p = (g p).compAlternatingMap (f p) := rfl

variable {D : X.pt → Type*} (d : Sheets D)

def over : L.Over d [⋀^ι]→ₗ[R.Over d] N.Over d where
  toMultilinearMap := f.toMulti.over d
  map_eq_zero_of_eq' s i j h ne := by
    ext p x
    exact (f p).map_eq_zero_of_eq (fun k ↦ s k p x) (by rw [h]) ne

def sections : L.Sections [⋀^ι]→ₗ[R.Sections] N.Sections :=
  f.over _

def sec (U : X.Obj) : L.Sec U [⋀^ι]→ₗ[R.Sec U] N.Sec U :=
  f.over _

@[simp] lemma over_apply (s : ι → L.Over d) (p : X.pt) (x : D p) :
    f.over d s p x = f p (fun i ↦ s i p x) := rfl

@[simp] lemma sections_apply (s : ι → L.Sections) (p : X.pt) (x : Unit) :
    f.sections s p x = f p (fun i ↦ s i p x) := rfl

@[simp] lemma sec_apply (U : X.Obj) (s : ι → L.Sec U) (p : X.pt) (x : X.ptOver U p) :
    f.sec U s p x = f p (fun i ↦ s i p x) := rfl

end Alt

end ModSh

end OAI.NumberTheory.Transcendence
