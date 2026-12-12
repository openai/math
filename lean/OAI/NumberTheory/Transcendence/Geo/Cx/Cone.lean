module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber
import Mathlib.Tactic.Abel

/-!
# Mapping cone

This file is the cofiber analogue of (and closely based on)
`OAI.NumberTheory.Transcendence.Geo.Cx.Fiber`. We use coordinates
`d(y,x) = (dy+fx, -dx)`. In the cone triangle
`X → Y → cone f → X[1]` take the last map to be **minus**
projection, i.e. `-(cone.π f)`. The resulting connecting
homomorphism `cone.δ` agrees with `ShortExact.δ`.

Use `cone.fst`, `cone.snd`, `cone.mk` as for `fiber`.
`cone.ι`, `cone.π`: injection and **positive** projection.
`cone.desc` uses a nullhomotopy of a composition.
`cone.map` uses a commutative square. `cone.les` is the long
exact sequence of cohomology.
-/

@[expose] public section
noncomputable section

universe u v w u' v'
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {X' : Cx.{u'}} {Y' : Cx.{v'}}
  {i j k : ℤ} {R S : Type*} [Ring R] [Ring S]

/-- Mapping cone. -/
@[implicit_reducible]
def cone (f : X ⟶ₖ Y) : Cx where
  E i := .of (Y.E i × X.E (i+1))
  d {i j} h := {
    toFun := fun z => (Y.d h z.1 + Y.reindex h (f.f _ z.2), -X.d (by omega) z.2)
    map_zero' := by ext <;> simp
    map_add' := by intros; ext <;> simp <;> abel }
  d_d _ _ _ := by ext <;> simp [← Hom.comm]

namespace cone

variable {f : X ⟶ₖ Y}

def fst : (cone f).E i →+ Y.E i := AddMonoidHom.fst _ _
def snd : (cone f).E i →+ X.E (i+1) := AddMonoidHom.snd _ _

def mk (y : Y.E i) (x : X.E (i+1)) : (cone f).E i := (y,x)
@[simp] lemma fst_mk (y : Y.E i) (x : X.E (i+1)) : fst (mk (f := f) y x) = y := rfl
@[simp] lemma snd_mk (y : Y.E i) (x : X.E (i+1)) : snd (mk (f := f) y x) = x := rfl
@[simp] lemma mk_eta (z : (cone f).E i) : mk (fst z) (snd z) = z := rfl

@[ext] lemma ext {x y : (cone f).E i} (h : fst x = fst y) (k : snd x = snd y) : x = y :=
  Prod.ext h k

@[simp] lemma fst_d (h : i+1=j) (z : (cone f).E i) :
    fst ((cone f).d h z) = Y.d h (fst z) + Y.reindex h (f.f _ (snd z)) := rfl
@[simp] lemma snd_d (h : i+1=j) (z : (cone f).E i) :
    snd ((cone f).d h z) = -X.d (by omega) (snd z) := rfl

@[simp] lemma fst_reindex (h : i=j) (z : (cone f).E i) :
    fst ((cone f).reindex h z) = Y.reindex h (fst z) := by subst j; rfl
@[simp] lemma snd_reindex (h : i=j) (z : (cone f).E i) :
    snd ((cone f).reindex h z) = X.reindex (by omega) (snd z) := by subst j; rfl

section
variable [X.Scalar R] [Y.Scalar R] [hf : Fact (f.Linear R)]

instance : (cone f).Scalar R where
  inst i := inferInstanceAs (Module R (Y.E i × X.E (i+1)))
  d_smul {i j} h r z := by
    apply Prod.ext
    · change Y.d _ (r • fst z) + Y.reindex h (f.f _ (r • snd z)) = _
      rw [d_smul, hf.out, reindex_smul, ← smul_add]
      rfl
    · change -X.d _ (r • snd z) = _
      rw [d_smul, ← smul_neg]
      rfl

@[simp] lemma fst_smul (r : R) (z : (cone f).E i) : fst (r • z) = r • fst z := rfl
@[simp] lemma snd_smul (r : R) (z : (cone f).E i) : snd (r • z) = r • snd z := rfl

end

instance [Subsingleton (X.E (i+1))] [Subsingleton (Y.E i)] :
    Subsingleton ((cone f).E i) :=
  ⟨fun _ _ => ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

lemma isGE {b c : ℤ} (hx : X.IsGE b) (hy : Y.IsGE c) : (cone f).IsGE (min (b-1) c) := by
  intro i hi
  have := hx (i+1) (by omega)
  have := hy i (by omega)
  infer_instance

lemma isLE {b c : ℤ} (hx : X.IsLE b) (hy : Y.IsLE c) : (cone f).IsLE (max (b-1) c) := by
  intro i hi
  have := hx (i+1) (by omega)
  have := hy i (by omega)
  infer_instance

lemma boundedBelow (hx : X.BoundedBelow) (hy : Y.BoundedBelow) : (cone f).BoundedBelow := by
  obtain ⟨_,h⟩ := hx
  obtain ⟨_,k⟩ := hy
  exact ⟨_, isGE h k⟩

lemma cycle_iff (z : (cone f).E i) :
    (cone f).Cycle z ↔ Y.d rfl (fst z) + f.f _ (snd z) = 0 ∧ X.Cycle (snd z) := by
  rw [Cycle, cone.ext_iff, fst_d, reindex_refl, snd_d, map_zero, map_zero, neg_eq_zero]
  rfl

@[simp] lemma cycle_mk (y : Y.E i) (x : X.E (i+1)) :
    (cone f).Cycle (mk y x) ↔ Y.d rfl y + f.f _ x = 0 ∧ X.Cycle x :=
  cycle_iff _

@[simp] lemma cycle_snd {z : (cone f).E i} (hz : (cone f).Cycle z) : X.Cycle (snd z) :=
  ((cycle_iff z).mp hz).2

def ι (f : X ⟶ₖ Y) : Y ⟶ₖ cone f where
  f _ := AddMonoidHom.inl _ _
  comm h y := by
    change (cone f).d h (mk y 0) = mk _ 0
    ext <;> simp

@[simp] lemma ι_f_apply (y : Y.E i) : (ι f).f i y = mk y 0 := rfl

def π (f : X ⟶ₖ Y) : cone f ⟶ₖ X.shift 1 where
  f _ := (shift.mk rfl).comp snd
  comm _ _ := by ext; simp

@[simp] lemma π_f_apply (z : (cone f).E i) : (π f).f i z = shift.mk rfl (snd z) := rfl

@[simp] lemma π_ι : (π f).comp (ι f) = 0 := rfl

lemma shortExact (f : X ⟶ₖ Y) : ShortExact (ι f) (π f) where
  inj _ _ _ h := congrArg fst h
  exact i z := by
    constructor
    · intro hz
      exact ⟨fst z, ext rfl hz.symm⟩
    · rintro ⟨_,rfl⟩; rfl
  surj _ x := ⟨mk 0 (shift.val x),rfl⟩

def homotopy (f : X ⟶ₖ Y) : Homotopy ((ι f).comp f) 0 where
  s i := {
    toFun := fun x => mk 0 (X.reindex (by omega) x)
    map_zero' := by ext <;> simp
    map_add' := by intros; ext <;> simp }
  s_d _ _ := by ext <;> simp

@[simp] lemma homotopy_s (x : X.E i) :
    (homotopy f).s i x = mk 0 (X.reindex (by omega) x) := rfl

/-- Universal map out of the cone. -/
def desc (a : Y ⟶ₖ Z) (H : Homotopy (a.comp f) 0) : cone f ⟶ₖ Z where
  f i := (a.f i).comp fst + (Z.reindex (by omega)).comp ((H.s (i+1)).comp snd)
  comm _ _ := by simp [H.s_d]

@[simp] lemma desc_f_apply (a : Y ⟶ₖ Z) (H : Homotopy (a.comp f) 0) (z : (cone f).E i) :
    (desc a H).f i z = a.f i (fst z) + Z.reindex (by omega) (H.s _ (snd z)) := rfl

@[simp] lemma desc_ι (a : Y ⟶ₖ Z) (H : Homotopy (a.comp f) 0) :
    (desc a H).comp (ι f) = a := by ext; simp

lemma desc_homotopy (a : Y ⟶ₖ Z) (H : Homotopy (a.comp f) 0) (x : X.E i) :
    (desc a H).f _ ((homotopy f).s i x) = H.s i x := by simp

section
variable [X.Scalar R] [Y.Scalar R] [Fact (f.Linear R)]

@[simp] lemma linear_ι : (ι f).Linear R := by intro i r y; ext <;> simp
@[simp] lemma linear_π : (π f).Linear R := fun _ _ _ => rfl

@[simp] lemma linear_homotopy : (homotopy f).Linear R := by intro i r y; ext <;> simp

lemma linear_desc [Z.Scalar R] {a : Y ⟶ₖ Z} {H : Homotopy (a.comp f) 0}
    (ha : a.Linear R) (hH : H.Linear R) : (desc a H).Linear R := by
  intro i r z; simp [ha.map_smul, smul_add]; rw [hH, reindex_smul]

end

/-! ## Maps of cones -/

variable {g : X' ⟶ₖ Y'}

/-- Map induced by a homotopy-commutative square. -/
def mapHomotopy (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (H : Homotopy (g.comp a) (b.comp f)) :
    cone f ⟶ₖ cone g where
  f i := {
    toFun := fun z => mk (b.f i (fst z) - Y'.reindex (by omega) (H.s _ (snd z))) (a.f _ (snd z))
    map_zero' := by ext <;> simp
    map_add' := by intros; ext <;> simp; abel }
  comm _ _ := by ext <;> simp [H.s_d]; abel

section
variable (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (H : Homotopy (g.comp a) (b.comp f))

@[simp] lemma fst_mapHomotopy (z : (cone f).E i) :
    fst ((mapHomotopy a b H).f i z) =
      b.f i (fst z) - Y'.reindex (by omega) (H.s _ (snd z)) := rfl

@[simp] lemma snd_mapHomotopy (z : (cone f).E i) :
    snd ((mapHomotopy a b H).f i z) = a.f _ (snd z) := rfl

@[simp] lemma mapHomotopy_ι :
    (mapHomotopy a b H).comp (ι f) = (ι g).comp b := by ext <;> simp

@[simp] lemma π_mapHomotopy :
    (π g).comp (mapHomotopy a b H) = (a.shift _).comp (π f) := rfl

end

/-- Map induced by a commutative square. -/
def map (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (w : g.comp a = b.comp f) :
    cone f ⟶ₖ cone g where
  f i := (b.f i).prodMap (a.f _)
  comm h z := by
    change (cone g).d h (mk (b.f _ (fst z)) (a.f _ (snd z))) =
      mk (b.f _ (fst _)) (a.f _ (snd _))
    have e := congrArg (fun t => t.f _ (snd z)) w
    simp at e
    ext <;> simp [e]

section
variable (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (w : g.comp a = b.comp f)

@[simp] lemma fst_map (x : (cone f).E i) :
    fst ((map a b w).f i x) = b.f i (fst x) := rfl
@[simp] lemma snd_map (x : (cone f).E i) :
    snd ((map a b w).f i x) = a.f _ (snd x) := rfl

@[simp] lemma π_map : (π g).comp (map a b w) = (a.shift _).comp (π f) := rfl
@[simp] lemma map_ι : (map a b w).comp (ι f) = (ι g).comp b := by
  ext <;> simp

variable [X.Scalar R] [Y.Scalar R] [Fact (f.Linear R)]

lemma semilinear_map [X'.Scalar S] [Y'.Scalar S] [Fact (g.Linear S)]
    {σ : R →+* S} (ha : a.Semilinear σ) (hb : b.Semilinear σ) :
    (map a b w).Semilinear σ :=
  fun _ _ _ => ext (hb ..) (ha ..)

lemma linear_map [X'.Scalar R] [Y'.Scalar R] [Fact (g.Linear R)]
    (ha : a.Linear R) (hb : b.Linear R) :
    (map a b w).Linear R := semilinear_map a b w ha.semi hb.semi

end

@[simp] lemma map_id : map (f := f) (g := f) (Hom.id _) (Hom.id _) rfl = Hom.id _ := rfl

lemma map_comp {X'' : Cx} {Y'' : Cx} {k : X'' ⟶ₖ Y''}
    (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (w : g.comp a = b.comp f)
    (a' : X' ⟶ₖ X'') (b' : Y' ⟶ₖ Y'') (w' : k.comp a' = b'.comp g) :
    (map a' b' w').comp (map a b w) =
      map (a'.comp a) (b'.comp b) (by
        rw [← Hom.comp_assoc, w', Hom.comp_assoc, w, ← Hom.comp_assoc]) := rfl

@[simp] lemma mapHomotopy_ofEq (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (w : g.comp a = b.comp f) :
    mapHomotopy a b (.ofEq w) = map a b w := by ext <;> simp

/-! ## Cone sequence -/

lemma shortExact_δ (f : X ⟶ₖ Y) (h : i+1=j) (x : (X.shift 1).H i) :
    (shortExact f).δ h x = f.H j (shift.HEquiv X h x) := by
  subst j
  obtain ⟨x,hx,rfl⟩ := cl_surj x
  have hx' := (shift.cycle_val x).mpr hx
  rw [shift.HEquiv_cl _ hx, reindexH_refl, Hom.H_cl _ hx']
  exact (shortExact f).δ_cl rfl (y := mk 0 (shift.val x)) (by ext <;> simp [hx'.d_zero])

/-- Boundary: minus projection. -/
def δ (f : X ⟶ₖ Y) ⦃i j : ℤ⦄ (h : i+1=j) : (cone f).H i →+ X.H j :=
  -((shift.HEquiv X h).toAddMonoidHom.comp ((π f).H i))

lemma δ_apply (h : i+1=j) (x : (cone f).H i) :
    δ f h x = -shift.HEquiv X h ((π f).H i x) := rfl

lemma δ_cl (h : i+1=j) {z : (cone f).E i} (hz : (cone f).Cycle z) :
    δ f h ((cone f).cl z) = X.cl (-X.reindex h (snd z)) := by
  rw [δ_apply, Hom.H_cl _ hz, shift.HEquiv_cl _ (hz.map _)]
  simp [hz]

lemma les (f : X ⟶ₖ Y) : LES f.H (ι f).H (δ f) where
  left i j h x := by
    obtain ⟨x,rfl⟩ := (shift.HEquiv X h).surjective x
    rw [← shortExact_δ, (shortExact f).exact_right]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨-z, by rw [map_neg, δ_apply, neg_neg]⟩
    · rintro ⟨z,hz⟩
      exact ⟨-z, (shift.HEquiv X h).injective (by rw [← hz, δ_apply, map_neg, map_neg])⟩
  mid j y := by
    let h := sub_add_cancel j 1
    rw [(shortExact f).exact_left h]
    simp_rw [Set.mem_range, shortExact_δ]
    symm
    exact (shift.HEquiv X h).surjective.exists
  right i j h z := by
    rw [δ_apply, neg_eq_zero, AddEquiv.map_eq_zero_iff, (shortExact f).exact_mid]

lemma acyclic_iff : (cone f).Acyclic ↔ f.Qiso := (les f).bijective_f_iff.symm

lemma mapsHomotopy (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (H : Homotopy (g.comp a) (b.comp f)) :
    (les f).Maps (les g) a.H b.H (mapHomotopy a b H).H where
  comm_f _ := by rw [← Hom.comp_H, ← Hom.comp_H, H.H_eq]
  comm_g _ := by rw [← Hom.comp_H, ← Hom.comp_H, mapHomotopy_ι]
  comm_δ i j h := by
    ext
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, δ_apply, δ_apply, map_neg,
      ← AddMonoidHom.comp_apply, ← Hom.comp_H, π_mapHomotopy, Hom.comp_H,
      AddMonoidHom.comp_apply, Hom.HEquiv_shift]

lemma maps (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (w : g.comp a = b.comp f) :
    (les f).Maps (les g) a.H b.H (map a b w).H := by
  rw [← mapHomotopy_ofEq]
  exact mapsHomotopy a b _

lemma naturality (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (w : g.comp a = b.comp f)
    (h : i+1=j) (z : (cone f).H i) :
    δ g h ((map a b w).H i z) = a.H j (δ f h z) :=
  DFunLike.congr_fun ((maps a b w).comm_δ h) z

lemma qiso_map {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'} (w : g.comp a = b.comp f)
    (ha : a.Qiso) (hb : b.Qiso) : (map a b w).Qiso :=
  (maps a b w).right ha hb

lemma δ_smul [X.Scalar R] [Y.Scalar R] [Fact (f.Linear R)] (h : i+1=j) (r : R)
    (z : (cone f).H i) :
    δ f h (r • z) = r • δ f h z := by
  rw [δ_apply, linear_π.H_smul, shift.HEquiv_smul, δ_apply, smul_neg]

end cone

namespace ShortExact
open cone
variable {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z}

/-- Comparison from the cone. -/
def fromCone (s : ShortExact f g) : cone f ⟶ₖ Z :=
  cone.desc g (Homotopy.ofEq s.comp_eq_zero)

@[simp] lemma fromCone_f_apply (s : ShortExact f g) (z : (cone f).E i) :
    s.fromCone.f i z = g.f i (fst z) := by simp [fromCone]

@[simp] lemma fromCone_ι (s : ShortExact f g) : s.fromCone.comp (ι f) = g := desc_ι ..

lemma linear_fromCone [X.Scalar R] [Y.Scalar R] [Z.Scalar R] [Fact (f.Linear R)]
    (s : ShortExact f g) (hg : g.Linear R) : s.fromCone.Linear R := by
  intro i r z; simp [hg.map_smul]

lemma δ_fromCone (s : ShortExact f g) (h : i+1=j) (z : (cone f).H i) :
    s.δ h (s.fromCone.H i z) = cone.δ f h z := by
  subst j
  obtain ⟨z,hz,rfl⟩ := cl_surj z
  rw [Hom.H_cl _ hz, fromCone_f_apply, cone.δ_cl rfl hz, reindex_refl]
  apply s.δ_cl
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_left (((cone.cycle_iff _).mp hz).1)).symm

lemma qiso_fromCone (s : ShortExact f g) : s.fromCone.Qiso := by
  have m : (cone.les f).Maps s.les (Hom.id X).H (Hom.id Y).H s.fromCone.H :=
    { comm_f := by simp
      comm_g := by intro; rw [← Hom.comp_H, ← Hom.comp_H, fromCone_ι, Hom.comp_id]
      comm_δ := by intro i j h; ext; simp [s.δ_fromCone] }
  exact m.right Hom.qiso_id Hom.qiso_id

end ShortExact

namespace cone
variable {f : X ⟶ₖ Y}

open shift

/-- The cone is the shifted fiber; coordinates `(y,x) ↦ (-x,y)`. -/
def iso (f : X ⟶ₖ Y) : cone f ≅ (fiber f).shift 1 where
  hom := {
    f _ := {
      toFun := fun z => shift.mk rfl (fiber.mk (-snd z) (Y.reindex (by omega) (fst z)))
      map_zero' := by ext <;> simp
      map_add' := by intros; ext <;> simp; exact add_comm .. }
    comm _ _ := by ext <;> simp }
  inv := {
    f _ := {
      toFun := fun z => mk (Y.reindex (by omega) (fiber.snd (val z))) (-fiber.fst (val z))
      map_zero' := by ext <;> simp
      map_add' := by intros; ext <;> simp; exact add_comm .. }
    comm _ _ := by ext <;> simp; abel }
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

@[simp] lemma iso_hom_f (z : (cone f).E i) :
    (iso f).hom.f i z =
      shift.mk rfl (fiber.mk (-snd z) (Y.reindex (by omega) (fst z))) := rfl

@[simp] lemma iso_inv_f (z : ((fiber f).shift 1).E i) :
    (iso f).inv.f i z =
      mk (Y.reindex (by omega) (fiber.snd (val z))) (-fiber.fst (val z)) := rfl

@[simp] lemma linear_iso_hom [X.Scalar R] [Y.Scalar R] [Fact (f.Linear R)] :
    (iso f).hom.Linear R := by intro i r z; ext <;> simp

@[simp] lemma linear_iso_inv [X.Scalar R] [Y.Scalar R] [Fact (f.Linear R)] :
    (iso f).inv.Linear R := Cx.linear_iso_inv _ linear_iso_hom

lemma iso_naturality {g : X' ⟶ₖ Y'} (a : X ⟶ₖ X') (b : Y ⟶ₖ Y')
    (w : g.comp a = b.comp f) :
    (iso g).hom.comp (map a b w) =
      ((fiber.map a b w).shift 1).comp (iso f).hom := by
  ext <;> simp

lemma π_iso : ((fiber.π f).shift 1).comp (iso f).hom = -π f := by ext; simp

end cone
end OAI.NumberTheory.Transcendence.Cx
