module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Config
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.StableTelescope
import Mathlib.CategoryTheory.Action

/-!
# Diagonal torus theorem

Using `Config` on the nerve of the action groupoid.
-/

noncomputable section

open CategoryTheory Equiv Function

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open KTheory.Stable Lines SSpace
open scoped Space

namespace Diagonal

section Action
variable {M : Type} [Monoid M] {X : Type} [MulAction M X]

abbrev Action := ActionCategory

abbrev label {x y : Action M X} (f : x ⟶ y) : M := f.hom

lemma label_comp {x y z : Action M X} (f : x ⟶ y) (g : y ⟶ z) :
    label (f ≫ g) = label g * label f := ActionCategory.comp_hom f g

lemma label_eq {x y : Action M X} (e : x = y) : label (eqToHom e) = 1 := by subst e; exact ActionCategory.id_hom x

lemma label_ext {x y : Action M X} {f g : x ⟶ y} (e : label f = label g) : f = g :=
  Functor.Elements.Hom.ext e

lemma eq_of {C : Type} [SmallCategory C] (F G : C ⥤ Action M X)
    (obj : ∀ i, (F.obj i).back = (G.obj i).back)
    (map : ∀ {i j} (f : i ⟶ j), label (F.map f) = label (G.map f)) : F = G := by
  refine CategoryTheory.Functor.ext (fun i => (ActionCategory.objEquiv M X).symm.injective (obj i)) ?_
  intro i j f
  exact label_ext (by rw [label_comp, label_eq, label_comp, label_eq, one_mul, mul_one, map])

variable {k : ℕ}

def fromPair (F : Fin (k+1) ⥤ SingleObj M) (x : X) : Fin (k+1) ⥤ Action M X where
  obj i := ((F.map (homOfLE (Fin.zero_le i)) : M) • x : X)
  map {i j} f := ⟨F.map f, by
    change (F.map f : M) • ((F.map (homOfLE (Fin.zero_le i)) : M) • x) =
      (F.map (homOfLE (Fin.zero_le j)) : M) • x
    rw [show homOfLE (Fin.zero_le j) = homOfLE (Fin.zero_le i) ≫ f from Subsingleton.elim ..,
      F.map_comp]
    exact (mul_smul _ _ x).symm⟩
  map_id _ := label_ext (F.map_id _)
  map_comp _ _ := label_ext (F.map_comp ..)

lemma level_bijective :
    Bijective fun (s : Fin (k+1) ⥤ Action M X) => (s ⋙ ActionCategory.π M X, (s.obj 0).back) := by
  exact bijective_iff_has_inverse.mpr ⟨fun p => fromPair p.1 p.2,
    fun s => eq_of _ _ (fun i => (s.map (homOfLE (Fin.zero_le i))).map_val) (by intros; rfl),
    fun (F,x) => Prod.ext rfl (show (F.map (homOfLE (Fin.zero_le 0)) : M) • x = x from by
      change (F.map (𝟙 0) : M) • x = x
      rw [F.map_id]
      exact one_smul M x)⟩

end Action

/-! ## Configuration action groupoid -/

variable {n : ℕ} {R S : CommRingCat.{0}} {F : RingProbe}

abbrev AC (n : ℕ) (R : CommRingCat.{0}) := Action (Mat n R) ((Config n).obj R)

def base (n : ℕ) (R : CommRingCat.{0}) := (imageConfig n).app R (1 : Mat n R)

lemma smul_base (M : Mat n R) : M • base n R = (imageConfig n).app R M :=
  congrArg ((imageConfig n).app R) (mul_one M)

lemma stabilizer (M : Mat n R) : M • base n R = base n R ↔ ∃ a, M = Tor.diagonal R _ a := by
  rw [smul_base, Subtype.ext_iff]
  exact (Ray.rays_eq_iff M 1).trans (by simp)

def embed (n : ℕ) (R : CommRingCat.{0}) : SingleObj (Tor (Fin n) R) ⥤ AC n R where
  obj _ := base n R
  map a := ⟨_, (stabilizer _).mpr ⟨a, rfl⟩⟩
  map_id _ := label_ext (map_one (Tor.diagonal R _))
  map_comp a b := label_ext ((Tor.diagonal R (Fin n)).map_mul b a)

instance : (embed n R).IsEquivalence where
  full.map_surjective f := by
    obtain ⟨a,h⟩ := (stabilizer (label f)).mp f.map_val
    exact ⟨a, label_ext h.symm⟩
  faithful.map_injective h := Tor.diagonal_injective (congrArg label h)
  essSurj.mem_essImage x := by
    obtain ⟨M,h⟩ := imageConfig_surjective n R x.back
    exact ⟨(), ⟨(Groupoid.isoEquivHom _ x).symm ⟨M,(smul_base M).trans h⟩⟩⟩

def map (n : ℕ) (f : R ⟶ S) : AC n R ⥤ AC n S where
  obj x := (Config n).map f x.back
  map {x _} a := ⟨mapGL f (label a),
    (config_map_smul f (label a) x.back).symm.trans (congrArg _ a.map_val)⟩
  map_id _ := label_ext (map_one (mapGL f))
  map_comp a b := label_ext (map_mul (mapGL f) (label b) (label a))

lemma natural (n : ℕ) (f : R ⟶ S) :
    embed n R ⋙ map n f = (Tor.map f.hom).toFunctor ⋙ embed n S :=
  eq_of _ _ (fun _ => congrArg ((imageConfig n).app S) (map_one (mapGL f)))
    (fun a => Tor.map_diagonal f.hom a)

def perm (σ : Perm (Fin n)) (R : CommRingCat.{0}) : AC n R ⥤ AC n R where
  obj x := (reord σ).app R x.back
  map a := ⟨a.hom, congrArg ((reord σ).app R) a.map_val⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma perm_map (σ : Perm (Fin n)) (f : R ⟶ S) :
    perm σ R ⋙ map n f = map n f ⋙ perm σ S := rfl

lemma perm_base (σ : Perm (Fin n)) :
    permMatrix R σ • (reord σ).app R (base n R) = base n R := by
  refine Subtype.ext (funext fun i => ?_)
  change permMatrix R σ • Ray.rays 1 (σ⁻¹ i) = Ray.rays 1 i
  rw [← Ray.rays_mul, mul_one, ← one_mul (permMatrix R σ), Ray.rays_perm,
    show σ (σ⁻¹ i) = i from σ.apply_symm_apply i]

def twist (σ : Perm (Fin n)) (R : CommRingCat.{0}) :
    embed n R ⋙ perm σ R ⟶ (Tor.perm R σ).toFunctor ⋙ embed n R where
  app _ := ⟨permMatrix R σ, perm_base (R := R) σ⟩
  naturality _ _ a := label_ext <| by
    change permMatrix R σ * Tor.diagonal R _ a = Tor.diagonal R _ (Tor.perm R σ a) * _
    rw [Tor.diagonal_perm, permGL_eq, inv_mul_cancel_right]

lemma twist_natural (σ : Perm (Fin n)) (f : R ⟶ S) {i} (x) :
    ((SC.barMap (map n f)).f _ ((SC.barPrism (twist σ R)).s i x)) =
      (SC.barPrism (twist σ S)).s i
        ((SC.barMap (Tor.map f.hom).toFunctor).f i x) := by
  rw [← SC.barPrism_right, ← SC.barPrism_left]
  refine DFunLike.congr_fun (SC.barPrism_congr _ _
    (by rw [Functor.assoc, perm_map, ← Functor.assoc, natural]; rfl)
    (by rw [Functor.assoc, natural]; rfl) ?_) x
  refine NatTrans.ext (funext fun _ => ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  apply label_ext
  rw [label_comp, label_comp, label_eq, label_eq, one_mul, mul_one]
  exact map_permMatrix f.hom σ

/-! ## Termwise geometry -/

def ac (n : ℕ) : SSpace CommRingCat.{0} where
  obj R := nerve (AC n R)
  map f := nerveMap (map n f)
  map_id R := congrArg nerveMap (eq_of (map n (𝟙 R)) (𝟭 _)
    (fun x => ConcreteCategory.congr_hom ((Config n).map_id R) x.back) (by intros; rfl))
  map_comp f g := congrArg nerveMap (eq_of (map n (f ≫ g)) (map n f ⋙ map n g)
    (fun x => ConcreteCategory.congr_hom ((Config n).map_comp f g) x.back) (by intros; rfl))

def gl (n : ℕ) : SSpace CommRingCat.{0} where
  obj R := nerve (SingleObj (Mat n R))
  map f := nerveMap (mapGL f).toFunctor
  map_id _ := rfl
  map_comp _ _ := rfl

def π (n : ℕ) : ac n ⟶ gl n where
  app _ := nerveMap (ActionCategory.π _ _)
  naturality _ _ _ := rfl

def reorder (σ : Perm (Fin n)) : ac n ⟶ ac n where
  app R := nerveMap (perm σ R)
  naturality _ _ _ := rfl

def splitLevel (n k : ℕ) : level (ac n) k ⟶ level (gl n) k ×ₚ Config n :=
  Space.pair (levelMap (π n) k)
    (Space.hom (fun R s => ((s : Fin (k+1) ⥤ AC n R).obj 0).back) (by intros; rfl))

lemma detect (G : Geometric F) (n : ℕ) :
    F.Detect (totalMap (π n)) (fun σ => totalMap (reorder σ)) := by
  refine SSpace.detect F _ _ (by intros; rfl) (by intros; rfl) (fun k => ?_)
  refine (F.tests_congr (splitLevel n k) (𝟙 _) (F.push_bijective _ (fun _ => level_bijective))
    (F.push_bijective _ (fun _ => bijective_id)) ?_ ?_).mpr (Lines.config G _ _)
  · rfl
  · intro σ; rfl

/-! ## Comparison with torus -/

def compare (r : ℕ) : TorChains r ⟶ total (ac (size r)) where
  app R := SC.barMap (embed (size r) R)
  naturality _ _ f :=
    (SC.barMap_comp (Tor.map f.hom).toFunctor _).symm.trans <|
      (congrArg SC.barMap (natural _ f).symm).trans (SC.barMap_comp ..)

def forget (r : ℕ) : total (ac (size r)) ⟶ GLChains r :=
  totalMap (π _)

lemma compare_forget (r : ℕ) : compare r ≫ forget r = torToGLChains r :=
  NatTrans.ext (funext fun _ => (SC.barMap_comp (embed (size r) _) (ActionCategory.π ..)).symm)

def compare_perm {r : ℕ} (σ : Perm (Rows r)) :
    Cx.HomotopyF (torPerm σ ≫ compare r) (compare r ≫ totalMap (reorder σ)) where
  app R := (SC.barPrism (twist σ R)).changeDiff (by rw [SC.barMap_comp, SC.barMap_comp]; rfl)
  naturality f _ x := (twist_natural σ f x).symm

public theorem tor_detect (G : Geometric F) (r : ℕ) :
    F.Detect (torToGLChains r) torPerm := by
  have w : F.Detect (forget r) (fun σ : Perm (Rows r) => totalMap (reorder σ)) := detect G _
  intro i
  refine (Detects.congr (F.map (compare r) i) (.id _) (F.qiso _ ?_ i) bijective_id ?_ ?_).mpr (w i)
  · exact fun R => SC.barMap_qiso (embed (size r) R)
  · intro x; rw [← F.map_comp_apply, compare_forget]; rfl
  · intro σ x; rw [← F.map_comp_apply, ← F.map_comp_apply, F.homotopic (compare_perm σ)]

lemma squares {r s : ℕ} (h : r ≤ s) :
    torToGLChains.{0} r ≫ Probe.steps glStep h = Probe.steps torStep h ≫ torToGLChains s := by
  induction h with
  | refl => simp
  | @step s h ih =>
    rw [Probe.steps_succ _ h, Probe.steps_succ _ h, ← Category.assoc, ih,
      Category.assoc, torToGLChains_step, Category.assoc]

/-- **Diagonal torus theorem**. -/
public theorem tor (G : Geometric F) : F.Weq telDiagonal := by
  intro i
  have eq (r) (x) : F.map telDiagonal i (F.map (intoTelTor r) i x) =
      F.map (intoTelGL r) i (F.map (torToGLChains r) i x) := by
    rw [← F.map_comp_apply, intoTelTor_telDiagonal, F.map_comp_apply]
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    intro z hz
    obtain ⟨r,x,rfl⟩ := (F.tel torStep i).surj z
    obtain ⟨s,h,e⟩ := (F.tel glStep i).eq_zero ((eq r x).symm.trans hz)
    rw [← F.map_comp_apply, squares, F.map_comp_apply] at e
    have k := (tor_detect G s i).vanish (F.map (torStep s) i)
      (by intros; rw [← F.map_comp_apply, torPerm_step]) e
    rw [← F.tel_comm torStep (Nat.le.step h), Probe.steps_succ _ h, F.map_comp_apply, k, map_zero]
  · intro z
    obtain ⟨r,y,rfl⟩ := (F.tel glStep i).surj z
    obtain ⟨x,rfl⟩ := (tor_detect G r i).surj y
    exact ⟨_, eq r x⟩

end Diagonal
end OAI.NumberTheory.Transcendence.MixedTate.DAK
