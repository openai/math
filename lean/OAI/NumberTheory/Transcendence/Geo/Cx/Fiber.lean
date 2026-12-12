module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Ops
public import OAI.NumberTheory.Transcendence.Geo.Cx.Exact
import Mathlib.Tactic.Abel

/-!
# Homotopy and fiber

* `Homotopy f g`: sd + ds = f - g.
* `fiber f`: degree i is X^i × Y^(i-1), d(x,y)=(dx,fx-dy).
* `fiber.π`, `fiber.ι`: maps in
  0 → Y[-1] → fiber → X → 0.
* `fiber.δ` has sign minus: y ↦ (0,-y). The LES
  `fiber.les`: ... H fiber → H X → H Y → H fiber ...
  is therefore compatible with the short exact sequence LES for
  an exact sequence 0 → W → X → Y → 0 via the natural quasi-iso
  `ShortExact.toFiber` from W to fiber.
* For a scalar `R`, the fiber has a scalar structure when f is linear.
  Use `letI : Fact (f.Linear R) := ⟨...⟩` to activate.
* `fiber.lift` maps to a fiber given a nullhomotopy.
  `fiber.map` between fibers from a commutative square.
  `fiber.pairingLeft`, `fiber.pairingRight` take compatible pairings
  to pairings on fibers in the target and in one slot.

Use `fiber.fst`, `fiber.snd`, `fiber.mk`. Often `ext <;> simp` works.
For some goals involving reindex try `simp [← Hom.comm]` to normalize
d after maps (thus absorbing reindex).
-/

@[expose] public section
noncomputable section

universe u v w u' v'
open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {Z : Cx.{w}} {X' : Cx.{u'}} {Y' : Cx.{v'}}
  {i j k : ℤ} {R S : Type*} [Ring R] [Ring S]

-- Further reindexing normalization.

@[simp] lemma prod.fst_reindex (h : i=j) (x : (X.prod Y).E i) :
    fst ((X.prod Y).reindex h x) = X.reindex h (fst x) := by subst j; rfl
@[simp] lemma prod.snd_reindex (h : i=j) (x : (X.prod Y).E i) :
    snd ((X.prod Y).reindex h x) = Y.reindex h (snd x) := by subst j; rfl
@[simp] lemma pi.eval_reindex {ι : Type*} {X : ι → Cx} (h : i=j) (x : (pi X).E i) (a : ι) :
    eval a ((pi X).reindex h x) = (X a).reindex h (eval a x) := by subst j; rfl
@[simp] lemma single.val_reindex {A : Type*} [AddCommGroup A]
    (h : i=j) (x : (single k A).E i) : val ((single k A).reindex h x) = val x := by
  subst j; rfl

/-! ## Homotopy -/

/-- A cochain homotopy: sd + ds = f - g. -/
structure Homotopy (f g : X ⟶ₖ Y) where
  s (i : ℤ) : X.E i →+ Y.E (i-1)
  s_d {i j : ℤ} (h : i+1=j) (x : X.E i) :
    s j (X.d h x) = Y.reindex (by omega) (f.f i x - g.f i x) - Y.d (by omega) (s i x)

namespace Homotopy
variable {f g t : X ⟶ₖ Y}

@[ext]
lemma ext {H K : Homotopy f g} (h : ∀ i x, H.s i x = K.s i x) : H = K := by
  cases H; cases K; congr
  exact funext fun i => AddMonoidHom.ext (h i)

@[simp] lemma s_reindex (H : Homotopy f g) (h : i=j) (x : X.E i) :
    H.s j (X.reindex h x) = Y.reindex (by omega) (H.s i x) := by subst j; rfl

lemma equation (H : Homotopy f g) (h : i+1=j) (x : X.E i) :
    Y.d (sub_add_cancel i 1) (H.s i x) + Y.reindex (by omega) (H.s j (X.d h x))
      = f.f i x - g.f i x := by
  rw [H.s_d, map_sub, reindex_reindex, reindex_refl, reindex_d, add_sub_cancel]

lemma H_eq (H : Homotopy f g) (i : ℤ) : f.H i = g.H i := by
  apply H_ext
  intro x hx
  rw [f.H_cl hx, g.H_cl hx, cl_eq_cl (hx.map f) (hx.map g), ← H.equation rfl, hx.d_zero]
  simp

def ofEq (h : f = g) : Homotopy f g where
  s _ := 0
  s_d _ _ := by simp [h]

@[simp] lemma ofEq_s (h : f = g) : (ofEq h).s i = 0 := rfl

def symm (H : Homotopy f g) : Homotopy g f where
  s i := -H.s i
  s_d _ _ := by simp [H.s_d]; abel

@[simp] lemma symm_s (H : Homotopy f g) : H.symm.s i = -H.s i := rfl

def trans (H : Homotopy f g) (K : Homotopy g t) : Homotopy f t where
  s i := H.s i + K.s i
  s_d _ _ := by simp [H.s_d, K.s_d]; abel

@[simp] lemma trans_s (H : Homotopy f g) (K : Homotopy g t) :
    (H.trans K).s i = H.s i + K.s i := rfl

def pre (H : Homotopy f g) (a : Z ⟶ₖ X) : Homotopy (f.comp a) (g.comp a) where
  s i := (H.s i).comp (a.f i)
  s_d _ _ := by
    simp only [AddMonoidHom.comp_apply, Hom.comp_f]
    rw [← a.comm, H.s_d]

def post (H : Homotopy f g) (b : Y ⟶ₖ Z) : Homotopy (b.comp f) (b.comp g) where
  s i := (b.f _).comp (H.s i)
  s_d _ _ := by simp [H.s_d]

@[simp] lemma pre_s (H : Homotopy f g) (a : Z ⟶ₖ X) :
    (H.pre a).s i = (H.s i).comp (a.f i) := rfl
@[simp] lemma post_s (H : Homotopy f g) (b : Y ⟶ₖ Z) :
    (H.post b).s i = (b.f _).comp (H.s i) := rfl

def Linear (H : Homotopy f g) (R : Type*) [Ring R] [X.Scalar R] [Y.Scalar R] : Prop :=
  ∀ i (r : R) x, H.s i (r • x) = r • H.s i x

end Homotopy

lemma acyclic_of_homotopy (H : Homotopy (Hom.id X) 0) : X.Acyclic := by
  intro i
  have e := H.H_eq i
  rw [Hom.id_H, Hom.zero_H] at e
  have h (a : X.H i) : a = 0 := DFunLike.congr_fun e a
  exact ⟨fun a b => (h a).trans (h b).symm⟩

/-! ## Fiber of a map -/

/-- Cochain fiber. Differential: (dx, fx - dy). -/
@[implicit_reducible]
def fiber (f : X ⟶ₖ Y) : Cx where
  E i := .of (X.E i × Y.E (i-1))
  d {i j} h := {
    toFun := fun (x,y) => (X.d h x, Y.reindex (by omega) (f.f i x) - Y.d (by omega) y)
    map_zero' := by ext <;> simp
    map_add' := by intros; ext <;> simp; abel }
  d_d _ _ _ := by ext <;> simp [← Hom.comm]

namespace fiber

variable {f : X ⟶ₖ Y}

def fst : (fiber f).E i →+ X.E i := AddMonoidHom.fst _ _
def snd : (fiber f).E i →+ Y.E (i-1) := AddMonoidHom.snd _ _

def mk (x : X.E i) (y : Y.E (i-1)) : (fiber f).E i := (x,y)
@[simp] lemma fst_mk (x : X.E i) (y : Y.E (i-1)) : fst (mk (f := f) x y) = x := rfl
@[simp] lemma snd_mk (x : X.E i) (y : Y.E (i-1)) : snd (mk (f := f) x y) = y := rfl
@[simp] lemma mk_eta (x : (fiber f).E i) : mk (fst x) (snd x) = x := rfl

@[ext] lemma ext {x y : (fiber f).E i} (h : fst x = fst y) (k : snd x = snd y) : x = y :=
  Prod.ext h k

@[simp] lemma fst_d (h : i+1=j) (x : (fiber f).E i) :
    fst ((fiber f).d h x) = X.d h (fst x) := rfl
@[simp] lemma snd_d (h : i+1=j) (x : (fiber f).E i) :
    snd ((fiber f).d h x) = Y.reindex (by omega) (f.f i (fst x)) - Y.d (by omega) (snd x) := rfl

@[simp] lemma fst_reindex (h : i=j) (x : (fiber f).E i) :
    fst ((fiber f).reindex h x) = X.reindex h (fst x) := by subst j; rfl
@[simp] lemma snd_reindex (h : i=j) (x : (fiber f).E i) :
    snd ((fiber f).reindex h x) = Y.reindex (by omega) (snd x) := by subst j; rfl

section
variable [X.Scalar R] [Y.Scalar R] [hf : Fact (f.Linear R)]

instance : (fiber f).Scalar R where
  inst i := inferInstanceAs (Module R (X.E i × Y.E (i-1)))
  d_smul {i j} h r x := by
    apply Prod.ext
    · exact d_smul ..
    · change Y.reindex _ (f.f i (r • fst x)) - Y.d _ (r • snd x) = r • snd ((fiber f).d h x)
      rw [hf.out, d_smul, reindex_smul, ← smul_sub]
      rfl

@[simp] lemma fst_smul (r : R) (x : (fiber f).E i) : fst (r • x) = r • fst x := rfl
@[simp] lemma snd_smul (r : R) (x : (fiber f).E i) : snd (r • x) = r • snd x := rfl

end

instance [Subsingleton (X.E i)] [Subsingleton (Y.E (i-1))] :
    Subsingleton ((fiber f).E i) :=
  ⟨fun _ _ => ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

lemma isGE {b c : ℤ} (hx : X.IsGE b) (hy : Y.IsGE c) : (fiber f).IsGE (min b (c+1)) := by
  intro i hi
  have := hx i (by omega)
  have := hy (i-1) (by omega)
  infer_instance

lemma boundedBelow (hx : X.BoundedBelow) (hy : Y.BoundedBelow) : (fiber f).BoundedBelow := by
  obtain ⟨_,h⟩ := hx
  obtain ⟨_,k⟩ := hy
  exact ⟨_, isGE h k⟩

lemma cycle_iff (x : (fiber f).E i) :
    (fiber f).Cycle x ↔ X.Cycle (fst x) ∧ f.f i (fst x) = Y.d (sub_add_cancel i 1) (snd x) := by
  rw [Cycle, OAI.NumberTheory.Transcendence.Cx.fiber.ext_iff, fst_d, snd_d, map_zero, map_zero, sub_eq_zero,
    ← (bijective_reindex (X := Y) (add_sub_cancel_right i 1)).1.eq_iff, reindex_d,
    reindex_reindex, reindex_refl]
  rfl

@[simp] lemma cycle_mk (x : X.E i) (y : Y.E (i-1)) :
    (fiber f).Cycle (mk x y) ↔ X.Cycle x ∧ f.f i x = Y.d (sub_add_cancel i 1) y :=
  cycle_iff _

def π (f : X ⟶ₖ Y) : fiber f ⟶ₖ X where
  f _ := fst
  comm _ _ := rfl

@[simp] lemma π_f : (π f).f i = fst := rfl

@[simp] lemma cycle_fst {x : (fiber f).E i} (hx : (fiber f).Cycle x) : X.Cycle (fst x) :=
  hx.map (π f)

def homotopy (f : X ⟶ₖ Y) : Homotopy (f.comp (π f)) 0 where
  s _ := snd
  s_d _ _ := by simp

@[simp] lemma homotopy_s : (homotopy f).s i = snd := rfl

/-- Universal map from a map and a nullhomotopy. -/
def lift (a : Z ⟶ₖ X) (H : Homotopy (f.comp a) 0) : Z ⟶ₖ fiber f where
  f i := (a.f i).prod (H.s i)
  comm h x := by
    change (fiber f).d h (mk (a.f _ x) (H.s _ x)) = mk _ _
    ext <;> simp [H.s_d]

@[simp] lemma fst_lift (a : Z ⟶ₖ X) (H : Homotopy (f.comp a) 0) (z : Z.E i) :
    fst ((lift a H).f i z) = a.f i z := rfl
@[simp] lemma snd_lift (a : Z ⟶ₖ X) (H : Homotopy (f.comp a) 0) (z : Z.E i) :
    snd ((lift a H).f i z) = H.s i z := rfl
@[simp] lemma π_lift (a : Z ⟶ₖ X) (H : Homotopy (f.comp a) 0) :
    (π f).comp (lift a H) = a := rfl

def ι (f : X ⟶ₖ Y) : Y.shift (-1) ⟶ₖ fiber f where
  f _ := (0 : _ →+ _).prod ((Y.reindex (by omega)).comp shift.val)
  comm h x := by
    change (fiber f).d h (mk 0 (Y.reindex (by omega) (shift.val x))) =
      mk 0 (Y.reindex (by omega) (shift.val ((Y.shift (-1)).d h x)))
    ext <;> simp

@[simp] lemma ι_f_apply (y : (Y.shift (-1)).E i) :
    (ι f).f i y = mk 0 (Y.reindex (by omega) (shift.val y)) := rfl
@[simp] lemma π_ι : (π f).comp (ι f) = 0 := rfl

lemma shortExact (f : X ⟶ₖ Y) : ShortExact (ι f) (π f) where
  inj i := by
    intro x y h
    rw [ι_f_apply, ι_f_apply] at h
    exact shift.ext ((bijective_reindex (by omega : i + -1 = i - 1)).1 (congrArg snd h))
  exact i z := by
    constructor
    · intro hz
      exact ⟨shift.mk (by omega) (snd z), ext hz.symm (by simp)⟩
    · rintro ⟨_,rfl⟩; rfl
  surj _ x := ⟨mk x 0,rfl⟩

section
variable [X.Scalar R] [Y.Scalar R] [Fact (f.Linear R)]

@[simp] lemma linear_π : (π f).Linear R := fun _ _ _ => rfl
@[simp] lemma linear_ι : (ι f).Linear R := by intro i r x; ext <;> simp

lemma linear_lift [Z.Scalar R] {a : Z ⟶ₖ X} {H : Homotopy (f.comp a) 0}
    (ha : a.Linear R) (hH : H.Linear R) : (lift a H).Linear R :=
  fun i r x => ext (ha i r x) (hH i r x)

end

/-! ## Fiber maps -/

variable {g : X' ⟶ₖ Y'}

/-- Map induced by a commutative square. -/
def map (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (w : g.comp a = b.comp f) :
    fiber f ⟶ₖ fiber g where
  f i := (a.f i).prodMap (b.f (i-1))
  comm h x := by
    change (fiber g).d h (mk (a.f _ (fst x)) (b.f _ (snd x))) =
      mk (a.f _ (fst _)) (b.f _ (snd _))
    ext
    · simp
    · have e := congrArg (fun t => t.f _ (fst x)) w
      simp at e
      simp [e]

section
variable (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (w : g.comp a = b.comp f)

@[simp] lemma fst_map (x : (fiber f).E i) :
    fst ((map a b w).f i x) = a.f i (fst x) := rfl
@[simp] lemma snd_map (x : (fiber f).E i) :
    snd ((map a b w).f i x) = b.f _ (snd x) := rfl

@[simp] lemma π_map : (π g).comp (map a b w) = a.comp (π f) := rfl
@[simp] lemma map_ι : (map a b w).comp (ι f) = (ι g).comp (b.shift _) := by
  ext <;> first | rfl | simp

variable [X.Scalar R] [Y.Scalar R] [Fact (f.Linear R)]

lemma semilinear_map [X'.Scalar S] [Y'.Scalar S] [Fact (g.Linear S)]
    {σ : R →+* S} (ha : a.Semilinear σ) (hb : b.Semilinear σ) :
    (map a b w).Semilinear σ :=
  fun _ _ _ => ext (ha ..) (hb ..)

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

/-! ## Fiber sequence -/

/-- The connecting map from the shifted short exact sequence is f. -/
lemma shortExact_δ (f : X ⟶ₖ Y) (h : i+1=j) (x : X.H i) :
    shift.HEquiv Y (by omega) ((shortExact f).δ h x) = f.H i x := by
  obtain ⟨x,hx,rfl⟩ := cl_surj x
  let y : (Y.shift (-1)).E j := shift.mk (by omega) (f.f i x)
  have e : (ι f).f j y = (fiber f).d h (mk x 0) := by
    ext
    · simp [hx.d_zero]
    · simp [y]
  have d : (shortExact f).δ h (X.cl x) = (Y.shift (-1)).cl y :=
    (shortExact f).δ_cl h e
  rw [d, shift.HEquiv_cl _ ((shortExact f).cycle_of_lift h e)]
  simp [y,hx]

/-- Boundary: y ↦ (0,-y). -/
def δ (f : X ⟶ₖ Y) ⦃i j : ℤ⦄ (h : i+1=j) : Y.H i →+ (fiber f).H j :=
  ((ι f).H j).comp (-(shift.HEquiv Y (by omega)).symm.toAddMonoidHom)

lemma δ_HEquiv (h : i+1=j) (y : (Y.shift (-1)).H j) :
    δ f h (shift.HEquiv Y (by omega) y) = -((ι f).H j y) := by
  simp [δ]

lemma δ_cl (h : i+1=j) {y : Y.E i} (hy : Y.Cycle y) :
    δ f h (Y.cl y) = (fiber f).cl (mk 0 (-Y.reindex (by omega) y)) := by
  rw [δ, AddMonoidHom.comp_apply, AddMonoidHom.neg_apply, AddEquiv.coe_toAddMonoidHom,
    shift.HEquiv_symm_cl _ hy, ← cl_neg (by simp [hy])]
  rw [Hom.H_cl _ (by simp [hy])]
  simp

lemma cycle_δ_mk (h : i+1=j) {y : Y.E i} (hy : Y.Cycle y) :
    (fiber f).Cycle (i := j) (mk 0 (-Y.reindex (by omega) y)) := by
  simp [hy.d_zero]

lemma les (f : X ⟶ₖ Y) : LES (π f).H f.H (δ f) where
  left i j h x := by
    rw [(shortExact f).exact_mid j]
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨shift.HEquiv Y (by omega) (-y), by rw [δ_HEquiv, map_neg, neg_neg]⟩
    · rintro ⟨y,rfl⟩; exact ⟨_, rfl⟩
  mid i x := by
    rw [← shortExact_δ f rfl, AddEquiv.map_eq_zero_iff, (shortExact f).exact_right]
  right i j h y := by
    obtain ⟨y,rfl⟩ := (shift.HEquiv Y (by omega : j + -1 = i)).surjective y
    rw [δ_HEquiv, neg_eq_zero, (shortExact f).exact_left h]
    simp_rw [Set.mem_range, ← shortExact_δ f h, EmbeddingLike.apply_eq_iff_eq]

lemma acyclic_iff : (fiber f).Acyclic ↔ f.Qiso := (les f).bijective_g_iff.symm

lemma naturality (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (w : g.comp a = b.comp f)
    (h : i+1=j) (y : Y.H i) :
    δ g h (b.H i y) = (map a b w).H j (δ f h y) := by
  obtain ⟨y,hy,rfl⟩ := cl_surj y
  rw [b.H_cl hy, δ_cl h (hy.map b), δ_cl h hy, Hom.H_cl _ (cycle_δ_mk h hy)]
  congr 1
  ext <;> simp

lemma maps (a : X ⟶ₖ X') (b : Y ⟶ₖ Y') (w : g.comp a = b.comp f) :
    (les f).Maps (les g) (map a b w).H a.H b.H where
  comm_f _ := by rw [← Hom.comp_H, ← Hom.comp_H, π_map]
  comm_g _ := by rw [← Hom.comp_H, ← Hom.comp_H, w]
  comm_δ _ _ h := AddMonoidHom.ext (naturality a b w h)

lemma qiso_map {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'} (w : g.comp a = b.comp f)
    (ha : a.Qiso) (hb : b.Qiso) : (map a b w).Qiso :=
  (maps a b w).left ha hb

lemma δ_smul [X.Scalar R] [Y.Scalar R] [Fact (f.Linear R)] (h : i+1=j) (r : R) (y : Y.H i) :
    δ f h (r • y) = r • δ f h y := by
  obtain ⟨y,rfl⟩ := (shift.HEquiv Y (by omega : j + -1 = i)).surjective y
  rw [← shift.HEquiv_smul, δ_HEquiv, δ_HEquiv, linear_ι.H_smul, smul_neg]

end fiber

namespace ShortExact
open fiber
variable {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z}

/-- Comparison to the fiber. -/
def toFiber (s : ShortExact f g) : X ⟶ₖ fiber g :=
  lift f (Homotopy.ofEq s.comp_eq_zero)

@[simp] lemma toFiber_f_apply (s : ShortExact f g) (x : X.E i) :
    s.toFiber.f i x = fiber.mk (f.f i x) 0 := rfl

@[simp] lemma π_toFiber (s : ShortExact f g) : (π g).comp s.toFiber = f := rfl

lemma linear_toFiber [X.Scalar R] [Y.Scalar R] [Z.Scalar R] [Fact (g.Linear R)]
    (s : ShortExact f g) (hf : f.Linear R) : s.toFiber.Linear R := by
  intro i r x; ext <;> simp [hf.map_smul]

lemma toFiber_δ (s : ShortExact f g) (h : i+1=j) (z : Z.H i) :
    s.toFiber.H j (s.δ h z) = fiber.δ g h z := by
  obtain ⟨y,x,e,rfl⟩ := s.lift_class h z
  have hx := s.cycle_of_lift h e
  have hz := s.cycle_g_of_lift h e
  rw [fiber.δ_cl h hz, s.δ_cl h e, Hom.H_cl _ hx,
    cl_eq_cl (hx.map _) (cycle_δ_mk h hz), bdry_iff h]
  exact ⟨fiber.mk y 0, by ext <;> simp [e]⟩

lemma qiso_toFiber (s : ShortExact f g) : s.toFiber.Qiso := by
  have m : s.les.Maps (fiber.les g) s.toFiber.H (Hom.id Y).H (Hom.id Z).H :=
    { comm_f := by intro; rw [← Hom.comp_H, ← Hom.comp_H, π_toFiber, Hom.id_comp]
      comm_g := by simp
      comm_δ := by intro i j h; ext; simp [s.toFiber_δ] }
  exact m.left Hom.qiso_id Hom.qiso_id

end ShortExact

/-! ## One-sided pairings -/

namespace fiber

variable {f : X ⟶ₖ Y} {g : X' ⟶ₖ Y'}

/-- Given pairings compatible with arrows on the first input and output,
pair on fibers in those slots. -/
def pairingLeft (p : Pairing X Z X') (q : Pairing Y Z Y')
    (m : p.Maps q f (Hom.id Z) g) : Pairing (fiber f) Z (fiber g) where
  f h := biAdd
    (fun x z => mk (p.f h (fst x) z) (q.f (by omega) (snd x) z))
    (by intros; ext <;> simp) (by intros; ext <;> simp)
  leibniz {i j k i' j' k'} h hi hj hk x z := by
    ext
    · simp; rw [p.leibniz h hi hj]
    · simp
      rw [q.leibniz _ (by omega : i-1+1=i'-1) hj, m, sign_sub_one]
      simp
      abel

section
variable (p : Pairing X Z X') (q : Pairing Y Z Y') (m : p.Maps q f (Hom.id Z) g)

@[simp] lemma fst_pairingLeft (h : i+j=k) (x : (fiber f).E i) (z : Z.E j) :
    fst ((pairingLeft p q m).f h x z) = p.f h (fst x) z := rfl

@[simp] lemma snd_pairingLeft (h : i+j=k) (x : (fiber f).E i) (z : Z.E j) :
    snd ((pairingLeft p q m).f h x z) = q.f (by omega) (snd x) z := rfl

lemma pairingLeft_δ {i' k' : ℤ} (hi : i+1=i') (hk : k+1=k') (h : i+j=k)
    (y : Y.H i) (z : Z.H j) :
    (pairingLeft p q m).H (by omega) (δ f hi y) z = δ g hk (q.H h y z) := by
  obtain ⟨y,hy,rfl⟩ := cl_surj y
  obtain ⟨z,hz,rfl⟩ := cl_surj z
  rw [δ_cl hi hy, Pairing.H_cl _ _ (cycle_δ_mk hi hy) hz,
    q.H_cl h hy hz, δ_cl hk (q.cycle h hy hz)]
  congr 1
  ext <;> simp

lemma bilinear_pairingLeft [X.Scalar R] [Y.Scalar R] [Z.Scalar R] [X'.Scalar R] [Y'.Scalar R]
    [Fact (f.Linear R)] [Fact (g.Linear R)] (hp : p.Bilinear R) (hq : q.Bilinear R) :
    (pairingLeft p q m).Bilinear R := by
  constructor <;> intro i j k h r x z <;> ext <;> simp
  · rw [hp.left]
  · rw [hq.left]
  · rw [hp.right]
  · rw [hq.right]

end

/-- Right fiber analogue. -/
def pairingRight (p : Pairing Z X X') (q : Pairing Z Y Y')
    (m : p.Maps q (Hom.id Z) f g) : Pairing Z (fiber f) (fiber g) :=
  (pairingLeft p.flip q.flip m.flip).flip

section
variable (p : Pairing Z X X') (q : Pairing Z Y Y') (m : p.Maps q (Hom.id Z) f g)

@[simp] lemma fst_pairingRight (h : i+j=k) (z : Z.E i) (x : (fiber f).E j) :
    fst ((pairingRight p q m).f h z x) = p.f h z (fst x) := by
  simp [pairingRight, mul_comm i j]

@[simp] lemma snd_pairingRight (h : i+j=k) (z : Z.E i) (x : (fiber f).E j) :
    snd ((pairingRight p q m).f h z x) = sign i • q.f (by omega) z (snd x) := by
  simp [pairingRight, sub_mul, mul_comm i j, sign_sub, mul_smul]

lemma pairingRight_δ {j' k' : ℤ} (hj : j+1=j') (hk : k+1=k') (h : i+j=k)
    (z : Z.H i) (y : Y.H j) :
    (pairingRight p q m).H (by omega) z (δ f hj y) = sign i • δ g hk (q.H h z y) := by
  subst j'
  rw [pairingRight, Pairing.flip_H_apply,
    pairingLeft_δ _ _ _ _ hk ((add_comm j i).trans h), Pairing.flip_H_apply,
    mul_add, mul_one, sign_add, mul_comm i j, mul_comm (sign (j*i)),
    mul_smul, map_zsmul, sign_smul_sign_smul]

lemma bilinear_pairingRight [X.Scalar R] [Y.Scalar R] [Z.Scalar R] [X'.Scalar R] [Y'.Scalar R]
    [Fact (f.Linear R)] [Fact (g.Linear R)] (hp : p.Bilinear R) (hq : q.Bilinear R) :
    (pairingRight p q m).Bilinear R :=
  (bilinear_pairingLeft p.flip q.flip m.flip hp.flip hq.flip).flip

end
end fiber
end OAI.NumberTheory.Transcendence.Cx
