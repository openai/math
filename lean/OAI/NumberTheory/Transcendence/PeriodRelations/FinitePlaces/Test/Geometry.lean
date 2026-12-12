module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Test.Basic
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Gm
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
public import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Compactification
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-!
# Geometry of the standard test

Product decomposition over any base. Two explicit affine charts on J.
The coordinates of J are those of a complementary pair of lines via
the projector onto the first along the second; see `JPt`. On the first
chart the lines have generators (x,1), (1−xb,−b).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Test
open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

variable {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  {m n m' n' : ℕ} {s : (Sp R).pt A}

@[simp] lemma ptEquiv_map (x : (shape R m n).obj.pt s) (f : A →+* B) :
    ptEquiv m n _ (x.map f) = (ptEquiv m n s x).map f :=
  read_map ..

@[simp] lemma ptEquiv_cart (σ : S →+* R) (x : (shape R m n).obj.pt s) :
    ptEquiv m n _ ((shapeCart σ m n).pt x) = ptEquiv m n s x :=
  read_shapeCart ..

lemma comm_of_pt {X Y : SchFT R} {X' Y' : SchFT S} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {u : Sp R ⟶ Sp S} {a : Cart u X X'} {b : Cart u Y Y'}
    (h : ∀ {A : Type} [CommRing A] {s : (Sp R).pt A} (x : X.pt s),
      b.pt (f.pt x) = f'.pt (a.pt x)) : a.Comm b f f' := by
  apply Scheme.Hom.ext_pt
  intro A _ x
  rw [Scheme.pt.pt_comp, Scheme.pt.pt_comp]
  exact congrArg Subtype.val (h ⟨x, rfl⟩)

lemma exists_coord {X : SchFT R}
    (F : ∀ {A : Type} [CommRing A] {s : (Sp R).pt A}, X.pt s → ShapePt m n A)
    (h : ∀ {A B : Type} [CommRing A] [CommRing B] {s : (Sp R).pt A}
      (x : X.pt s) (f : A →+* B), F (x.map f) = (F x).map f) :
    ∃ g : X ⟶ (shape R m n).obj, ∀ {A : Type} [CommRing A] {s : (Sp R).pt A}
      (x : X.pt s), ptEquiv _ _ s (g.pt x) = F x := by
  obtain ⟨g, hg⟩ := SFT.exists_hom_of_pt
    (fun x => (ptEquiv _ _ _).symm (F x)) (by
      intro A B _ _ _ x f
      apply (ptEquiv _ _ _).injective
      rw [Equiv.apply_symm_apply, h, ptEquiv_map, Equiv.apply_symm_apply])
  exact ⟨g, fun x => by rw [hg, Equiv.apply_symm_apply]⟩

variable (R m n) in
def point : SFT.base (Sp R) ⟶ (shape R m n).obj :=
  (exists_coord (fun _ => ShapePt.base m n _) (by intros; rw [ShapePt.map_base])).choose

@[simp] lemma ptEquiv_point (m n : ℕ) (x : (SFT.base (Sp R)).pt s) :
    ptEquiv m n _ ((point R m n).pt x) = ShapePt.base m n A :=
  (exists_coord _ (by intros; rw [ShapePt.map_base])).choose_spec x

lemma comm_point (σ : R →+* S) (m n : ℕ) :
    (Cart.base _).Comm (shapeCart σ m n) (point S m n) (point R m n) := by
  apply comm_of_pt
  intro _ _ _ _
  apply (ptEquiv _ _ _).injective
  simp

/-! ### Product -/

def ShapePt.reindex (f : Fin m' → Fin m) (g : Fin n' → Fin n)
    (x : ShapePt m n A) : ShapePt m' n' A := ⟨x.j ∘ f, x.u ∘ g⟩

def reindex (R : Type) [CommRing R] (f : Fin m' → Fin m) (g : Fin n' → Fin n) :
    (shape R m n).obj ⟶ (shape R m' n').obj :=
  (exists_coord (fun x => (ptEquiv _ _ _ x).reindex f g)
    (by intros; rw [ptEquiv_map]; rfl)).choose

@[simp] lemma ptEquiv_reindex (f : Fin m' → Fin m) (g : Fin n' → Fin n)
    (x : (shape R m n).obj.pt s) :
    ptEquiv m' n' _ ((reindex R f g).pt x) = (ptEquiv m n _ x).reindex f g :=
  (exists_coord _ (by intros; rw [ptEquiv_map]; rfl)).choose_spec x

lemma comm_reindex (σ : R →+* S) (f : Fin m' → Fin m) (g : Fin n' → Fin n) :
    (shapeCart σ m n).Comm (shapeCart σ m' n') (reindex S f g) (reindex R f g) := by
  apply comm_of_pt
  intro _ _ _ _
  apply (ptEquiv _ _ _).injective
  simp

lemma point_reindex (f : Fin m' → Fin m) (g : Fin n' → Fin n) :
    point R m n ≫ reindex R f g = point R m' n' := by
  apply SFT.Hom.ext_pt
  intro _ _ _ _
  rw [pt_comp]
  apply (ptEquiv _ _ _).injective
  rw [ptEquiv_reindex, ptEquiv_point, ptEquiv_point]
  rfl

def ShapePt.addEquiv (m n m' n' : ℕ) :
    ShapePt (m + m') (n + n') A ≃ ShapePt m n A × ShapePt m' n' A where
  toFun x := (x.reindex (Fin.castAdd _) (Fin.castAdd _), x.reindex (Fin.natAdd _) (Fin.natAdd _))
  invFun p := ⟨Fin.append p.1.j p.2.j, Fin.append p.1.u p.2.u⟩
  left_inv x := by
    apply ShapePt.ext
    · funext i; cases i using Fin.addCases <;> simp [ShapePt.reindex]
    · funext i; cases i using Fin.addCases <;> simp [ShapePt.reindex]
  right_inv p := by
    apply Prod.ext <;> apply ShapePt.ext <;> funext <;> simp [ShapePt.reindex]

def shapeAdd (R : Type) [CommRing R] (m n m' n' : ℕ) :
    (shape R (m + m') (n + n')).obj ≅ (shape R m n).obj.prod (shape R m' n').obj :=
  let f := pair
    (reindex R (m' := m) (n' := n) (Fin.castAdd m') (Fin.castAdd n'))
    (reindex R (Fin.natAdd m) (Fin.natAdd n))
  have : IsIso f := by
    apply Hom.isIso_of_pt
    intro A _ s
    let e := (prodPtEquiv (shape R m n).obj (shape R m' n').obj s).trans
      (Equiv.prodCongr (ptEquiv _ _ _) (ptEquiv _ _ _))
    rw [← e.bijective.of_comp_iff']
    have he : e ∘ f.pt = (ShapePt.addEquiv m n m' n') ∘ ptEquiv _ _ s := by
      funext x
      change (ptEquiv _ _ _ ((fst _ _).pt (f.pt x)),
        ptEquiv _ _ _ ((snd _ _).pt (f.pt x))) = _
      unfold f
      rw [pair_pt, fst_pairPt, snd_pairPt, ptEquiv_reindex, ptEquiv_reindex]
      rfl
    rw [he]
    exact (ShapePt.addEquiv ..).bijective.comp (ptEquiv ..).bijective
  asIso f

lemma shapeAdd_hom (R : Type) [CommRing R] (m n m' n' : ℕ) :
    (shapeAdd R m n m' n').hom =
    pair (reindex R (Fin.castAdd m') (Fin.castAdd n')) (reindex R (Fin.natAdd m) (Fin.natAdd n)) :=
  rfl

lemma point_shapeAdd (R : Type) [CommRing R] (m n m' n' : ℕ) :
    point R _ _ ≫ (shapeAdd R m n m' n').hom = pair (point R m n) (point R m' n') := by
  rw [shapeAdd_hom, comp_pair, point_reindex, point_reindex]

lemma comm_shapeAdd (σ : R →+* S) (m n m' n' : ℕ) :
    (shapeCart σ _ _).Comm ((shapeCart σ m n).prod (shapeCart σ m' n'))
      (shapeAdd S m n m' n').hom (shapeAdd R m n m' n').hom :=
  (comm_reindex ..).pair (comm_reindex ..)

abbrev standardAdd (R : Type) [CommRing R] (r r' : ℕ) :
    (standard R (r+r')).obj ≅ (standard R r).obj.prod (standard R r').obj :=
  shapeAdd R r r r' r'

def shapeZero (R : Type) [CommRing R] : (shape R 0 0).obj ≅ base (Sp R) where
  hom := toBase _
  inv := point R 0 0
  inv_hom_id := Subsingleton.elim _ _
  hom_inv_id := by
    apply Hom.ext_pt
    intro A _ s x
    apply (ptEquiv _ _ _).injective
    exact ShapePt.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)

/-! ### Torus factor -/

lemma exists_shapeGm (R : Type) [CommRing R] :
    ∃ e : (shape R 0 1).obj ≅ Gm R,
      ∀ {A : Type} [CommRing A] {s : (Sp R).pt A} (x : (shape R 0 1).obj.pt s),
        Gm.ptEquiv s (e.hom.pt x) = (ptEquiv _ _ _ x).u 0 := by
  obtain ⟨f, hf⟩ := SFT.exists_hom_of_pt (X := (shape R 0 1).obj)
    (fun x => (Gm.ptEquiv _).symm ((ptEquiv _ _ _ x).u 0))
    (by
      intro _ _ _ _ _ x φ
      apply (Gm.ptEquiv _).injective
      rw [Gm.ptEquiv_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ptEquiv_map]
      rfl)
  have : IsIso f := Hom.isIso_of_pt _ (by
    intro A _ s
    let val (x : ShapePt 0 1 A) := x.u 0
    have bij : Function.Bijective val :=
      ⟨fun _ _ h => ShapePt.ext (funext fun i => Fin.elim0 i) (funext (Fin.forall_fin_one.mpr h)),
        fun a => ⟨⟨Fin.elim0, fun _ => a⟩, rfl⟩⟩
    rw [show f.pt = (Gm.ptEquiv s).symm ∘ val ∘ ptEquiv _ _ s from funext hf]
    exact (Gm.ptEquiv s).symm.bijective.comp (bij.comp (ptEquiv ..).bijective))
  refine ⟨asIso f, fun x => ?_⟩
  simp [hf]

def shapeGm (R : Type) [CommRing R] : (shape R 0 1).obj ≅ Gm R :=
  (exists_shapeGm R).choose

@[simp] lemma ptEquiv_shapeGm (x : (shape R 0 1).obj.pt s) :
    Gm.ptEquiv s ((shapeGm R).hom.pt x) = (ptEquiv _ _ _ x).u 0 :=
  (exists_shapeGm R).choose_spec x

lemma point_shapeGm (R : Type) [CommRing R] :
    point R _ _ ≫ (shapeGm R).hom = Gm.sectionOf 1 := by
  apply Hom.ext_pt
  intro _ _ _ _
  apply (Gm.ptEquiv _).injective
  rw [pt_comp, ptEquiv_shapeGm, ptEquiv_point, Gm.ptEquiv_sectionOf_pt, map_one]
  rfl

lemma comm_shapeGm (σ : R →+* S) :
    (shapeCart σ 0 1).Comm (Gm.cart _) (shapeGm S).hom (shapeGm R).hom := by
  apply comm_of_pt
  intro _ _ _ _
  apply (Gm.ptEquiv _).injective
  simp

def standardOne (R : Type) [CommRing R] :
    (standard R 1).obj ≅ (J R).obj.prod (Gm R) :=
  shapeAdd R 1 0 0 1 ≪≫ asIso (prodMap (𝟙 _) (shapeGm R).hom)

lemma point_standardOne (R : Type) [CommRing R] :
    point R 1 1 ≫ (standardOne R).hom = pair (point R 1 0) (Gm.sectionOf 1) := by
  rw [standardOne, Iso.trans_hom, asIso_hom]
  rw [← Category.assoc, point_shapeAdd R 1 0 0 1]
  apply prod_ext
  · simp
  · simp [point_shapeGm]

lemma comm_standardOne (σ : R →+* S) :
    (standardCart σ 1).Comm ((shapeCart σ 1 0).prod (Gm.cart _))
      (standardOne S).hom (standardOne R).hom :=
  (comm_shapeAdd σ 1 0 0 1).comp ((Cart.comm_id _).prodMap (comm_shapeGm σ))

/-! ### Geometry of J -/

def jPtEquiv (s : (Sp R).pt A) : (J R).obj.pt s ≃ JPt A :=
  (ptEquiv 1 0 s).trans {
    toFun := fun x => x.j 0
    invFun := fun x => ⟨fun _ => x, Fin.elim0⟩
    left_inv := fun _ => ShapePt.ext
      (funext (Fin.forall_fin_one.mpr rfl))
      (funext fun i => Fin.elim0 i)
    right_inv := fun _ => rfl
  }

lemma jPtEquiv_apply (x : (J R).obj.pt s) :
    jPtEquiv s x = (ptEquiv 1 0 s x).j 0 := rfl

@[simp] lemma jPtEquiv_map (x : (J R).obj.pt s) (f : A →+* B) :
    jPtEquiv _ (x.map f) = (jPtEquiv s x).map f := by
  rw [jPtEquiv_apply, ptEquiv_map]; rfl

@[simp] lemma jPtEquiv_cart (σ : S →+* R) (x : (J R).obj.pt s) :
    jPtEquiv _ ((shapeCart σ 1 0).pt x) = jPtEquiv s x :=
  by rw [jPtEquiv_apply, ptEquiv_cart]; rfl

namespace JPt

def swap (p : JPt A) : JPt A := ⟨p.b, p.a, 1 - p.t, by
  rw [sub_sub_cancel, mul_comm p.b, p.ab, mul_comm]⟩

@[simp] lemma swap_swap (p : JPt A) : p.swap.swap = p := by
  cases p; simp [swap]

def chart (x b : A) : JPt A :=
  ⟨x * (1 - x * b), b, x * b, by ring⟩

lemma map_swap (p : JPt A) (f : A →+* B) :
    p.swap.map f = (p.map f).swap := by simp [swap, JPt.map]

lemma map_chart (x b : A) (f : A →+* B) :
    (chart x b).map f = chart (f x) (f b) := by simp [chart, JPt.map]

lemma chart_inj {x b y c : A} (h : chart x b = chart y c) : x = y ∧ b = c := by
  have hb : b = c := congrArg JPt.b h
  subst c
  have ht : x * b = y * b := congrArg t h
  have ha : x * (1 - x * b) = y * (1 - y * b) := congrArg a h
  refine ⟨?_, rfl⟩
  linear_combination ha + (x + y) * ht

lemma chart_lift (p : JPt A) (h : IsCoprime p.b (1 - p.t)) :
    ∃ x b, chart x b = p := by
  obtain ⟨f, g, e⟩ := h
  let x := f * p.t + g * p.a
  have ht : x * p.b = p.t := by
    unfold x
    linear_combination p.t * e + g * p.ab
  refine ⟨x, p.b, JPt.ext ?_ rfl ht⟩
  change x * (1 - x * p.b) = p.a
  rw [ht]
  unfold x
  linear_combination p.a * e - f * p.ab

lemma chart_coprime (x b : A) : IsCoprime (chart x b).b (1 - (chart x b).t) :=
  ⟨x, 1, by simp [chart]⟩

private lemma coprime_left {a b : A} (h : IsUnit a) : IsCoprime a b := by
  obtain ⟨u, rfl⟩ := h
  exact ⟨↑(u⁻¹), 0, by simp⟩

lemma chart_cover [IsLocalRing A] (p : JPt A) :
    IsCoprime p.b (1 - p.t) ∨ IsCoprime p.swap.b (1 - p.swap.t) := by
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (sub_add_cancel (1 : A) p.t) with h|h
  · exact .inl (coprime_left h).symm
  · exact .inr (coprime_left (by simpa [swap] using h)).symm

lemma overlap (x b : A) :
    (IsCoprime (chart x b).swap.b (1 - (chart x b).swap.t)) ↔ IsUnit x := by
  simp only [chart, swap, sub_sub_cancel]
  constructor
  · rintro ⟨f,g,h⟩
    exact isUnit_iff_exists_inv.mpr ⟨f * (1 - x * b) + g * b, by linear_combination h⟩
  · rintro ⟨u, rfl⟩
    exact ⟨↑(u⁻¹), 1, by rw [← mul_assoc, Units.inv_mul, one_mul, one_mul, sub_add_cancel]⟩

lemma reflect [IsLocalRing A] (p : JPt A) (f : A →+* B) [IsLocalHom f]
    (h : IsCoprime (p.map f).b (1 - (p.map f).t)) :
    IsCoprime p.b (1 - p.t) := by
  rcases chart_cover p with h'|h'
  · exact h'
  obtain ⟨x,b,e⟩ := chart_lift _ h'
  rw [← swap_swap p, ← e] at h ⊢
  rw [map_swap, map_chart, overlap] at h
  rw [overlap]
  exact IsLocalHom.map_nonunit x h

end JPt

variable (R)

lemma exists_swap :
    ∃ f : (J R).obj ⟶ (J R).obj, ∀ {A : Type} [CommRing A] {s : (Sp R).pt A}
      (x : (J R).obj.pt s), jPtEquiv s (f.pt x) = (jPtEquiv s x).swap := by
  obtain ⟨f, hf⟩ := SFT.exists_hom_of_pt
    (fun x => (jPtEquiv (R := R) _).symm ((jPtEquiv _ x).swap))
    (by
      intro _ _ _ _ _ x g
      apply (jPtEquiv _).injective
      simp [JPt.map_swap])
  exact ⟨f, fun x => by rw [hf, Equiv.apply_symm_apply]⟩

def swap : (J R).obj ⟶ (J R).obj := (exists_swap R).choose

abbrev plane : SchFT R := (A1 R).prod (A1 R)

variable {R}

@[simp] lemma swap_pt (x : (J R).obj.pt s) :
    jPtEquiv s ((swap R).pt x) = (jPtEquiv s x).swap :=
  (exists_swap R).choose_spec _

lemma swap_swap (R : Type) [CommRing R] : swap R ≫ swap R = 𝟙 _ := by
  apply Hom.ext_pt
  intro _ _ _ _
  apply (jPtEquiv _).injective
  simp

instance : IsIso (swap R) := ⟨swap R, swap_swap R, swap_swap R⟩

lemma comm_swap (σ : R →+* S) :
    (shapeCart σ 1 0).Comm (shapeCart σ 1 0) (swap S) (swap R) := by
  apply comm_of_pt
  intro _ _ _ _
  apply (jPtEquiv _).injective
  simp

variable (R)

lemma exists_chart :
    ∃ f : plane R ⟶ (J R).obj, ∀ {A : Type} [CommRing A] {s : (Sp R).pt A}
      (x : (plane R).pt s), jPtEquiv s (f.pt x) = JPt.chart
        (A1.ptEquiv s ((fst _ _).pt x)) (A1.ptEquiv s ((snd _ _).pt x)) := by
  obtain ⟨f, hf⟩ := SFT.exists_hom_of_pt (X := plane R)
    (fun x => (jPtEquiv _).symm (JPt.chart (A1.ptEquiv _ ((fst _ _).pt x))
      (A1.ptEquiv _ ((snd _ _).pt x))))
    (by
      intro _ _ _ _ _ x g
      apply (jPtEquiv _).injective
      simp [JPt.map_chart])
  exact ⟨f, fun x => by rw [hf, Equiv.apply_symm_apply]⟩

def chart0 : plane R ⟶ (J R).obj := (exists_chart R).choose
def chart1 : plane R ⟶ (J R).obj := chart0 R ≫ swap R

variable {R}

@[simp] lemma chart0_pt (x : (plane R).pt s) :
    jPtEquiv s ((chart0 R).pt x) = JPt.chart
      (A1.ptEquiv s ((fst _ _).pt x)) (A1.ptEquiv s ((snd _ _).pt x)) :=
  (exists_chart R).choose_spec _

abbrev planeCart (u : Sp S ⟶ Sp R) : Cart u (plane S) (plane R) :=
  (A1.cart u).prod (A1.cart u)

lemma comm_chart0 (σ : R →+* S) :
    (planeCart _).Comm (shapeCart σ 1 0) (chart0 S) (chart0 R) := by
  apply comm_of_pt
  intro _ _ _ _
  apply (jPtEquiv _).injective
  simp [planeCart]

lemma comm_chart1 (σ : R →+* S) :
    (planeCart _).Comm (shapeCart σ 1 0) (chart1 S) (chart1 R) :=
  (comm_chart0 σ).comp (comm_swap σ)

def jRead (x : (J R).obj.X.pt A) : JPt A := (read x).j 0

lemma jRead_map (x : (J R).obj.X.pt A) (f : A →+* B) :
    jRead (x.map f) = (jRead x).map f := by
  rw [jRead, read_map]; rfl

lemma chart0_lift (x : (J R).obj.pt s) (h : IsCoprime (jPtEquiv s x).b (1 - (jPtEquiv s x).t)) :
    ∃ z, (chart0 R).pt z = x := by
  obtain ⟨a,b,e⟩ := JPt.chart_lift _ h
  refine ⟨pairPt ((A1.ptEquiv s).symm a) ((A1.ptEquiv s).symm b), (jPtEquiv s).injective ?_⟩
  simpa using e

lemma chart0_range (x : (J R).obj.X.pt A) :
    x ∈ Set.range (chart0 R).hom.pt ↔ IsCoprime (jRead x).b (1 - (jRead x).t) := by
  constructor
  · rintro ⟨y,rfl⟩
    have ht := chart0_pt (show (plane R).pt _ from ⟨y,rfl⟩)
    change jRead ((chart0 R).hom.pt y) = _ at ht
    rw [ht]
    exact JPt.chart_coprime ..
  · intro h
    obtain ⟨z,e⟩ := chart0_lift (show (J R).obj.pt _ from ⟨x,rfl⟩) h
    exact ⟨z.1, congrArg Subtype.val e⟩

instance chart0_mono : Mono (chart0 R).hom := by
  apply Scheme.Hom.mono_of_pt
  intro A _ x y e
  let s := (plane R).π.pt x
  have hy : (plane R).π.pt y = s := by
    unfold s
    rw [← (chart0 R).over, Scheme.pt.pt_comp, Scheme.pt.pt_comp, e]
  suffices h : (⟨x, rfl⟩ : (plane R).pt s) = ⟨y, hy⟩ from congrArg Subtype.val h
  have h : (chart0 R).pt (⟨x,rfl⟩ : (plane R).pt s) = (chart0 R).pt ⟨y,hy⟩ := Subtype.ext e
  have hh := congrArg (jPtEquiv s) h
  rw [chart0_pt, chart0_pt] at hh
  obtain ⟨h₁,h₂⟩ := JPt.chart_inj hh
  exact prod_pt_ext ((A1.ptEquiv s).injective h₁) ((A1.ptEquiv s).injective h₂)

lemma smooth_prod (X Y : SchFT R) [Smooth X.π] [Smooth Y.π] :
    Smooth (X.prod Y).π := by
  rw [← (X.fst Y).over]
  have : Smooth (X.fst Y).hom :=
    MorphismProperty.of_isPullback (P := @Smooth) (prod_pb X Y).flip inferInstance
  infer_instance

instance chart0_open : IsOpenImmersion (chart0 R).hom := by
  let f := (chart0 R).hom
  have : Smooth (f ≫ (J R).obj.π) := by
    unfold f
    rw [(chart0 R).over]
    exact smooth_prod _ _
  have : LocallyOfFinitePresentation f :=
    locallyOfFinitePresentation_of_comp_ft f (J R).obj.π
  refine f.isOpenImmersion_of_ptOs fun x => ?_
  rw [chart0_range]
  refine JPt.reflect _ (f.mapOs x) ?_
  rw [← jRead_map, ← Scheme.pt_ptOs]
  exact (chart0_range _).mp ⟨_, rfl⟩

instance chart1_open : IsOpenImmersion (chart1 R).hom := by
  change IsOpenImmersion ((chart0 R).hom ≫ (swap R).hom)
  infer_instance

lemma chart1_range (x : (J R).obj.X.pt A) :
    x ∈ Set.range (chart1 R).hom.pt ↔
      IsCoprime (jRead x).swap.b (1 - (jRead x).swap.t) := by
  have h : jRead ((swap R).hom.pt x) = (jRead x).swap :=
    swap_pt (show (J R).obj.pt _ from ⟨x,rfl⟩)
  rw [← h, ← chart0_range]
  have eq : (chart1 R).hom ≫ (swap R).hom = (chart0 R).hom :=
    congrArg SFT.Hom.hom (show chart1 R ≫ swap R = _ by simp [chart1, swap_swap])
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z, by rw [← Scheme.pt.pt_comp, eq]⟩
  · rintro ⟨z,e⟩
    exact ⟨z, (swap R).hom.pt_injective (by rw [← Scheme.pt.pt_comp, eq, e])⟩

lemma chart_cover (x : (J R).obj.X) :
    x ∈ Set.range (chart0 R).hom ∨ x ∈ Set.range (chart1 R).hom := by
  rcases JPt.chart_cover (jRead ((J R).obj.X.ptOs x)) with h|h
  · obtain ⟨z,e⟩ := (chart0_range _).mpr h
    exact .inl ⟨z.support, (congrArg Scheme.pt.support e).trans (by simp)⟩
  · obtain ⟨z,e⟩ := (chart1_range _).mpr h
    exact .inr ⟨z.support, (congrArg Scheme.pt.support e).trans (by simp)⟩

/-! Intersection of the two charts. -/

variable (R)
abbrev overlap : SchFT R := (Gm R).prod (A1 R)
def j0 : overlap R ⟶ plane R := prodMap (Gm.toA1 R) (𝟙 _)
variable {R}

instance j0_open : IsOpenImmersion (j0 R).hom := by unfold j0; infer_instance

lemma j0_lift (x : (plane R).pt s) :
    IsUnit (A1.ptEquiv _ ((fst _ _).pt x)) ↔ ∃ z, (j0 R).pt z = x := by
  constructor
  · rintro ⟨u,e⟩
    refine ⟨pairPt ((Gm.ptEquiv s).symm u) ((snd _ _).pt x), ?_⟩
    simp [j0]
    apply prod_pt_ext
    · apply (A1.ptEquiv _).injective
      simp [e]
    · simp
  · rintro ⟨z,rfl⟩
    simp [j0]

lemma overlap_range (x : (plane R).X.pt A) :
    (chart0 R).hom.pt x ∈ Set.range (chart1 R).hom.pt ↔
    x ∈ Set.range (j0 R).hom.pt := by
  let s := (plane R).π.pt x
  let z : (plane R).pt s := ⟨x,rfl⟩
  rw [chart1_range, show jRead ((chart0 R).hom.pt x) = _ from chart0_pt z, JPt.overlap, j0_lift]
  constructor
  · rintro ⟨y,e⟩
    exact ⟨_, congrArg Subtype.val e⟩
  · rintro ⟨y,e⟩
    have h : (overlap R).π.pt y = s := by
      rw [← (j0 R).over, Scheme.pt.pt_comp, e]
    exact ⟨⟨y,h⟩, Subtype.ext e⟩

variable (R)

lemma exists_j1 : ∃ f : overlap R ⟶ plane R, j0 R ≫ chart0 R = f ≫ chart1 R := by
  obtain ⟨f,e⟩ := (chart1 R).hom.lifts_of_pt ((j0 R).hom ≫ (chart0 R).hom) (by
    intro _ _ z
    rw [Scheme.pt.pt_comp, overlap_range]
    exact ⟨_, rfl⟩)
  refine ⟨⟨f, ?_⟩, SFT.Hom.ext e.symm⟩
  rw [← (chart1 R).over, ← Category.assoc, e, Category.assoc, (chart0 R).over, (j0 R).over]

def j1 : overlap R ⟶ plane R := (exists_j1 R).choose

lemma chart_comm : j0 R ≫ chart0 R = j1 R ≫ chart1 R :=
  (exists_j1 R).choose_spec

lemma chart_pb : IsPullback (j0 R).hom (j1 R).hom (chart0 R).hom (chart1 R).hom := by
  have w : _ ≫ _ = _ ≫ _ := congrArg SFT.Hom.hom (chart_comm R)
  refine IsPullback.of_pt w (fun e _ => (j0 R).hom.pt_injective e) ?_
  intro _ _ x y e
  obtain ⟨z,rfl⟩ := (overlap_range _).mp ⟨_,e.symm⟩
  refine ⟨z,rfl, (chart1 R).hom.pt_injective ?_⟩
  rw [← Scheme.pt.pt_comp, ← w, Scheme.pt.pt_comp, e]

instance j1_open : IsOpenImmersion (j1 R).hom :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (chart_pb R) inferInstance

variable {R}

abbrev overlapCart (u : Sp S ⟶ Sp R) : Cart u (overlap S) (overlap R) :=
  (Gm.cart u).prod (A1.cart u)

lemma comm_j0 (u : Sp S ⟶ Sp R) :
    (overlapCart u).Comm (planeCart u) (j0 S) (j0 R) :=
  (Gm.cart_comm_toA1 u).prodMap (Cart.comm_id _)

lemma comm_j1 (σ : R →+* S) :
    (overlapCart (Sp.map σ)).Comm (planeCart _) (j1 S) (j1 R) := by
  have h := (comm_j0 _).comp (comm_chart0 σ)
  rw [chart_comm S, chart_comm R] at h
  apply (cancel_mono (chart1 R).hom).mp
  have k := comm_chart1 σ
  unfold SFT.Cart.Comm at h k
  rw [Category.assoc, Category.assoc, ← k, ← Category.assoc]
  exact h

lemma point_chart0 (R : Type) [CommRing R] :
    pair (A1.sectionOf 0) (A1.sectionOf 0) ≫ chart0 R = point R 1 0 := by
  apply Hom.ext_pt
  intro _ _ _ _
  apply (jPtEquiv _).injective
  simp
  rw [jPtEquiv_apply, ptEquiv_point]
  simp [JPt.chart, ShapePt.base, JPt.base]

/-! ## Smoothness -/

open Scheme.Hom

private def dim (X : SchFT R) (d : ℕ) : Prop :=
  Smooth X.π ∧ ∀ x, X.π.rdim x = d

variable {X Y : SchFT R} {d₁ d₂ : ℕ}

private lemma dim_pull (f : X ⟶ Y) [Etale f.hom] (h : dim Y d₁) : dim X d₁ := by
  have := h.1
  unfold dim
  rw [← f.over]
  refine ⟨inferInstance, fun x => ?_⟩
  rw [rdim_comp, rdim_of_etale, zero_add, h.2]

private lemma dim_prod (h : dim X d₁) (g : dim Y d₂) :
    dim (X.prod Y) (d₁ + d₂) := by
  have := h.1
  have := g.1
  refine ⟨smooth_prod _ _, fun z => ?_⟩
  have : Smooth (snd X Y).hom :=
    MorphismProperty.of_isPullback (P := @Smooth) (prod_pb X Y) inferInstance
  rw [← (snd X Y).over, rdim_comp, rdim_baseChange (prod_pb X Y), h.2, g.2]

private lemma dim_plane : dim (plane R) 2 :=
  let h : dim (A1 R) 1 := ⟨inferInstance, fun x => A1.rdim_π x⟩
  dim_prod h h

private lemma dim_J : dim (J R).obj 2 := by
  have : Smooth (J R).obj.π := by
    apply smooth_iff_forall_smoothAt.mpr
    intro x
    have k (f : plane R ⟶ (J R).obj) [IsOpenImmersion f.hom] (y : (plane R).X) :
        (J R).obj.π.SmoothAt (f.hom y) := by
      have : Smooth (f.hom ≫ (J R).obj.π) := by rw [f.over]; exact dim_plane.1
      exact (smoothAt _ y).of_open
    rcases chart_cover x with ⟨y,rfl⟩|⟨y,rfl⟩ <;> apply k
  refine ⟨this, fun x => ?_⟩
  have k (f : plane R ⟶ (J R).obj) [IsOpenImmersion f.hom] (y : (plane R).X) :
      (J R).obj.π.rdim (f.hom y) = 2 := by
    have e := rdim_comp f.hom (J R).obj.π y
    rw [f.over, dim_plane.2, rdim_of_etale, zero_add] at e
    exact e.symm
  rcases chart_cover x with ⟨y,rfl⟩|⟨y,rfl⟩ <;> apply k

private lemma dim_shape (R : Type) [CommRing R] (m n : ℕ) :
    dim (shape R m n).obj (2 * m + n) := by
  have g : dim (shape R 0 1).obj 1 :=
    dim_pull (shapeGm R).hom ⟨inferInstance, Gm.rdim_π⟩
  induction m with
  | zero =>
    induction n with
    | zero =>
      apply dim_pull (shapeZero R).hom
      exact ⟨inferInstanceAs (Smooth (𝟙 _)), rdim_of_etale (𝟙 _)⟩
    | succ n ih =>
      rw [← Nat.add_assoc]
      exact dim_pull (shapeAdd R 0 n 0 1).hom (dim_prod ih g)
  | succ m ih =>
    rw [show 2 * m.succ + n = 2 * m + n + 2 by omega]
    exact dim_pull (shapeAdd R m n 1 0).hom (dim_prod ih dim_J)

instance smooth_shape : Smooth (shape R m n).obj.π := (dim_shape ..).1

lemma rdim_shape (x : (shape R m n).obj.X) :
    (shape R m n).obj.π.rdim x = 2 * m + n :=
  (dim_shape ..).2 x

variable {p : ℕ} (U : Test R p)

lemma rdim_standard {r : ℕ} (x : (standard R r).obj.X) :
    (standard R r).obj.π.rdim x = 3 * r :=
  (rdim_shape x).trans (by omega)

instance smooth : Smooth U.src.obj.π := by rw [← U.f.over]; infer_instance

lemma rdim (x : U.src.obj.X) : U.src.obj.π.rdim x = U.d :=
  (dim_pull U.f ⟨inferInstance, rdim_standard⟩).2 x

variable (ρ : R →+* S)

lemma smooth_fiber : Smooth (U.fiber ρ).π :=
  MorphismProperty.of_isPullback (P := @Smooth) (SFT.cart _ _).pb U.smooth

lemma rdim_fiber (x : (U.fiber ρ).X) : (U.fiber ρ).π.rdim x = U.d :=
  (rdim_baseChange (SFT.cart ..).pb x).trans (U.rdim _)

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Test
