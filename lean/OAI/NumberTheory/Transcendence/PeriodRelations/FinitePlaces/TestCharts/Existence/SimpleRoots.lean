module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts.OpenContours
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial

/-!
# Simple roots as an affine étale scheme

Tools for constructing the Danielewski device in S6 probe existence.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts.Existence

open AlgebraicGeometry CategoryTheory Limits Polynomial MumfordTate MumfordTate.M

open SFT hiding X

variable {Y Z B : Scheme.{0}} {R S : Type} [CommRing R] [CommRing S]

@[expose] public section

abbrev Reg (Z : Scheme.{0}) : Type := Γ(Z, ⊤)
def pull (f : Z ⟶ Y) : Reg Y →+* Reg Z := f.appTop.hom

def co (f : Z ⟶ Sp R) : R →+* Reg Z :=
  (pull f).comp Sp.global.toRingHom

@[simp] lemma pull_comp (f : Z ⟶ Y) (g : Y ⟶ B) (a) :
    pull (f ≫ g) a = pull f (pull g a) := by
  simp [pull]
  rfl

@[simp] lemma pull_id (a) : pull (𝟙 Z) a = a := by simp [pull]

lemma pull_global (f : Z ⟶ Sp R) (a) :
    pull f (Sp.global a) = co f a := rfl

lemma co_comp (f : Z ⟶ Y) (g : Y ⟶ Sp R) (a) :
    co (f ≫ g) a = pull f (co g a) :=
  pull_comp f g (Sp.global a)

lemma co_Sp (g : R →+* S) (a) :
    co (Sp.map g) a = Sp.global (g a) :=
  Sp.appTop_map_global ..

lemma co_post (f : Z ⟶ Sp S) (g : R →+* S) (a) :
    co (f ≫ Sp.map g) a = co f (g a) := by
  rw [co_comp, co_Sp, pull_global]

lemma ext_pull [IsAffine Y] {f g : Z ⟶ Y} (h : ∀ a, pull f a = pull g a) :
    f = g := by
  apply ext_of_isAffine
  ext a
  exact h _

lemma ext_co {f g : Z ⟶ Sp R} (h : co f = co g) : f = g := by
  apply ext_pull
  intro a
  obtain ⟨a,rfl⟩ := Sp.global.surjective a
  rw [pull_global,pull_global,h]

lemma co_Γ (a : Reg Z) : co Z.toSpecΓ a = a := by
  change Z.toSpecΓ.appTop ((Scheme.ΓSpecIso _).inv a) = a
  rw [Scheme.toSpecΓ_appTop,Iso.inv_hom_id_apply]

def ofCo (φ : R →+* Reg Z) : Z ⟶ Sp R := Z.toSpecΓ ≫ Sp.map φ

@[simp] lemma co_ofCo (φ : R →+* Reg Z) : co (ofCo φ) = φ :=
  RingHom.ext fun a => (co_post _ φ a).trans (co_Γ _)

lemma co_toΓ (f : Z ⟶ Y) : co (f ≫ Y.toSpecΓ) = pull f :=
  RingHom.ext fun a => by rw [co_comp, co_Γ]

def ofPull [IsAffine Y] (φ : Reg Y →+* Reg Z) : Z ⟶ Y :=
  ofCo φ ≫ inv Y.toSpecΓ

@[simp] lemma pull_ofPull [IsAffine Y] (φ : Reg Y →+* Reg Z) : pull (ofPull φ) = φ := by
  rw [← co_toΓ, ofPull, Category.assoc, IsIso.inv_hom_id, Category.comp_id, co_ofCo]

lemma unit_iff (a : Reg Z) : IsUnit a ↔ ∀ z, z ∈ Z.basicOpen a := by
  refine ⟨fun u z => by rw [Z.basicOpen_of_isUnit u]; trivial, fun h => ?_⟩
  exact RingedSpace.isUnit_of_isUnit_germ Z.toSheafedSpace ⊤ a
    fun z hz => (Z.mem_basicOpen a z hz).mp (h z)

lemma basic_pull (f : Z ⟶ Y) (a) :
    Z.basicOpen (pull f a) = f ⁻¹ᵁ (Y.basicOpen a) :=
  (Scheme.preimage_basicOpen ..).symm

lemma basic_global (a : R) :
    (Sp R).basicOpen (Sp.global a) = PrimeSpectrum.basicOpen a :=
  basicOpen_eq_of_affine (R := CommRingCat.of R) a

lemma basic_co (f : Z ⟶ Sp R) (a) :
    Z.basicOpen (co f a) = f ⁻¹ᵁ (PrimeSpectrum.basicOpen a) := by
  rw [← pull_global, basic_pull, basic_global]

lemma unit_pull (f : Z ⟶ Y) (a) :
    IsUnit (pull f a) ↔ ∀ z, f z ∈ Y.basicOpen a := by
  rw [unit_iff, basic_pull]
  rfl

lemma unit_co (f : Z ⟶ Sp R) (a) :
    IsUnit (co f a) ↔ ∀ z, f z ∈ PrimeSpectrum.basicOpen a := by
  rw [unit_iff, basic_co]
  rfl

/-- Coordinate. -/
abbrev xcoord (f : Z ⟶ Sp R[X]) := co f X

lemma xc_comp (f : Z ⟶ Y) (g : Y ⟶ Sp R[X]) :
    xcoord (f ≫ g) = pull f (xcoord g) :=
  co_comp f g _

lemma co_eval (f : Z ⟶ Sp R[X]) :
    co f = eval₂RingHom (co (f ≫ Sp.map C)) (xcoord f) := by
  ext <;> simp [co_post, xcoord]

lemma ext_line {f g : Z ⟶ Sp R[X]} (h : f ≫ Sp.map C = g ≫ Sp.map C)
    (e : xcoord f = xcoord g) : f = g := by
  apply ext_co
  rw [co_eval f, h, e]
  exact (co_eval g).symm

def ofX (f : Z ⟶ Sp R) (x : Reg Z) : Z ⟶ Sp R[X] :=
  ofCo (eval₂RingHom (co f) x)

@[reassoc (attr := simp)] lemma ofX_π (f : Z ⟶ Sp R) (x) :
    ofX f x ≫ Sp.map C = f := by
  apply ext_co; ext
  rw [co_post, ofX, co_ofCo, coe_eval₂RingHom, eval₂_C]

@[simp] lemma xc_ofX (f : Z ⟶ Sp R) (x) :
    xcoord (ofX f x) = x := by simp [xcoord, ofX]

lemma xc_eval (f : Z ⟶ Sp R) (x) :
    xcoord (f ≫ Sp.map (evalRingHom x)) = co f x := by
  rw [xcoord, co_post, coe_evalRingHom, eval_X]

def Simple (f : R[X]) (x : R) : Prop :=
  f.eval x = 0 ∧ IsUnit ((derivative f).eval x)

lemma Simple.map {f : R[X]} {x} (h : Simple f x) (σ : R →+* S) :
    Simple (f.map σ) (σ x) := by
  rw [Simple, derivative_map, eval_map_apply, eval_map_apply, h.1, map_zero]
  exact ⟨rfl,h.2.map σ⟩

lemma Simple.shift (f : R[X]) (a z) :
    Simple (f.comp (X + C a)) z ↔ Simple f (z+a) := by
  simp [Simple, derivative_comp, eval_comp]

/-- Simple-root locus. -/
structure Roots (f : (Reg B)[X]) where
  obj : SFT B
  etale : Etale obj.π
  affine : IsAffine obj.X
  z : Reg obj.X
  simple : Simple (f.map (pull obj.π)) z
  uniq {Z : Scheme.{0}} {a b : Z ⟶ obj.X} :
    a ≫ obj.π = b ≫ obj.π → pull a z = pull b z → a = b
  exists_lift {Z : Scheme.{0}} (u : Z ⟶ B) (w : Reg Z) :
    Simple (f.map (pull u)) w →
      ∃ g : Z ⟶ obj.X, g ≫ obj.π = u ∧ pull g z = w

attribute [instance] Roots.etale Roots.affine

end

section

variable (f : R[X])

abbrev ev := Sp.map (eval₂RingHom C f)
abbrev D : (Sp R[X]).Opens := PrimeSpectrum.basicOpen (derivative f)

@[reassoc] lemma ev_base : ev f ≫ Sp.map C = Sp.map C := by
  rw [ev, ← Sp.map_comp]; congr 1; ext; simp

lemma etale : Etale ((D f).ι ≫ ev f) := by
  refine Scheme.Hom.etale_iff_forall_etaleAt.mpr fun x =>
    ((D f).ι.etaleAt x).comp ?_
  refine Scheme.Hom.Chart.etaleAt_of_comp ?_ (Sp.chart_polynomial _)
  rw [ev_base]
  convert Sp.chart_polynomial_of_derivative f ((D f).ι x) x.property using 1
  funext i
  change (ev f).spCoord X _ = Sp.raw f _
  rw [Scheme.Hom.spCoord_apply, ev, Sp.map_pt, Sp.toRingHom_pt, RingHom.comp_apply,
    coe_eval₂RingHom, eval₂_X]
  rfl

lemma simple_iff (a : Z ⟶ Sp R[X]) (b : Z ⟶ Sp R) (e : a ≫ Sp.map C = b) :
    Simple (f.map (co b)) (xcoord a) ↔
      a ≫ ev f = b ≫ Sp.map (evalRingHom 0) ∧ ∀ z, a z ∈ D f := by
  rw [Simple, derivative_map, ← eval₂_eq_eval_map, ← eval₂_eq_eval_map,
    ← coe_eval₂RingHom, ← e, ← co_eval, unit_co]
  refine and_congr ?_ Iff.rfl
  have h : co a f = xcoord (a ≫ ev f) := by
    rw [xcoord, ev, co_post, coe_eval₂RingHom, eval₂_X]
  rw [h]
  refine ⟨fun he => ext_line (by simp [eval_over,ev_base]) (by rw [xc_eval,map_zero,he]),
    fun he => by rw [he,xc_eval,map_zero]⟩

end

public lemma roots_exist [IsAffine B] (f : (Reg B)[X]) : Nonempty (Roots f) := by
  let j := (D f).ι
  let g := j ≫ ev f
  let v := B.toSpecΓ ≫ Sp.map (evalRingHom 0)
  let P := pullback g v
  let π := pullback.snd g v
  let a := pullback.fst g v ≫ j
  have ha : IsAffine (D f : Scheme) := IsAffineOpen.Spec_basicOpen _
  have hp : IsAffine P := by unfold P; infer_instance
  have : Etale g := etale f
  have het : Etale π := by unfold π; infer_instance
  have he : a ≫ ev f = (π ≫ B.toSpecΓ) ≫ Sp.map (evalRingHom 0) := by
    rw [Category.assoc, Category.assoc]
    exact pullback.condition
  have hb : a ≫ Sp.map C = π ≫ B.toSpecΓ := by
    rw [← ev_base f, ← Category.assoc, he, Category.assoc, eval_over, Category.comp_id]
  have : IsSFT π := by constructor
  refine ⟨⟨⟨P,π⟩,het,hp,xcoord a,?_,?_,?_⟩⟩
  · change Simple (f.map (pull π)) _
    rw [← co_toΓ, simple_iff _ _ _ hb]
    exact ⟨he,fun z => (pullback.fst g v z).property⟩
  · intro Z c d e h
    change c ≫ π = d ≫ π at e
    have ha : c ≫ a = d ≫ a :=
      ext_line (by simp only [Category.assoc,hb]; rw [← Category.assoc,e,Category.assoc])
        (by rw [xc_comp, xc_comp]; exact h)
    exact pullback.hom_ext ((cancel_mono j).mp (by rw [Category.assoc, Category.assoc]; exact ha)) e
  · intro Z b w h
    let c := ofX (b ≫ B.toSpecΓ) w
    have hc : xcoord c = w := xc_ofX ..
    rw [← co_toΓ, ← hc, simple_iff _ _ _ (ofX_π _ _)] at h
    let d := IsOpenImmersion.lift j c (by rintro _ ⟨z,rfl⟩; exact ⟨⟨_, h.2 z⟩, rfl⟩)
    have hd : d ≫ j = c := IsOpenImmersion.lift_fac ..
    have he : d ≫ g = b ≫ v := by
      rw [show g = j ≫ ev f from rfl, ← Category.assoc, hd, h.1, Category.assoc]
    refine ⟨pullback.lift d b he, pullback.lift_snd .., ?_⟩
    rw [← xc_comp]
    dsimp only [a]
    rw [pullback.lift_fst_assoc, hd, hc]

/-! ## Polynomial functions -/

public lemma represent [IsAffine B]
    (f : ∀ {Z : Scheme.{0}}, (Z ⟶ B) → Reg Z → Reg Z)
    (h : ∀ {Y Z} (a : Y ⟶ Z) (b : Z ⟶ B) w,
      pull a (f b w) = f (a ≫ b) (pull a w)) :
    ∃ g : (Reg B)[X], ∀ {Z} (b : Z ⟶ B) w, (g.map (pull b)).eval w = f b w := by
  let u := Sp.map (C (R := Reg B)) ≫ inv B.toSpecΓ
  obtain ⟨g,hg⟩ := Sp.global.surjective (f u (Sp.global X))
  refine ⟨g, fun {Z} b w => ?_⟩
  let a := ofX (b ≫ B.toSpecΓ) w
  have ha : a ≫ u = b := by rw [← Category.assoc, ofX_π, Category.assoc]; simp
  have ha' : pull a (Sp.global X) = w := xc_ofX (b ≫ B.toSpecΓ) w
  have hb := h a u (Sp.global X)
  rw [ha, ha', ← hg, pull_global] at hb
  rw [← hb]
  simp [a, ofX, co_toΓ, eval₂_eq_eval_map]

lemma eval_global (p : R[X]) :
    ((p.map (Sp.global.toRingHom.comp C)).eval (Sp.global X)) = Sp.global p := by
  rw [← eval₂_eq_eval_map, ← coe_eval₂RingHom]
  have : (eval₂RingHom (Sp.global.toRingHom.comp C) (Sp.global X)) =
      (Sp.global.toRingHom : R[X] →+* _) := by ext <;> simp
  rw [this]
  rfl

public lemma poly_ext [IsAffine B] {p q : (Reg B)[X]}
    (h : ∀ {Z} (b : Z ⟶ B) w, (p.map (pull b)).eval w = (q.map (pull b)).eval w) :
    p = q := by
  have := h (ofPull (Sp.global.toRingHom.comp (C (R := Reg B)))) (Sp.global X)
  rw [pull_ofPull, eval_global, eval_global] at this
  exact Sp.global.injective this

public lemma poly_comp (p : (Reg B)[X]) (a : Z ⟶ Y) (b : Y ⟶ B) :
    (p.map (pull b)).map (pull a) = p.map (pull (a ≫ b)) := by
  rw [map_map]
  exact congrArg (p.map ·) (RingHom.ext fun _ => (pull_comp a b _).symm)

@[expose] public section

open Scheme.Hom

def germs : Reg Z →+* Z.Raw := Z.toSpecΓ.spCoord

lemma germs_pull (f : Z ⟶ Y) (x) :
    germs (pull f x) = f.rawMap (germs x) := by
  funext z
  rw [germs, spCoord_toSpecΓ, rawMap_apply, germs, spCoord_toSpecΓ]
  exact (mapOs_germOs f ⊤ z trivial x).symm

lemma germs_co (f : Z ⟶ Sp R) (x) :
    germs (co f x) = f.spCoord x := by
  rw [← pull_global, germs_pull, spCoord_def]
  congr 1
  funext z
  rw [germs, spCoord_toSpecΓ, Sp.raw_eq_germ]

lemma germs_reg (x : Reg Z) : Z.RegOn Set.univ (germs x) :=
  fun z _ => Z.toSpecΓ.regAt_spCoord _ z

lemma germs_exists {x : Z.Raw} (h : Z.RegOn Set.univ x) :
    ∃ a, germs a = x := by
  obtain ⟨a,ha⟩ := Scheme.RegOn.exists_section (U := ⊤) h
  exact ⟨a,funext fun z => (spCoord_toSpecΓ ..).trans (ha z trivial)⟩

lemma germs_inj : Function.Injective (germs (Z := Z)) :=
  fun _ _ e => Z.germOs_ext fun z _ => by
    simpa only [germs, spCoord_toSpecΓ] using congrFun e z

/-! ## Ramp coordinates -/

variable {A : SchFT R}

abbrev foot (A : SchFT R) := (rampCart A).hom

def rc (A : SchFT R) := xcoord (ramp A).π

def pairX (b : Z ⟶ A.X) (x : Reg Z) : Z ⟶ (ramp A).X :=
  (rampCart A).pb.lift b (ofX (b ≫ A.π) x) (ofX_π ..).symm

@[reassoc] lemma foot_π (A : SchFT R) :
    foot A ≫ A.π = (ramp A).π ≫ Sp.map C :=
  (rampCart A).pb.w

@[reassoc (attr := simp)] lemma pairX_foot (b : Z ⟶ A.X) (x) :
    pairX b x ≫ foot A = b :=
  (rampCart A).pb.lift_fst ..

@[reassoc] lemma pairX_π (b : Z ⟶ A.X) (x) :
    pairX b x ≫ (ramp A).π = ofX (b ≫ A.π) x :=
  (rampCart A).pb.lift_snd ..

@[simp] lemma pairX_rc (b : Z ⟶ A.X) (x) :
    pull (pairX b x) (rc A) = x := by
  rw [rc, ← xc_comp, pairX_π, xc_ofX]

lemma ext_rc {f g : Z ⟶ (ramp A).X}
    (h : f ≫ foot A = g ≫ foot A) (hx : pull f (rc A) = pull g (rc A)) : f = g := by
  refine (rampCart A).pb.hom_ext h (ext_line ?_ (by rw [xc_comp,xc_comp]; exact hx))
  rw [Category.assoc, Category.assoc, ← foot_π, ← Category.assoc, h, Category.assoc]

lemma comp_pairX (a : Z ⟶ Y) (b : Y ⟶ A.X) (x) :
    a ≫ pairX b x = pairX (a ≫ b) (pull a x) :=
  ext_rc (by simp) (by simp)

end

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts.Existence
