module

public import OAI.NumberTheory.Transcendence.Deep.Et.CupMore
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.ClosedSupport
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Kummer
public import OAI.NumberTheory.Transcendence.Geo.Cx.Subcomplex


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport
open CategoryTheory AlgebraicGeometry

variable {X Y Z : Scheme.{0}} (R : Type) [CommRing R] {R' : Type} [CommRing R']
  {i j k : ℤ}

section Core

variable (S : Set X)

/-- Subcomplex with support in S. -/
def obj : (Et.cochain R X).Subcomplex where
  obj i := {
    carrier := {x | CxSh.Supported S x}
    add_mem' hx hy p hp := by rw [map_add, hx p hp, hy p hp, add_zero]
    zero_mem' _ _ := map_zero _
    neg_mem' hx p hp := by rw [map_neg, hx p hp, neg_zero] }
  d_mem h x hx p hp := by
    refine (((Et.coeff R X).god.constCounit.app p).comm h x).symm.trans ?_
    rw [hx p hp, map_zero]

abbrev cochain := (obj R S).cx
abbrev H (i : ℤ) := (cochain R S).H i

instance : (obj R S).Stable R where
  smul_mem a x hx p hp := by
    change a • ((Et.coeff R X).god.constCounit.app p).f _ x = 0
    rw [hx p hp, smul_zero]

variable {S} {T : Set Y} {U : Set Z}

def pullCx (f : X ⟶ Y) (h : f ⁻¹' T ⊆ S) : cochain R T ⟶ₖ cochain R S :=
  (Et.pull R f).restrict fun _ _ hx =>
    CxSh.Vanishes.map hx _ (fun _ hp => Set.compl_subset_compl.mpr h hp)

def postCx (a : R →+* R') : cochain R S ⟶ₖ cochain R' S :=
  (Et.post X a.toAddMonoidHom).restrict fun _ _ hx =>
    CxSh.Vanishes.map hx _ (fun _ hp => hp)

lemma ι_pullCx (f : X ⟶ Y) (h : f ⁻¹' T ⊆ S) :
    (obj R S).ι.comp (pullCx R f h) = (Et.pull R f).comp (obj R T).ι := rfl

lemma ι_postCx (a : R →+* R') :
    (obj R' S).ι.comp (postCx R a) = (Et.post X a.toAddMonoidHom).comp (obj R S).ι := rfl

lemma linear_pullCx (f : X ⟶ Y) (h : f ⁻¹' T ⊆ S) :
    (pullCx R f h).Linear R :=
  (Et.pull_linear _ _ _).restrict _

variable {R}

def forget : H R S i →ₗ[R] Et.cohom R X i :=
  (obj R S).ι.HLinear (obj _ _ |>.linear_ι) _

def pull (f : X ⟶ Y) (h : f ⁻¹' T ⊆ S) : H R T i →ₗ[R] H R S i :=
  (pullCx R f h).HLinear (linear_pullCx _ _ _) _

def incl {S' : Set X} (h : S ⊆ S') : H R S i →ₗ[R] H R S' i :=
  pull (𝟙 X) h

def post (a : R →+* R') : H R S i →ₛₗ[a] H R' S i :=
  (postCx R a).HSemilinear ((Et.post_semilinear _ _ (fun _ _ => a.map_mul _ _)).restrict _) _

lemma forget_pull (f : X ⟶ Y) (h : f ⁻¹' T ⊆ S) (x : H R T i) :
    forget (pull f h x) = Et.pullH R f i (forget x) := by
  calc
    _ = ((obj R S).ι.comp (pullCx R f h)).H i x := by rw [Cx.Hom.comp_H]; rfl
    _ = _ := by rw [ι_pullCx, Cx.Hom.comp_H]; rfl

lemma forget_post (a : R →+* R') (x : H R S i) :
    forget (post a x) = (Et.post X a.toAddMonoidHom).H i (forget x) := by
  calc
    _ = ((obj R' S).ι.comp (postCx R a)).H i x := by rw [Cx.Hom.comp_H]; rfl
    _ = _ := by rw [ι_postCx, Cx.Hom.comp_H]; rfl

lemma pull_pull (f : X ⟶ Y) (g : Y ⟶ Z) (h : f ⁻¹' T ⊆ S) (h' : g ⁻¹' U ⊆ T)
    (x : H R U i) :
    pull f h (pull g h' x) =
      pull (f ≫ g) (fun _ hx => h (h' hx)) x := by
  simp only [pull, Cx.Hom.HLinear_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H]
  congr 2
  apply (obj _ _).ι_cancel
  rw [← Cx.Hom.comp_assoc, ι_pullCx, Cx.Hom.comp_assoc, ι_pullCx]
  change _ = (Et.pull R (f ≫ g)).comp (obj R U).ι
  rw [Et.pull_comp, Cx.Hom.comp_assoc]

lemma post_pull (f : X ⟶ Y) (h : f ⁻¹' T ⊆ S) (a : R →+* R') (x : H R T i) :
    post a (pull f h x) = pull f h (post a x) := by
  change (postCx R a).H i ((pullCx R f h).H i x) =
    (pullCx R' f h).H i ((postCx R a).H i x)
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Cx.Hom.comp_H]
  congr 2
  apply (obj _ _).ι_cancel
  rw [← Cx.Hom.comp_assoc, ι_postCx, Cx.Hom.comp_assoc, ι_pullCx]
  symm
  rw [← Cx.Hom.comp_assoc, ι_pullCx, Cx.Hom.comp_assoc, ι_postCx,
    ← Cx.Hom.comp_assoc, ← Et.post_pull, Cx.Hom.comp_assoc]

lemma post_incl {S' : Set X} (h : S ⊆ S') (a : R →+* R') (x : H R S i) :
    post a (incl h x) = incl h (post a x) :=
  post_pull ..

lemma pull_incl (f : X ⟶ Y) {T' : Set Y} (h : f ⁻¹' T' ⊆ S) (e : T ⊆ T') (x : H R T i) :
    pull f h (incl e x) = pull f ((Set.preimage_mono e).trans h) x := by
  erw [incl, pull_pull]
  simp only [Category.comp_id]

lemma incl_pull (f : X ⟶ Y) {S' : Set X} (h : f ⁻¹' T ⊆ S) (e : S ⊆ S') (x : H R T i) :
    incl e (pull f h x) = pull f (h.trans e) x := by
  erw [incl, pull_pull]
  simp only [Category.id_comp]

lemma incl_incl {S' S'' : Set X} (h : S ⊆ S') (h' : S' ⊆ S'') (x : H R S i) :
    incl h' (incl h x) = incl (h.trans h') x :=
  incl_pull ..

lemma forget_incl {S' : Set X} (h : S ⊆ S') (x : H R S i) :
    forget (incl h x) = forget x := by
  erw [incl, forget_pull, Et.pullH_id]; rfl

lemma pull_id (x : H R S i) :
    pull (𝟙 X) (show S ⊆ S from .rfl) x = x := by
  erw [pull, Cx.Hom.HLinear_apply,
    show pullCx R (𝟙 X) (S := S) (T := S) _ = .id _ from
      (obj _ _).ι_cancel (by change (Et.pull R (𝟙 X)).comp (obj R S).ι = _; rw [Et.pull_id]; rfl),
    Cx.Hom.id_H, AddMonoidHom.id_apply]

lemma incl_refl (x : H R S i) : incl .rfl x = x := pull_id x

end Core

/-! ### Exactness for open complement -/

variable {S : Set X} {T : Set Y}

lemma mem_of_pull_zero (f : Y ⟶ X) [Etale f] (hr : Sᶜ ⊆ Set.range f)
    {x : (Et.cochain R X).E i} (hx : (Et.pull R f).f i x = 0) :
    x ∈ obj R S i :=
  (CxSh.vanishes_etale_rg f _ rfl (fun _ _ => Function.bijective_id) hx).mono hr

lemma pull_zero_of_mem (f : Y ⟶ X) (hr : Set.range f ⊆ Sᶜ)
    {x : (Et.cochain R X).E i} (hx : x ∈ obj R S i) :
    (Et.pull R f).f i x = 0 :=
  CxSh.Vanishes.global_zero f (CxSh.Vanishes.mono hx hr) _ rfl

lemma pull_surjective (f : Y ⟶ X) [IsOpenImmersion f] (i : ℤ) :
    Function.Surjective ((Et.pull R f).f i) :=
  CxSh.Arrow.IsPull.rg_surjective_open (fun _ _ => Function.bijective_id) f rfl i

lemma ses (f : Y ⟶ X) [IsOpenImmersion f] (hr : Set.range f = Sᶜ) :
    Cx.ShortExact (obj R S).ι (Et.pull R f) where
  inj _ := (obj _ _).val_injective
  exact _ x := Iff.trans
    ⟨mem_of_pull_zero R f hr.ge, pull_zero_of_mem R f hr.le⟩
    ((obj _ _).mem_iff x)
  surj := pull_surjective R f

variable {R}

/-- Boundary, with lift-and-d sign. -/
def δ (f : Y ⟶ X) [IsOpenImmersion f] (hr : Set.range f = Sᶜ) (h : i+1=j) :
    Et.cohom R Y i →ₗ[R] H R S j :=
  (ses R f hr).δLinear ((obj _ _).linear_ι) (Et.pull_linear _ _ _) h

section

variable (f : Y ⟶ X) [IsOpenImmersion f] (hr : Set.range f = Sᶜ)

lemma exact_left (h : i+1=j) :
    Function.Exact (δ (R := R) f hr h) forget :=
  (ses R f hr).les.left h

include hr in
lemma exact_mid (i : ℤ) :
    Function.Exact (forget (S := S)) (Et.pullH R f i) :=
  (ses R f hr).les.mid i

lemma exact_right (h : i+1=j) :
    Function.Exact (Et.pullH R f i) (δ f hr h) :=
  (ses R f hr).les.right h

lemma post_δ (a : R →+* R') (h : i+1=j) (x : Et.cohom R Y i) :
    post a (δ f hr h x) = δ f hr h ((Et.post Y a.toAddMonoidHom).H i x) :=
  DFunLike.congr_fun (((ses R f hr).maps (ses R' f hr) (postCx _ a)
    (Et.post X a.toAddMonoidHom) _ rfl (Et.post_pull _ f).symm).comm_δ h).symm x

end

lemma pull_δ {U V : Scheme.{0}} (f : X ⟶ Y) (g : U ⟶ V)
    (u : U ⟶ X) (v : V ⟶ Y) [IsOpenImmersion u] [IsOpenImmersion v]
    (w : u ≫ f = g ≫ v)
    (hu : Set.range u = Sᶜ) (hv : Set.range v = Tᶜ) (sub : f ⁻¹' T ⊆ S)
    (h : i+1=j) (x : Et.cohom R V i) :
    pull f sub (δ v hv h x) = δ u hu h (Et.pullH R g i x) := by
  exact DFunLike.congr_fun (((ses R v hv).maps (ses R u hu) (pullCx R f sub)
    (Et.pull R f) (Et.pull R g) rfl (by rw [← Et.pull_comp, w, Et.pull_comp])).comm_δ h).symm x

lemma δ_cl (f : Y ⟶ X) [IsOpenImmersion f] (hr : Set.range f = Sᶜ) (h : i+1=j)
    (x : (cochain R S).E j) (y : (Et.cochain R X).E i)
    (e : (obj R S).val x = (Et.cochain R X).d h y) :
    δ f hr h ((Et.cochain R Y).cl ((Et.pull R f).f i y)) = (cochain R S).cl x :=
  (ses R f hr).δ_cl h e

/-! ### Class of one equation -/

variable {m n : ℕ}

/-- Vanishing locus of one equation. -/
def van (s : Γ(X, ⊤)) : Set X := (X.basicOpen s : Set X)ᶜ

lemma van_closed (s : Γ(X, ⊤)) : IsClosed (van s) :=
  (X.basicOpen s).isOpen.isClosed_compl

lemma van_map (f : X ⟶ Y) (s : Γ(Y, ⊤)) :
    van (f.appTop s) = f ⁻¹' van s :=
  congrArg (fun (U : X.Opens) => (U : Set X)ᶜ) (f.preimage_basicOpen s).symm

lemma basic_range (s : Γ(X, ⊤)) : Set.range (X.basicOpen s).ι = (van s)ᶜ := by
  simp [van]

lemma van_empty {s : Γ(X, ⊤)} (h : IsUnit s) : van s = ∅ := by
  simp [van, X.basicOpen_of_isUnit h]

lemma isUnit_of_van_empty {s : Γ(X, ⊤)} (h : van s = ∅) : IsUnit s :=
  RingedSpace.isUnit_of_isUnit_germ X.toRingedSpace _ _ fun x hx =>
    (X.mem_basicOpen' s ⟨x,hx⟩).mp (by
      by_contra hh
      exact Set.notMem_empty x (h.le hh))

lemma isUnit_on (s : Γ(X, ⊤)) (f : Y ⟶ X) (h : Set.range f ⊆ (van s)ᶜ) :
    IsUnit (f.appTop s) := by
  apply isUnit_of_van_empty
  rw [van_map]
  exact Set.eq_empty_of_forall_notMem fun y => h ⟨y,rfl⟩

variable (z : KummerRoot.On n X)

/-- Equation class with support on the vanishing locus (or any larger
set). The boundary of the Kummer class of the equation on the principal
open. -/
def eqn (s : Γ(X, ⊤)) (h : van s ⊆ S) : H (ZMod n) S 2 :=
  incl h (δ _ (basic_range s) (show (1:ℤ)+1=2 from rfl) ((z.pull (X.basicOpen s).ι).kummer
    (isUnit_on s _ (basic_range s).le).unit))

lemma incl_eqn {S' : Set X} (s : Γ(X, ⊤)) (h : van s ⊆ S) (h' : S ⊆ S') :
    incl h' (eqn z s h) = eqn z s (h.trans h') := by rw [eqn, incl_incl]; rfl

lemma pull_eqn_δ (s : Γ(X, ⊤)) (h : van s ⊆ S)
    (f : Y ⟶ X) (g : Z ⟶ Y) [IsOpenImmersion g]
    (hg : Set.range g = Tᶜ) (hf : f ⁻¹' S ⊆ T)
    (u : Γ(Z, ⊤)ˣ) (hu : u.val = (g ≫ f).appTop s) :
    pull f hf (eqn z s h) = δ g hg (show (1:ℤ)+1=2 from rfl) ((z.pull (g ≫ f)).kummer u) := by
  let v := (X.basicOpen s).ι
  have r : Set.range (g ≫ f) ⊆ Set.range v := by
    rw [basic_range]
    rintro _ ⟨y,rfl⟩ hy
    exact hg.le ⟨y,rfl⟩ (hf (h hy))
  let b := IsOpenImmersion.lift v (g ≫ f) r
  have w : b ≫ v = g ≫ f := IsOpenImmersion.lift_fac ..
  rw [eqn, pull_incl]
  rw [pull_δ _ b g _ w.symm hg,
    Et.pullH_apply, KummerRoot.pull_kummer, ← KummerRoot.pull_comp]
  rw [← w]
  congr 2
  apply Units.ext
  rw [hu, ← w, Scheme.Hom.comp_appTop_apply]
  rfl

lemma eqn_δ (s : Γ(X, ⊤)) (h : van s ⊆ S)
    (f : Y ⟶ X) [IsOpenImmersion f] (hf : Set.range f = Sᶜ)
    (u : Γ(Y, ⊤)ˣ) (hu : u.val = f.appTop s) :
    eqn z s h = δ f hf (show (1:ℤ)+1=2 from rfl) ((z.pull f).kummer u) := by
  simpa only [pull_id, Category.comp_id] using
    pull_eqn_δ z s h (𝟙 X) f hf .rfl u (by rw [Category.comp_id, hu])

lemma pull_eqn (s : Γ(X, ⊤)) (h : van s ⊆ S) (f : Y ⟶ X) (hf : f ⁻¹' S ⊆ T) :
    pull f hf (eqn z s h) = eqn (z.pull f) (f.appTop s)
      ((van_map f s).le.trans ((Set.preimage_mono h).trans hf)) := by
  rw [← incl_eqn z s .rfl h, pull_incl]
  symm
  rw [eqn, ← KummerRoot.pull_comp, ← pull_eqn_δ z s .rfl _ _ _ (van_map f s).ge _ ?_,
    incl_pull]
  rw [Scheme.Hom.comp_appTop_apply]
  rfl

lemma eqn_lower (s : Γ(X, ⊤)) (h : van s ⊆ S) (hmn : m ∣ n) :
    eqn (z.lower hmn) s h = post (ZMod.castHom hmn (ZMod m)) (eqn z s h) := by
  have p : (z.lower hmn).pull (X.basicOpen s).ι = (z.pull _).lower hmn :=
    z.map_lower ..
  rw [eqn, eqn, post_incl, post_δ, p, KummerRoot.kummer_lower]

lemma eqn_twist (s : Γ(X, ⊤)) (h : van s ⊆ S) (a : (ZMod n)ˣ) :
    eqn (z.twist a) s h = (↑a⁻¹ : ZMod n) • eqn z s h := by
  have p : (z.twist a).pull (X.basicOpen s).ι = (z.pull _).twist a :=
    z.map_twist ..
  rw [eqn, eqn, p, KummerRoot.kummer_twist, map_smul, map_smul]

/-! ### Cup with supports -/

variable {A B C : Set X} {D : Set Y}

def cupCx (h : A ∩ B ⊆ S) : Cx.Pairing (cochain R A) (cochain R B) (cochain R S) :=
  (Et.cupMul X R).restrict fun {i j k} e x y hx hy p hp => by
    change (((Et.coeffCupMul X R).god.app p).f e)
      (((Et.coeff R X).god.constCounit.app p).f i x)
      (((Et.coeff R X).god.constCounit.app p).f j y) = 0
    by_cases ha : p.center ∈ A
    · rw [hy p (fun hb => hp (h ⟨ha,hb⟩)), map_zero]
    · rw [hx p ha, map_zero]; rfl

lemma maps_cupCx (h : A ∩ B ⊆ S) :
    (cupCx h).Maps (Et.cupMul X R) (obj R A).ι (obj R B).ι (obj R S).ι :=
  fun _ _ _ _ _ _ => rfl

/-- Cup with supports. -/
def cup (e : i+j=k) (h : A ∩ B ⊆ S) : H R A i →ₗ[R] H R B j →ₗ[R] H R S k :=
  (cupCx h).HLinear (Et.cupMul_bilinear.restrict _) e

lemma forget_cup (e : i+j=k) (h : A ∩ B ⊆ S) (x : H R A i) (y : H R B j) :
    forget (cup e h x y) = Et.cupH e (forget x) (forget y) :=
  (maps_cupCx h).H e x y

lemma post_cup (a : R →+* R') (e : i+j=k) (h : A ∩ B ⊆ S) (x : H R A i) (y : H R B j) :
    post a (cup e h x y) = cup e h (post a x) (post a y) :=
  have m : (cupCx h).Maps (cupCx h) (postCx R a) (postCx R a) (postCx R a) :=
    fun _ _ _ g u v => (obj _ _).val_ext (Et.cupMul_post a g u.val v.val)
  m.H e x y

lemma pull_cup (f : Y ⟶ X) {E : Set Y} (e : i+j=k)
    (h : A ∩ B ⊆ S) (hS : f ⁻¹' S ⊆ T)
    (hD : f ⁻¹' A ⊆ D) (hE : f ⁻¹' B ⊆ E) (hT : D ∩ E ⊆ T)
    (x : H R A i) (y : H R B j) :
    pull f hS (cup e h x y) = cup e hT (pull f hD x) (pull f hE y) :=
  have m : (cupCx h).Maps (cupCx hT) (pullCx R f hD) (pullCx R f hE) (pullCx R f hS) :=
    fun _ _ _ g u v => (obj _ _).val_ext (Et.cup_pull _ f g u.val v.val)
  m.H e x y

lemma incl_cup (e : i+j=k) (h : A ∩ B ⊆ S) (h' : S ⊆ C)
    (x : H R A i) (y : H R B j) :
    incl h' (cup e h x y) = cup e (h.trans h') x y := by
  erw [incl, pull_cup _ _ _ _ (.refl A) (.refl B) (h.trans h'), pull_id, pull_id]

/-! ### Unrestricted support -/

variable (R) in
lemma forget_bijective (h : S = Set.univ) (i : ℤ) :
    Function.Bijective (forget (R := R) (S := S) (i := i)) := by
  subst h
  refine (obj _ _).ι.qiso_of_bijective (fun i => ⟨(obj _ _).val_injective, fun x => ?_⟩) i
  exact ⟨⟨x,fun _ hp => (hp trivial).elim⟩,rfl⟩

def full (h : S = Set.univ) : Et.cohom R X i →ₗ[R] H R S i :=
  (LinearEquiv.ofBijective forget (forget_bijective R h i)).symm.toLinearMap

lemma forget_full (h : S = Set.univ) (x : Et.cohom R X i) :
    forget (full h x) = x :=
  (LinearEquiv.ofBijective forget (forget_bijective R h i)).apply_symm_apply x

lemma pull_full (f : Y ⟶ X) (h : S = Set.univ) (hf : f ⁻¹' S ⊆ T) (x : Et.cohom R X i) :
    pull f hf (full h x) =
      full (Set.univ_subset_iff.mp (fun _ _ => hf (show _ ∈ S from h.ge trivial)))
        (Et.pullH R f i x) := by
  apply (forget_bijective _ _ _).1
  · rw [forget_pull, forget_full, forget_full]
  exact Set.univ_subset_iff.mp (fun _ _ => hf (show _ ∈ S from h.ge trivial))

lemma post_full (a : R →+* R') (h : S = Set.univ) (x : Et.cohom R X i) :
    post a (full h x) = full h ((Et.post X a.toAddMonoidHom).H i x) := by
  apply (forget_bijective _ h _).1
  rw [forget_post, forget_full, forget_full]

end OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport
