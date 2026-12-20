module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.DividedPowers
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Point.Cart

/-!
# Crystalline cohomology over Witt vectors

Main API `H`: integral crystalline cohomology; scalar extension `V`.
Cohomology classes of the crystalline complexes with base the Witt
vectors. Intended just for perfect residue field and smooth proper
(or smooth under consideration); see corroborating results to follow.

`H.map` is semilinear pullback (over a change of base);
`H.pull` linear pullback (same base).
For general (logarithmic) schemes see also `Base.crystal` in Core.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline

open CategoryTheory AlgebraicGeometry

variable (p : ℕ) [Fact p.Prime]
variable {k l m : Type} [CommRing k] [CommRing l] [CommRing m]

/-- Trivial log structure. -/
abbrev ordinary (X : SchFT k) : Fam k := (LogFam.ofSFT _).obj X

def Across.ordinary {X : SchFT k} {Y : SchFT l}
    (τ : k →+* l) (f : Y.X ⟶ X.X) (w : f ≫ X.π = Y.π ≫ Sp.map τ) :
    Across τ (ordinary Y) (ordinary X) :=
  ⟨LogSch.unitsMap f, (LogSch.unitsMap_comp _ _).symm.trans
    ((congrArg LogSch.unitsMap w).trans (LogSch.unitsMap_comp _ _))⟩

lemma w_id {X Y : SchFT k} (f : Y ⟶ X) :
    f.hom ≫ X.π = Y.π ≫ Sp.map (.id k) := by simp

lemma w_comp {X : SchFT k} {Y : SchFT l} {Z : SchFT m}
    {τ : k →+* l} {f : Y.X ⟶ X.X} (w : f ≫ X.π = Y.π ≫ Sp.map τ)
    {ν : l →+* m} {g : Z.X ⟶ Y.X} (w' : g ≫ Y.π = Z.π ≫ Sp.map ν) :
    (g ≫ f) ≫ X.π = Z.π ≫ Sp.map (ν.comp τ) := by
  rw [Category.assoc, w, Sp.map_comp, ← Category.assoc, w', Category.assoc]

variable [CharP k p] [CharP l p] [CharP m p]

variable (k) in
/-- Witt base for crystalline cohomology. -/
def witt : Base p (WittVector p k) k := ⟨WittVector.constantCoeff, CharP.cast_eq_zero _ p⟩

def witt.map (τ : k →+* l) : Base.Arrow (witt p k) (witt p l) :=
  ⟨WittVector.map τ, τ, RingHom.ext (fun _ => rfl)⟩

/-- Cochain-level version, with product. -/
abbrev cochain (X : SchFT k) : Cup (WittVector p k) :=
  (witt p k).crystal (ordinary X)

/-- Crystalline cohomology over the Witt vectors, in degree i.
The cohomology of the corresponding derived limit of crystalline complexes.
Intended for smooth schemes over perfect fields, but defined more generally. -/
def H (X : SchFT k) (i : ℤ) : Type := (cochain p X).cx.H i

instance (X : SchFT k) (i) : AddCommGroup (H p X i) :=
  inferInstanceAs (AddCommGroup ((cochain p X).cx.H i))

instance (X : SchFT k) (i) : Module (WittVector p k) (H p X i) :=
  inferInstanceAs (Module _ ((cochain p X).cx.H i))

namespace H

def one (X : SchFT k) : H p X 0 := (cochain p X).hone

variable {p} in
def cup {X : SchFT k} {i j n : ℤ} (h : i + j = n) :
    H p X i →ₗ[WittVector p k] H p X j →ₗ[WittVector p k] H p X n :=
  (cochain p X).prod.HLinear (cochain p X).bilinear h

variable {X : SchFT k} {Y : SchFT l} {Z : SchFT m}
variable {i j n : ℤ}

section

variable {p}

@[simp] lemma one_cup (x : H p X i) : cup (zero_add _) (one p X) x = x :=
  (cochain p X).dga.H_one_mul x

@[simp] lemma cup_one (x : H p X i) : cup (add_zero _) x (one p X) = x :=
  (cochain p X).dga.H_mul_one x

lemma assoc {k' ij jk : ℤ} (h : i+j=ij) (g : j+k'=jk) (t : ij+k'=n)
    (x : H p X i) (y : H p X j) (z : H p X k') :
    cup t (cup h x y) z = cup (by omega) x (cup g y z) :=
  (cochain p X).dga.assoc.H h g t x y z

lemma comm (h : i+j=n) (x : H p X i) (y : H p X j) :
    cup h x y = Cx.sign (i*j) • cup (by omega) y x :=
  (witt p k).comm (ordinary X) h x y

end

section

variable (τ : k →+* l) (f : Y.X ⟶ X.X) (w : f ≫ X.π = Y.π ≫ Sp.map τ)

/-- Semilinear pullback, covering a given base change. -/
def map (w : f ≫ X.π = Y.π ≫ Sp.map τ) (i : ℤ) :
    H p X i →ₛₗ[WittVector.map (p := p) τ] H p Y i :=
  ((witt.map p τ).pull (.ordinary τ f w)).HSemilinear
    ((witt.map p τ).semilinear _) _

lemma map_one : map p τ f w 0 (one p X) = one p Y :=
  ((witt.map p τ).maps (.ordinary τ f w)).hone

lemma map_cup (h : i+j=n) (x : H p X i) (y : H p X j) :
    map p τ f w n (cup h x y) = cup h (map p τ f w i x) (map p τ f w j y) :=
  ((witt.map p τ).maps (.ordinary τ f w)).prod.H h x y

lemma map_comp_eq (ν : l →+* m) (g : Z.X ⟶ Y.X) (w' : g ≫ Y.π = Z.π ≫ Sp.map ν)
    {ξ : k →+* m} {u : Z.X ⟶ X.X} {wu : u ≫ X.π = Z.π ≫ Sp.map ξ}
    (s : ν.comp τ = ξ) (t : g ≫ f = u) (x : H p X i) :
    map p ν g w' i (map p τ f w i x) = map p ξ u wu i x := by
  have hp : ((witt.map p ν).pull (.ordinary ν g w')).comp
      ((witt.map p τ).pull (.ordinary τ f w)) =
      (witt.map p ξ).pull (.ordinary ξ u wu) := by
    apply Base.Arrow.pull_comp
    · subst ξ
      exact RingHom.ext fun _ => rfl
    · exact (LogSch.unitsMap_comp _ _).symm.trans (congrArg LogSch.unitsMap t)
  have := congrArg (fun u => u.H i x) hp
  simpa only [Cx.Hom.comp_H] using! this

end

lemma map_comp (τ : k →+* l) (f : Y.X ⟶ X.X) (w) (ν : l →+* m) (g : Z.X ⟶ Y.X) (w')
    (x : H p X i) :
    map p (ν.comp τ) (g ≫ f) (w_comp w w') i x = map p ν g w' i (map p τ f w i x) :=
  (map_comp_eq p τ f w ν g w' rfl rfl x).symm

lemma map_id (x : H p X i) :
    map p (.id _) (𝟙 X.X) (w_id (𝟙 X)) i x = x := by
  have hp : (witt.map p (.id k)).pull (.ordinary _ _ (w_id (𝟙 X))) = .id _ :=
    Base.Arrow.pull_id (WittVector.map_id k) (LogSch.unitsMap_id _)
  have := congrArg (fun u => u.H i x) hp
  simpa only [Cx.Hom.id_H] using! this

section

variable {X' X'' : SchFT k}

/-- Linear pullback at fixed base. -/
def pull (f : X' ⟶ X) (i : ℤ) :
    H p X i →ₗ[WittVector p k] H p X' i where
  toAddHom := (map p (.id _) f.hom (w_id f) i).toAddHom
  map_smul' r x := by simp

lemma pull_apply (f : X' ⟶ X) (x : H p X i) :
    pull p f i x = map p (.id _) f.hom (w_id f) i x := rfl

@[simp] lemma pull_one (f : X' ⟶ X) :
    pull p f 0 (one p X) = one p X' :=
  map_one p _ _ _

lemma pull_cup (f : X' ⟶ X) (h : i+j=n) (x : H p X i) (y : H p X j) :
    pull p f n (cup h x y) = cup h (pull p f i x) (pull p f j y) :=
  map_cup p _ _ _ _ _ _

@[simp] lemma pull_id (x : H p X i) :
    pull p (𝟙 X) i x = x := map_id p x

lemma pull_comp (f : X' ⟶ X) (g : X'' ⟶ X') (x : H p X i) :
    pull p (g ≫ f) i x = pull p g i (pull p f i x) := by
  rw [pull_apply, pull_apply, pull_apply]
  exact (map_comp_eq p _ _ (w_id f) _ _ (w_id g) (wu := w_id (g ≫ f)) rfl rfl x).symm

end

end H

/-- Absolute Frobenius. -/
abbrev frob (X : SchFT k) : X.X ⟶ X.X :=
  X.X.frobenius p (X.natCast_zero p (CharP.cast_eq_zero _ _))

lemma frob_w (X : SchFT k) :
    frob p X ≫ X.π = X.π ≫ Sp.map (frobenius k p) := by
  rw [← Scheme.frobenius_Sp]
  exact (Scheme.frobenius_naturality ..).symm

variable (k) in
/-- Frobenius on coefficients. -/
abbrev sigma : WittVector p k →+* WittVector p k :=
  WittVector.map (frobenius k p)

/-- Frobenius. -/
def H.phi (X : SchFT k) (i : ℤ) : H p X i →ₛₗ[sigma p k] H p X i :=
  H.map p _ _ (frob_w p X) i

/-! ## Extension of scalars -/

open TensorProduct
variable {K L M : Type} [CommRing K] [CommRing L] [CommRing M]

/-- Scalar extension of crystalline cohomology. -/
def V (X : SchFT k) (e : WittVector p k →+* K) (i : ℤ) :=
  letI := e.toAlgebra
  K ⊗[WittVector p k] H p X i

instance (X : SchFT k) (e : WittVector p k →+* K) (i : ℤ) :
    AddCommGroup (V p X e i) :=
  by unfold V; infer_instance

instance (X : SchFT k) (e : WittVector p k →+* K) (i : ℤ) :
    Module K (V p X e i) := by
  letI := e.toAlgebra
  exact (inferInstance : Module K (K ⊗[WittVector p k] H p X i))

namespace V

variable {p} {X : SchFT k} {i j n : ℤ} (e : WittVector p k →+* K)

def of : H p X i →ₛₗ[e] V p X e i :=
  letI := e.toAlgebra
  (IsBC.tensor (WittVector p k) K (H p X i)).linearMap

theorem isBC : IsBC e (of (X := X) (i := i) e) :=
  letI := e.toAlgebra
  IsBC.tensor (WittVector p k) K (H p X i)

@[elab_as_elim]
lemma induction {e : WittVector p k →+* K} {motive : V p X e i → Prop}
    (smul : ∀ a : K, ∀ x, motive (a • of e x))
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (x : V p X e i) : motive x :=
  (isBC e).induction motive smul add x

variable (X) in
def one : V p X e 0 := of e (H.one p X)

def pair (h : i+j=n) : H p X i →ₛₗ[e] H p X j →ₛₗ[e] V p X e n where
  toFun x := (of e).comp (H.cup h x)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

variable {e}

def cup (h : i+j=n) : V p X e i →ₗ[K] V p X e j →ₗ[K] V p X e n :=
  (isBC e).lift ((isBC e).lift (pair e h).flip).flip

lemma of_cup (h : i+j=n) (x : H p X i) (y : H p X j) :
    of e (H.cup h x y) = cup h (of e x) (of e y) := by
  rw [cup, IsBC.lift_apply, LinearMap.flip_apply, IsBC.lift_apply]
  rfl

@[simp] lemma one_cup (x : V p X e i) : cup (zero_add _) (one X e) x = x := by
  induction x using induction with
  | smul => simp [one, ← of_cup]
  | add _ _ ih jh => rw [map_add, ih, jh]

lemma comm (h : i+j=n) (x : V p X e i) (y : V p X e j) :
    cup h x y = Cx.sign (i*j) • cup (by omega) y x := by
  induction x using induction with
  | add => simp_all [smul_add]
  | smul a x =>
    induction y using induction with
    | add => simp_all [smul_add]
    | smul b y =>
      simp [← of_cup]
      rw [H.comm, map_zsmul]
      rw [smul_comm b a, smul_comm b (Cx.sign _), smul_comm a (Cx.sign _)]

@[simp] lemma cup_one (x : V p X e i) : cup (add_zero _) x (one X e) = x := by
  rw [comm]
  simp

@[elab_as_elim] lemma recSpan {motive : V p X e i → Prop}
    (of : ∀ x, motive (of e x))
    (smul : ∀ (a : K) (x), motive x → motive (a • x))
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (x : V p X e i) : motive x := by
  induction x using induction with
  | smul => exact smul _ _ (of _)
  | add => exact add _ _ ‹_› ‹_›

lemma assoc {k' ij jk : ℤ} (h : i+j=ij) (g : j+k'=jk) (t : ij+k'=n)
    (x : V p X e i) (y : V p X e j) (z : V p X e k') :
    cup t (cup h x y) z = cup (by omega) x (cup g y z) := by
  induction x using recSpan with
  | smul _ _ ih => simp [ih]
  | add _ _ ih jh => simp [ih,jh]
  | of x =>
    induction y using recSpan with
    | smul _ _ ih => simp [ih]
    | add _ _ ih jh => simp [ih,jh]
    | of y =>
      induction z using recSpan with
      | smul _ _ ih => simp [ih]
      | add _ _ ih jh => simp [ih,jh]
      | of z => rw [← of_cup, ← of_cup, ← of_cup, ← of_cup, H.assoc h g t]

variable {Y : SchFT l} {Z : SchFT m}
variable {d : WittVector p l →+* L} {c : WittVector p m →+* M}

section

variable (τ : k →+* l) (f : Y.X ⟶ X.X) (w : f ≫ X.π = Y.π ≫ Sp.map τ)
variable (σ : K →+* L) (s : σ.comp e = d.comp (WittVector.map τ))

/-- Semilinear pull across both scheme base τ and coefficient field σ,
provided the square on coefficients commutes. -/
def map (w : f ≫ X.π = Y.π ≫ Sp.map τ) (σ : K →+* L)
    (s : σ.comp e = d.comp (WittVector.map τ)) (i : ℤ) :
    V p X e i →ₛₗ[σ] V p Y d i :=
  (isBC e).liftₛₗ σ
    { toFun x := of d (H.map p τ f w i x)
      map_add' := by simp
      map_smul' := by
        intro r x
        rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, s, RingHom.comp_apply] }

@[simp] lemma map_of (x : H p X i) :
    map τ f w σ s i (of e x) = of d (H.map p τ f w i x) := by
  rw [map, IsBC.liftₛₗ_apply]
  rfl

lemma map_one : map τ f w σ s 0 (one X e) = one Y d := by
  rw [one, map_of, H.map_one]
  rfl

lemma map_cup (h : i+j=n) (x : V p X e i) (y : V p X e j) :
    map τ f w σ s n (cup h x y) =
      cup h (map τ f w σ s i x) (map τ f w σ s j y) := by
  induction x using recSpan with
  | smul _ _ ih => simp [ih]
  | add _ _ ih jh => simp [ih,jh]
  | of x =>
    induction y using recSpan with
    | smul _ _ ih => simp [ih]
    | add _ _ ih jh => simp [ih,jh]
    | of y => rw [← of_cup, map_of, map_of, map_of, H.map_cup, of_cup]

lemma map_comp_eq (ν : l →+* m) (g : Z.X ⟶ Y.X) (w' : g ≫ Y.π = Z.π ≫ Sp.map ν)
    (ρ : L →+* M) (s' : ρ.comp d = c.comp (WittVector.map ν))
    {ξ : k →+* m} {u : Z.X ⟶ X.X} {wu : u ≫ X.π = Z.π ≫ Sp.map ξ}
    {μ : K →+* M} {su : μ.comp e = c.comp (WittVector.map ξ)}
    (t : ν.comp τ = ξ) (h : g ≫ f = u) (r : ρ.comp σ = μ)
    (x : V p X e i) :
    map ν g w' ρ s' i (map τ f w σ s i x) = map ξ u wu μ su i x := by
  induction x using recSpan with
  | smul _ _ ih => simp [ih, ← r]
  | add _ _ ih jh => simp [ih,jh]
  | of x => rw [map_of, map_of, map_of, H.map_comp_eq p τ f w ν g w' (wu := wu) t h]

end

omit [CharP k p] in
lemma sq_id (e : WittVector p k →+* K) :
    (RingHom.id _).comp e = e.comp (WittVector.map (.id k)) := by
  rw [WittVector.map_id]
  rfl

lemma map_id (x : V p X e i) :
    map (.id k) (𝟙 X.X) (w_id (𝟙 X)) (.id _) (sq_id e) i x = x := by
  induction x using recSpan with
  | smul _ _ ih => simp [ih]
  | add _ _ ih jh => simp [ih,jh]
  | of => rw [map_of, H.map_id]

section

variable (e)
variable {X' X'' : SchFT k}

/-- Ordinary pullback. -/
def pull (f : X' ⟶ X) (i : ℤ) : V p X e i →ₗ[K] V p X' e i :=
  map (.id k) f.hom (w_id f) (.id _) (sq_id e) i

@[simp] lemma pull_of (f : X' ⟶ X) (x : H p X i) :
    pull e f i (of e x) = of e (H.pull p f i x) :=
  map_of _ _ _ _ _ x

@[simp] lemma pull_one (f : X' ⟶ X) :
    pull e f 0 (one X e) = one X' e :=
  map_one _ _ _ _ _

lemma pull_cup (f : X' ⟶ X) (h : i+j=n) (x : V p X e i) (y : V p X e j) :
    pull e f n (cup h x y) = cup h (pull e f i x) (pull e f j y) :=
  map_cup ..

@[simp] lemma pull_id (x : V p X e i) : pull e (𝟙 X) i x = x := map_id x

lemma pull_comp (f : X' ⟶ X) (g : X'' ⟶ X') (x : V p X e i) :
    pull e (g ≫ f) i x = pull e g i (pull e f i x) :=
  (map_comp_eq _ _ (w_id f) _ (sq_id e) _ _ (w_id g) _ (sq_id e)
    (wu := w_id (g ≫ f)) (su := sq_id e) rfl rfl rfl x).symm

end

variable (X e) in
/-- Frobenius over a compatible map on coefficients. -/
def phi (σ : K →+* K) (s : σ.comp e = e.comp (sigma p k)) (i : ℤ) :
    V p X e i →ₛₗ[σ] V p X e i :=
  map _ _ (frob_w p X) σ s i

lemma phi_of (σ : K →+* K) (s : σ.comp e = e.comp (sigma p k)) (x : H p X i) :
    phi X e σ s i (of e x) = of e (H.phi p X i x) :=
  map_of _ _ _ _ _ x

end V
end OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline
