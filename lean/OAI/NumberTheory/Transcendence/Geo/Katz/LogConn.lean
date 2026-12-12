module

public import OAI.NumberTheory.Transcendence.Geo.Log.Family
public import OAI.NumberTheory.Transcendence.Geo.Log.Jet
public import OAI.NumberTheory.Transcendence.Geo.Katz.CellJet
public import OAI.NumberTheory.Transcendence.Geo.Katz.Residue

/-!
# Katz connections for families of log schemes

We translate the jet construction to diff coefficients, then to algebraic
families over a base with a distinguished global 1-form.

The hypotheses correspond to the standard situation of rank one log
cotangent on the base and a locally split log cotangent sequence. They
are phrased as elementary stalk conditions: the given form should span
on the base, and generate a free summand after pullback to the total
space.

This gives the connection (additive operator) on hypercohomology with
relative coefficients. Also provided: naturality for families, Leibniz,
and criteria for lifting at a singularity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory

/-! ## One-forms and jets -/

namespace DiffSh.Allows
variable {X : Site} {Y : Site} {Z : Site} {V : Site}
variable {P : PLRingSh X} {Q : PLRingSh Y} {R : PLRingSh Z} {Q' : PLRingSh V}
variable {D : DiffSh P.log} {E : DiffSh Q.log} {F : DiffSh R.log} {E' : DiffSh Q'.log}
variable {f f' : Geom Y X} {g : Geom Z Y}
variable {φ : P.Map Q f} {φ' : P.Map Q f'} {ψ : Q.Map R g}

lemma omegaSec_congr (h : D.Allows E φ.log) (h' : D.Allows E φ'.log)
    (e : φ.arrow = φ'.arrow) (w : D.omega.Sections) :
    h.omegaMap.sections w = h'.omegaMap.sections w := by
  cases e; rfl

lemma omegaSec_plComp (k : E.Allows F ψ.log) (h : D.Allows E φ.log)
    (w : D.omega.Sections) :
    (k.plComp h).omegaMap.sections w = k.omegaMap.sections (h.omegaMap.sections w) :=
  Sheets.Hom.ext (funext fun x => funext fun _ =>
    (k x).omegaMap_comp (h _) (w _ ()))

lemma omegaSec_triangle (k : E.Allows F ψ.log) (h : D.Allows E φ.log)
    {c : Geom Z X} {χ : P.Map R c} (a : D.Allows F χ.log)
    (e : ψ.arrow.comp φ.arrow = χ.arrow) (w : D.omega.Sections) :
    k.omegaMap.sections (h.omegaMap.sections w) = a.omegaMap.sections w := by
  rw [← omegaSec_plComp]
  exact omegaSec_congr _ _ e w

lemma omegaSec_square (k : E.Allows F ψ.log) (h : D.Allows E φ.log)
    {f' : Geom V X} {g' : Geom Z V} {φ' : P.Map Q' f'} {ψ' : Q'.Map R g'}
    (k' : E'.Allows F ψ'.log) (h' : D.Allows E' φ'.log)
    (e : ψ.arrow.comp φ.arrow = ψ'.arrow.comp φ'.arrow) (w : D.omega.Sections) :
    k.omegaMap.sections (h.omegaMap.sections w) =
      k'.omegaMap.sections (h'.omegaMap.sections w) :=
  (omegaSec_triangle k h (k'.plComp h') e w).trans (omegaSec_plComp ..)

end DiffSh.Allows

variable {J : Type*} [Category* J]

namespace DiffCoeffs

variable {S : Sites J} {T : Sites J}
variable {P : PLRingCoeffs S} {Q : PLRingCoeffs T}
variable {D E : DiffCoeffs P} {D' E' : DiffCoeffs Q}
variable {f : T.Map S} {φ : PLRingCoeffs.Map f P Q}

@[ext]
structure OneForm (D : DiffCoeffs P) where
  app (i : J) : (D.obj i).omega.Sections
  naturality {i j : J} (a : i ⟶ j) :
    (D.move a).omegaMap.sections (app j) = app i

def Allows.pullForm (h : D.Allows D' φ) (w : D.OneForm) : D'.OneForm where
  app i := (h i).omegaMap.sections (w.app i)
  naturality {i j} a := by
    exact (DiffSh.Allows.omegaSec_square (D'.move a) (h j) (h i) (D.move a)
      (φ.naturality a) (w.app j)).trans (congrArg _ (w.naturality a))

def Allows.jet (h : D.Allows E (.id _)) (w : D.OneForm) :
    CDGACoeffs.JetData D.cdga E.cdga where
  π := h.map
  w i t := ((D.obj i).stalk t).gen (w.app i t ())
  global i := (D.obj i).map_ι.global (w.app i).isGlobal
  naturality {i j} a t :=
    ((D.move a t).map_ι (w.app j _ ())).trans
      (congrArg (fun x : (D.obj i).omega.Sections =>
        ((D.obj i).stalk t).ι (x t ())) (w.naturality a))

lemma Allows.jet_stalk (h : D.Allows E (.id _)) (w : D.OneForm) (i : J) (t) :
    ((h.jet w).obj i).stalk t = (h i t).jet (w.app i t ()) := rfl

lemma Allows.jet_comm (h : D.Allows E (.id _)) (h' : D'.Allows E' (.id _))
    (a : D.Allows D' φ) (b : E.Allows E' φ)
    {w : D.OneForm} {w' : D'.OneForm} (e : a.pullForm w = w') :
    (h.jet w).Comm (h'.jet w') a.map b.map := by
  subst w'
  exact fun i t =>
    ⟨((h' i t).map_comp (a i t)).symm.trans ((b i t).map_comp (h i _)),
      (a i t).map_ι (w.app i _ ())⟩

variable {R : Type*} [CommRing R] {σ : ∀ i, R →+* (P.obj i).A.Sections}
variable {r r' : R}

def Allows.jetDeriv (h : D.Allows E (.id _)) (c : E.Over σ) (w : D.OneForm)
    (e : ∀ i t, ((D.obj i).stalk t).dx (σ i r t ()) = σ i r' t () • w.app i t ()) :
    (h.jet w).Deriv c.constMap r r' where
  lift i t := ((D.obj i).stalk t).base (σ i r t ())
  global i := (D.obj i).map_of.global (σ i r).isGlobal
  naturality {i j} a t :=
    ((D.move a t).map_base (σ j r _ ())).trans
      (congrArg (fun x : (P.obj i).A.Sections =>
        ((D.obj i).stalk t).base (x t ())) (c.move a r))
  stalk i t :=
    ⟨(h i t).map_base (σ i r t ()), ((D.obj i).stalk t).base (σ i r' t ()),
      (h i t).map_base (σ i r' t ()), by
        change ((D.obj i).stalk t).cdga.d (((D.obj i).stalk t).of _) = _
        rw [Diff.d_of, ← Diff.ι_dx, e, map_smul, Diff.smul_def]
        rfl⟩

lemma Allows.jetDeriv_exact (h : D.Allows E (.id _)) (c : E.Over σ) (w : D.OneForm)
    (e : ∀ i t, ((D.obj i).stalk t).dx (σ i r t ()) = σ i r' t () • w.app i t ())
    (s : R) (ex : ∀ i t, let d := (D.obj i).stalk t
      d.cdga.TwistExactMod (d.ι (σ i s t () • w.app i t ())) (d.of (σ i r t ()))) :
    (h.jetDeriv c w e).Exact s := by
  intro i t
  refine ⟨_, (h i t).map_base (σ i s t ()), ?_⟩
  have l := ex i t
  dsimp only at l
  rw [map_smul, Diff.smul_def, Diff.of_comm] at l
  exact l

end DiffCoeffs

/-! ## Families of log schemes -/

variable {S T S' T' : LogSch}

namespace LogSch.Hom

abbrev family (p : S ⟶ T) : LogFam T := ⟨S,p⟩

abbrev OneForm (p : S ⟶ T) := p.family.diff.omega.Sections

end LogSch.Hom

namespace LogFam

variable (A : LogFam S) (p : S ⟶ T)

abbrev absDiff : DiffSh A.log := ((post p).obj A).diff

lemma allows_base : p.family.diff.Allows (A.absDiff p) A.π.log :=
  Map.allows (B := p.family) (A := (post p).obj A) (u := 𝟙 T)
    ⟨A.π, (Category.comp_id _).symm⟩

def baseForm (w : p.OneForm) : (A.absDiff p).omega.Sections :=
  (A.allows_base p).omegaMap.sections w

lemma allows_rel : (A.absDiff p).Allows A.diff (.id _) :=
  DiffSh.allows_rel_square (φ := (A.π ≫ p).pl) (φ' := A.π.pl)
    (u := p.pl) (v := .id _) (by
      rw [LogSch.comp_pl]
      exact PLRingSh.Arrow.id_comp _)

/-- Unimodularity condition after pullback. -/
def Unimodular (w : p.OneForm) : Prop :=
  ∀ t : A.X, ∃ v : ((A.absDiff p).stalk t).Omega →ₗ[A.X.Os t] A.X.Os t,
    v (A.baseForm p w t ()) = 1

lemma tower (t : A.X) :
    (p.family.diff.stalk (A.π.hom t)).Tower
      ((A.absDiff p).stalk t) (A.diff.stalk t) (A.π.log.stalk t) :=
  Diff.tower_rel (A.allows_base p t) (A.allows_rel p t)

/-! ### Jet data -/

abbrev absDiffs (F : J ⥤ LogFam S) (p : S ⟶ T) : DiffCoeffs (pls F) :=
  diffs (F ⋙ post p)

lemma abs_allows (F : J ⥤ LogFam S) (p : S ⟶ T) :
    (absDiffs F p).Allows (diffs F) (.id _) :=
  fun i => (F.obj i).allows_rel p

def absForm (F : J ⥤ LogFam S) (p : S ⟶ T) (w : p.OneForm) :
    (absDiffs F p).OneForm where
  app i := (F.obj i).baseForm p w
  naturality {i j} a :=
    DiffSh.Allows.omegaSec_triangle
      (ψ := (F.map a).hom.pl)
      (φ := (F.obj j).π.pl) (χ := (F.obj i).π.pl)
      ((absDiffs F p).move a)
      ((F.obj j).allows_base p) ((F.obj i).allows_base p)
      (by rw [← LogSch.comp_pl, (F.map a).over]) w

def jet (F : J ⥤ LogFam S) (p : S ⟶ T) (w : p.OneForm) :
    CDGACoeffs.JetData (forms (F ⋙ post p)) (forms F) :=
  (abs_allows F p).jet (absForm F p w)

lemma jet_stalk (F : J ⥤ LogFam S) (p : S ⟶ T) (w : p.OneForm)
    (i : J) (t : (F.obj i).X) :
    ((jet F p w).obj i).stalk t =
      ((F.obj i).allows_rel p t).jet ((F.obj i).baseForm p w t ()) := rfl

/-- Elementary hypotheses guaranteeing regularity of the jets. -/
structure Transverse (F : J ⥤ LogFam S) (p : S ⟶ T) (w : p.OneForm) : Prop where
  span (s : S.X) (x : (p.family.diff.stalk s).Omega) :
    ∃ a : S.X.Os s, a • w s () = x
  unimodular (i : J) : (F.obj i).Unimodular p w

/-- Katz connection of a diagram of log families. -/
def conn (F : J ⥤ LogFam S) (p : S ⟶ T) (w : p.OneForm) (W : Cell J) (i : ℤ) :
    AddMonoid.End ((coeffs F).hcell W i) :=
  (jet F p w).conn W i

variable {p} {F : J ⥤ LogFam S} {w : p.OneForm} {W : Cell J} {i : ℤ}

lemma Transverse.regular (h : Transverse F p w) : (jet F p w).Regular :=
  fun j t => ((F.obj j).tower p t).jet_regular (w _ ()) (h.span _) (h.unimodular j t)

/-! ### Scalar compatibility -/

variable {R : Type*} [CommRing R]

/-- Derivative with respect to the base form. No uniqueness assumed. -/
def HasDeriv (p : S ⟶ T) (w : p.OneForm) (r r' : S.X.𝒪.Sections) : Prop :=
  ∀ s : S.X, (p.family.diff.stalk s).dx (r s ()) = r' s () • w s ()

variable {α : R →+* S.X.𝒪.Sections} {r r' : R}

lemma HasDeriv.pull {r r' : S.X.𝒪.Sections} (hr : HasDeriv p w r r') (t : A.X) :
    ((A.absDiff p).stalk t).dx (A.π.mapSec r t ()) =
      A.π.mapSec r' t () • A.baseForm p w t () := by
  have e := congrArg (A.allows_base p t).omegaMap (hr (A.π.hom t))
  rw [Diff.Allows.omegaMap_dx, LinearMap.map_smulₛₗ] at e
  exact e

def jetDeriv (F : J ⥤ LogFam S) (hr : HasDeriv p w (α r) (α r')) :
    (jet F p w).Deriv (constMap F α) r r' :=
  (abs_allows F p).jetDeriv (diffs_over F α) (absForm F p w)
    (fun j t => hr.pull (F.obj j) t)

theorem Transverse.conn_smul (h : Transverse F p w) (hr : HasDeriv p w (α r) (α r'))
    (x : (coeffs F).hcell W i) :
    letI : (coeffs F).Scalar R := (constMap F α).scalar
    conn F p w W i (r • x) = r • conn F p w W i x + r' • x :=
  (jetDeriv F hr).conn_smul h.regular x

/-- Stalkwise condition for lifting past a singularity. -/
def TwistExact (A : LogFam S) (p : S ⟶ T) (w : p.OneForm)
    (r s : S.X.𝒪.Sections) : Prop :=
  ∀ t : A.X, let d := (A.absDiff p).stalk t
    d.cdga.TwistExactMod (d.ι (A.π.mapSec s t () • A.baseForm p w t ()))
      (d.of (A.π.mapSec r t ()))

lemma jetDeriv_exact (hr : HasDeriv p w (α r) (α r')) (s : R)
    (ex : ∀ j, (F.obj j).TwistExact p w (α r) (α s)) :
    (jetDeriv F hr).Exact s :=
  (abs_allows F p).jetDeriv_exact (diffs_over F α) (absForm F p w)
    (fun j t => hr.pull (F.obj j) t) s ex

theorem Transverse.conn_lift (h : Transverse F p w) (hr : HasDeriv p w (α r) (α r'))
    {s u : R} (e : r' = s * r - r * u)
    (ex : ∀ j, (F.obj j).TwistExact p w (α r) (α s))
    (y t : (coeffs F).hcell W i) :
    letI : (coeffs F).Scalar R := (constMap F α).scalar
    conn F p w W i y - s • y = r • t →
      ∃ x, r • x = y ∧ conn F p w W i x - u • x = t :=
  (jetDeriv F hr).conn_lift h.regular e (jetDeriv_exact hr s ex) y t

/-! ### Naturality along squares -/

variable {p' : S' ⟶ T'} {u : S' ⟶ S} {v : T' ⟶ T}
variable {A} {A' : LogFam S'} {F' : J ⥤ LogFam S'} {w' : p'.OneForm}

lemma allows_square (e : u ≫ p = p' ≫ v) :
    p.family.diff.Allows p'.family.diff u.log :=
  Map.allows (u := v) (A := p'.family) (B := p.family) ⟨u,e⟩

lemma Map.abs_allows (f : A'.Map A u) (e : u ≫ p = p' ≫ v) :
    (A.absDiff p).Allows (A'.absDiff p') f.hom.log :=
  Map.allows (u := v) (A := (LogFam.post p').obj A') (B := (LogFam.post p).obj A)
    ⟨_, show f.hom ≫ A.π ≫ p = (A'.π ≫ p') ≫ v from by
      rw [← Category.assoc, f.w, Category.assoc, e, Category.assoc]⟩

lemma Map.baseForm_square (f : A'.Map A u) (e : u ≫ p = p' ≫ v)
    (hew : (allows_square e).omegaMap.sections w = w') :
    (f.abs_allows e).omegaMap.sections (A.baseForm p w) =
      A'.baseForm p' w' := by
  subst w'
  exact DiffSh.Allows.omegaSec_square
    (φ := A.π.pl) (ψ := f.hom.pl) (φ' := u.pl) (ψ' := A'.π.pl)
    (f.abs_allows e) (A.allows_base p) (A'.allows_base p') (allows_square e)
    (by rw [← LogSch.comp_pl, f.w, LogSch.comp_pl]) w

lemma DMap.abs_allows (f : DMap F' F u) (e : u ≫ p = p' ≫ v) :
    (absDiffs F p).Allows (absDiffs F' p') f.plsMap :=
  fun j => (f.app j).abs_allows e

lemma DMap.jet_comm (f : DMap F' F u) (e : u ≫ p = p' ≫ v)
    (hew : (allows_square e).omegaMap.sections w = w') :
    (jet F p w).Comm (jet F' p' w') (f.abs_allows e).map f.formsMap :=
  DiffCoeffs.Allows.jet_comm _ _ (f.abs_allows e) f.allows
    (DiffCoeffs.OneForm.ext <| funext fun j => (f.app j).baseForm_square e hew)

theorem DMap.conn_hcell (f : DMap F' F u) (e : u ≫ p = p' ≫ v)
    (hew : (allows_square e).omegaMap.sections w = w')
    (h : Transverse F p w) (h' : Transverse F' p' w')
    (x : (coeffs F).hcell W i) :
    conn F' p' w' W i (f.coeffArrow.hcell W i x) =
      f.coeffArrow.hcell W i (conn F p w W i x) :=
  (f.jet_comm e hew).conn h.regular h'.regular x

/-! ### Polynomial base scalars -/

namespace HasDeriv

variable {x x' y y' : S.X.𝒪.Sections}

lemma zero : HasDeriv p w 0 0 := by
  intro s
  simp

lemma one : HasDeriv p w 1 0 := by
  intro s
  simp [Diff.dx_one]

lemma add (hx : HasDeriv p w x x') (hy : HasDeriv p w y y') :
    HasDeriv p w (x + y) (x' + y') := by
  intro s
  simp [hx s, hy s, add_smul]

lemma sub (hx : HasDeriv p w x x') (hy : HasDeriv p w y y') :
    HasDeriv p w (x - y) (x' - y') := by
  intro s
  simp [hx s, hy s, sub_smul]

lemma mul (hx : HasDeriv p w x x') (hy : HasDeriv p w y y') :
    HasDeriv p w (x * y) (x' * y + x * y') := by
  intro s
  rw [mul_comm x', add_comm]
  simp [Diff.dx_mul, hx s, hy s, add_smul, mul_smul]

lemma constBase (z : T.X.𝒪.Sections) : HasDeriv p w (p.mapSec z) 0 := by
  intro s
  exact (Diff.rel_dx (p.log.stalk s) (z _ ())).trans
    (zero_smul (S.X.Os s) (w s ())).symm

open Polynomial

lemma polynomial (β : R[X] →+* S.X.𝒪.Sections)
    (hc : ∀ a, HasDeriv p w (β (C a)) 0) (hx : HasDeriv p w (β Polynomial.X) x')
    (q : R[X]) : HasDeriv p w (β q) (β (derivative q) * x') := by
  induction q using Polynomial.induction_on with
  | C => simpa using hc _
  | add q r h k =>
    rw [map_add, map_add, map_add, add_mul]
    exact h.add k
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one,
      map_add, map_mul, map_mul β (_root_.Polynomial.derivative _),
      add_mul, mul_right_comm _ _ x']
    exact h.mul hx

lemma polynomial_mul (β : R[X] →+* S.X.𝒪.Sections) (d : R[X])
    (hc : ∀ a, HasDeriv p w (β (C a)) 0) (hx : HasDeriv p w (β Polynomial.X) (β d))
    (q : R[X]) : HasDeriv p w (β q) (β (derivative q * d)) := by
  rw [map_mul]; exact polynomial β hc hx _

end HasDeriv

open Polynomial

/-- For logarithmic families over the complex affine line, criterion for
freeness (given finiteness) and residue exponent bounds. -/
theorem Transverse.logConnection (h : Transverse F p w)
    (β : ℂ[X] →+* S.X.𝒪.Sections) (d : ℂ[X])
    (hc : ∀ a, HasDeriv p w (β (C a)) 0)
    (hx : HasDeriv p w (β Polynomial.X) (β d))
    (hd : ∀ z, d.eval z = 0 → (derivative d).eval z ≠ 0)
    (ht : ∀ z, d.eval z = 0 → ∀ s, (s / (derivative d).eval z).re ∉ Set.Ico 0 1 →
      ∀ j, (F.obj j).TwistExact p w (β (Polynomial.X - C z)) (β (C s)))
    (W : Cell J) (i : ℤ) :
    letI : (coeffs F).Scalar ℂ[X] := (constMap F β).scalar
    Katz.LogConnection d (conn F p w W i) := by
  let : (coeffs F).Scalar ℂ[X] := (constMap F β).scalar
  refine ⟨fun r x => h.conn_smul (HasDeriv.polynomial_mul β d hc hx r) x, hd, ?_⟩
  intro z q hq s hs y t
  exact h.conn_lift (HasDeriv.polynomial_mul β d hc hx (Polynomial.X - C z))
    (by rw [map_sub, derivative_X, derivative_C, sub_zero, one_mul, hq]; ring)
    (ht z (by rw [hq]; simp) s (by rw [hq]; simpa [derivative_mul] using hs)) y t

lemma HasDeriv.square (e : u ≫ p = p' ≫ v)
    (hew : (allows_square e).omegaMap.sections w = w')
    {r r'} (hr : HasDeriv p w r r') :
    HasDeriv p' w' (u.mapSec r) (u.mapSec r') := by
  subst w'
  intro s
  have a := congrArg (allows_square e s).omegaMap (hr (u.hom s))
  rw [Diff.Allows.omegaMap_dx, LinearMap.map_smulₛₗ] at a
  exact a

end LogFam
end OAI.NumberTheory.Transcendence
