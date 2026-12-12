module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.Packet
public import OAI.NumberTheory.Transcendence.MumfordTate.F.GoodLevels
public import OAI.NumberTheory.Transcendence.Deep.Lisse.EtFieldPath
import Mathlib.RingTheory.Valuation.Integral

/-!
# Actual arithmetic paths

We implement the trace kit on the punctured measuring line,
using finite paths of its small étale site. We prove the algebraic
cover and label-separator assertions. Also:
* descent to a good model from triviality on the corresponding kernel;
* lifting paths in a family, matching radicals and roots of unity;
* assembly of level packets given the marks.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MeasureET

open Curves EtSite OverPoint Site AlgebraicGeometry


namespace TracePt

variable {L : Line ℚ} (y : TracePt L)

def evHom : L.R →+* y.Ω :=
  (L.eval (algebraMap ℚ y.Ω) y.x y.ok.isUnit).toRingHom

@[simp] theorem evHom_t : y.evHom L.t = y.x := L.eval_t ..

abbrev geo : (EtSite (Sp L.R)).pt := .ofRing y.evHom

theorem rv_geo : y.geo.rv = y.evHom := rv_ofRing _

@[simp] theorem rv_geo_t : y.geo.rv L.t = y.x := by rw [rv_geo, evHom_t]

def fiber (A : Cover L) : Sol y.geo.rv A ≃ y.Fiber A :=
  (solCast y.rv_geo).trans (A.fiberEquiv _ y.ok.isUnit).symm

@[simp] theorem fiber_apply (A : Cover L) (s) (a : A) :
    (y.fiber A s).val a = s a := rfl

theorem hom_ext (f : L.R →+* y.Ω) (h : f L.t = y.x) : f = y.geo.rv := by
  let s (f : L.R →+* y.Ω) : Sol (algebraMap ℚ y.Ω) L.R :=
    ⟨f, DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ _)) _)⟩
  have : s f = s y.geo.rv := L.sol_ext (h.trans y.rv_geo_t.symm)
  exact congrArg Sol.toRingHom this

def lift {R : Type} [CommRing R] (σ : L.R →+* R) (f : R →+* y.Ω)
    (h : f (σ L.t) = y.x) : y.geo.Lift (Sp.map σ) :=
  .ofRing _ (y.hom_ext _ h)

theorem rv_lift {R : Type} [CommRing R] (σ : L.R →+* R) (f : R →+* y.Ω)
    (h : f (σ L.t) = y.x) : (y.lift σ f h).up.rv = f := Lift.rv_ofRing _ _

def Hom.embedding {y z : TracePt L} (i : y.Hom z) : EtEmbedding y.geo z.geo :=
  .ofRing i.f (z.hom_ext _ (by rw [RingHom.comp_apply, rv_geo_t]; exact i.map_x))

end TracePt

namespace ArithKit

open MumfordTate.L

variable (B : Base)

theorem on_a : B.line.d.eval B.a ≠ 0 := fun e =>
  B.anchor.prop ((B.line.mem_poles _ _).mpr (by
    change B.line.d.eval₂ (algebraMap ℚ ℂ) (B.a : ℂ) = 0
    rw [← eq_ratCast (algebraMap ℚ ℂ), Polynomial.eval₂_at_apply, e, map_zero]))

abbrev base := TracePt.rat qbar (on_a B)

abbrev point := (base B).geo

abbrev Γ := EtPath (point B) (point B)

abbrev Arrow (y : TracePt B.line) := EtPath (point B) y.geo

def d := Sp.map (algebraMap ℚ B.line.R)

def gal : Γ B →* GQ := EtSite.gal (d B)

def sectionGal : GQ →* Γ B where
  toFun σ := (TracePt.gal (on_a B) σ).embedding.path
  map_one' := EtEmbedding.id_path
  map_mul' σ τ := EtEmbedding.comp_path (TracePt.gal (on_a B) τ).embedding
    (TracePt.gal (on_a B) σ).embedding

def equation (n : ℕ) [NeZero n] : EtRoot B.line.R :=
  ⟨n, NeZero.ne _, B.line.t, ((B.ordinary_iff _).mp B.ordinary_line_t).1,
    by
      rw [← map_natCast (algebraMap ℚ B.line.R)]
      exact (show IsUnit (n : ℚ) by simp [NeZero.ne]).map _⟩

def roots (y : TracePt B.line) (n : ℕ) [NeZero n] :
    y.Root n ≃ (equation B n).Roots y.geo :=
  Equiv.subtypeEquivRight fun _ => by dsimp [equation]; rw [y.rv_geo_t]

variable {y z : TracePt B.line}

def root (g : Arrow B y) (n : ℕ) [NeZero n] :
    (base B).Root n ≃ y.Root n :=
  (roots B _ n).trans (((equation B n).tr g).trans (roots B _ n).symm)

theorem moves (g : Arrow B y) (n : ℕ) [NeZero n] (u : (base B).Root n) :
    (equation B n).Moves g u (root B g n u) :=
  (equation B n).moves_tr g (roots B _ n u)

theorem root_pre (g : Arrow B y) (k : Γ B) (n : ℕ) [NeZero n] (u : (base B).Root n) :
    root B (k.trans g) n u = root B g n (root B (y := base B) k n u) :=
  Subtype.ext ((moves B (k.trans g) n u).unique
    ((moves B (y := base B) k n u).trans (moves B g n _)))

theorem root_refl (n : ℕ) [NeZero n] (u : (base B).Root n) :
    root B (y := base B) (.refl _) n u = u :=
  Subtype.ext (moves B _ n u).eq_refl.symm

def rootAct (n : ℕ) [NeZero n] : Γ B →* Equiv.Perm ((base B).Root n) where
  toFun k := root B k n
  map_one' := Equiv.ext (root_refl B n)
  map_mul' g k := Equiv.ext (root_pre B g k n)

theorem gal_sectionGal (σ : GQ) : gal B (sectionGal B σ) = σ := by
  rw [gal]
  ext a : 1
  rw [gal_apply, show sectionGal B σ = (TracePt.gal (on_a B) σ).embedding.path from rfl,
    inc_eq _ _ _ (EtEmbedding.sendPath_path _ _)]
  rfl

/-- Trace kit of arithmetic paths of the punctured line. -/
abbrev kit : TraceKit B.line B.a where
  ha := on_a B
  Γ := Γ B
  gal := gal B
  continuous_gal := EtSite.continuous_gal _
  sectionGal := sectionGal B
  gal_sectionGal := gal_sectionGal B
  rootAct := rootAct B
  locallyConstant_rootAct n _ :=
    (equation B n).locallyConstant_tr.comp fun e =>
      (roots B (base B) n).trans (e.trans (roots B (base B) n).symm)

  Arrow := Arrow B
  nonempty _ := path_nonempty ..
  pre g k := k.trans g
  pre_one _ := FPath.refl_trans _
  pre_mul _ _ _ := rfl
  bijective_pre g := FPath.trans_right_bijective g
  changePt i g := g.trans i.embedding.path
  change_id g := by rw [show (TracePt.Hom.id _).embedding = EtEmbedding.id _ from rfl,
    EtEmbedding.id_path, FPath.trans_refl]
  change_comp i j g := by rw [show (j.comp i).embedding = j.embedding.comp i.embedding from rfl,
    EtEmbedding.comp_path, FPath.trans_assoc]
  change_pre _ _ _ := rfl
  inc := inc (d B)
  inc_pre g s t := by rw [inc_trans, gal, gal_apply]; rfl
  inc_change i g t := by rw [inc_trans_embedding]; rfl
  root := root B
  root_pre := root_pre B
  root_change i g n _ t := (moves B _ n t).unique ((moves B g n t).embedding i.embedding)
  root_mul g n _ s hs t u hu := (moves B g n u).unique (by
    rw [hu]
    exact (moves B g n t).mul_root (algebraMap ℚ _) s hs)
  root_pow g m n _ _ k h t u hu := (moves B g m u).unique (by
    rw [hu]
    exact (moves B g n t).pow _ _ h rfl)
  start := .refl _
  inc_start t := by rw [inc_refl]; rfl
  root_start := root_refl B
  change_start _ := (FPath.refl_trans _).trans (FPath.trans_refl _).symm

variable {I : Type}

/-- A realization on a cover of an action. -/
structure Model (act : Γ B →* Equiv.Perm I) (A : Cover B.line) where
  equiv : I ≃ Sol (point B).rv A
  action (k : Γ B) (i : I) : k.trSol (equiv i) = equiv (act k i)

theorem realize [Finite I] (act : Γ B →* Equiv.Perm I) (hc : IsLocallyConstant act) :
    ∃ A, Nonempty (Model B act A) := by
  obtain ⟨A, _, _, _, _, e, he⟩ := EtSite.realize act hc
  exact ⟨Cover.ofRing _ A, ⟨⟨e, he⟩⟩⟩

abbrev baseC := (kit B).baseC

abbrev startC : Arrow B (baseC B) := (kit B).startC

theorem startC_path : startC B = (kit B).complex.embedding.path := FPath.refl_trans _

theorem trSol_startC {A : Cover B.line} (s : Sol (point B).rv A) (a : A) :
    (startC B).trSol s a = ((s a : qbar) : ℂ) := by
  rw [startC_path, EtEmbedding.path_trSol]
  rfl

namespace Model

variable {B} {act : Γ B →* Equiv.Perm I} {A : Cover B.line} (m : Model B act A)
variable {y z : TracePt B.line}

/-- Coordinates along a path. -/
def atPath (g : Arrow B y) : I ≃ y.Fiber A :=
  m.equiv.trans (g.trSol.trans (y.fiber A))

theorem atPath_apply (g : Arrow B y) (i : I) (a : A) :
    (m.atPath g i).val a = g.trSol (m.equiv i) a := rfl

theorem atPath_pre (g : Arrow B y) (k : Γ B) (i : I) :
    m.atPath (k.trans g) i = m.atPath g (act k i) := by
  change y.fiber A ((k.trans g).trSol _) = _
  rw [FPath.trSol_trans, Equiv.trans_apply, m.action]
  rfl

def trace : (kit B).SheetTrace act A where
  atPath := m.atPath
  pre := m.atPath_pre
  changePt i g u t := by
    rw [atPath_apply, atPath_apply]
    change (g.trans i.embedding.path).trSol _ _ = _
    rw [FPath.trSol_trans, Equiv.trans_apply, EtEmbedding.path_trSol]
    rfl
  realize_end f hf := by
    obtain ⟨j, hj⟩ := full (fun s => m.equiv (f (m.equiv.symm s))) (fun k s => by
      obtain ⟨i, rfl⟩ := m.equiv.surjective s
      rw [m.action, m.action, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hf])
    refine ⟨j, fun y g i => Sol.ext fun t => ?_⟩
    change ((g.trSol (m.equiv i)).comp j) t = g.trSol (m.equiv (f i)) t
    rw [← FPath.trSol_comp, hj, Equiv.symm_apply_apply]

abbrev sheet : I ≃ B.Sheet A := m.trace.baseC

theorem sheet_apply (i : I) (a : A) :
    (m.sheet i).val a = ((m.equiv i a : qbar) : ℂ) := trSol_startC B _ _

theorem separator {J : Type} [Finite J] (actQ : GQ →* Equiv.Perm J)
    (hc : IsLocallyConstant actQ) (label : I → J)
    (h : ∀ k i, label (act k i) = actQ (gal B k) (label i)) :
    ∃ η : J → qbar, Function.Injective η ∧ (∀ σ j, η (actQ σ j) = σ (η j)) ∧
      ∃ a : A, _root_.IsIntegral ℚ a ∧ ∀ i, (m.sheet i).val a = (η (label i) : ℂ) := by
  obtain ⟨η, hη, eqv, a, ha, he⟩ := EtSite.separator (x := point B) actQ hc
    (fun s => label (m.equiv.symm s)) fun k s => by
      obtain ⟨i, rfl⟩ := m.equiv.surjective s
      rw [m.action, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact h ..
  exact ⟨η, hη, eqv, a, ha, fun i => by rw [sheet_apply, he, Equiv.symm_apply_apply]⟩

end Model

section Lift

variable {S : Type} [CommRing S] {σ : B.line.R →+* S}

/-- Continue along a path upstairs. -/
def extend (g : Arrow B y) (t : y.geo.Lift (Sp.map σ))
    (u : z.geo.Lift (Sp.map σ)) (p : EtPath t.up u.up) : Arrow B z :=
  g.trans (t.pushPath u p)

variable (g : Arrow B y) (t : y.geo.Lift (Sp.map σ))
  (u : z.geo.Lift (Sp.map σ)) (p : EtPath t.up u.up)


theorem extend_mu (n : ℕ) [NeZero n] (r : qbar) (a : S) (ha : a ^ n = 1)
    (e : (kit B).inc g r = t.up.rv a) :
    (kit B).inc (extend B g t u p) r = u.up.rv a :=
  Lift.mu_pushPath (algebraMap ℚ _) g t u p n a ha r e

theorem extend_root (n : ℕ) [NeZero n] (r : (kit B).Root n)
    (a : S) (ha : a ^ n = σ B.line.t)
    (e : ((kit B).root g n r).val = t.up.rv a) :
    ((kit B).root (extend B g t u p) n r).val = u.up.rv a := by
  change (root B g n r).val = _ at e
  apply (moves B (extend B g t u p) n r).unique
  apply (moves B g n r).trans
  rw [e]
  exact t.moves_pushPath _ _ _ a ha

end Lift

section Integral

open MumfordTate.F
open scoped Polynomial

theorem coord_domain (R : Type) [CommRing R] [IsDomain R] : IsDomain (B.Coord R) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors
      (show B.dOver R ≠ 0 from mul_ne_zero Polynomial.X_ne_zero (B.QOver_ne_zero _)))

theorem coord_normal (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] :
    IsIntegrallyClosed (B.Coord R) :=
  isIntegrallyClosed_of_isLocalization _ _
    (powers_le_nonZeroDivisors_of_noZeroDivisors
      (show B.dOver R ≠ 0 from mul_ne_zero Polynomial.X_ne_zero (B.QOver_ne_zero _)))

attribute [local instance] coord_domain coord_normal

theorem subring_ext {O : Subring ℚ} {K : Type} [Field K] [CharZero K]
    (f g : O →+* K) (r : O) : f r = g r := by
  let q : ℚ := r
  have e : r * q.den = (q.num : O) := Subtype.ext (by simpa only [Subring.coe_mul,
    SubringClass.coe_natCast, SubringClass.coe_intCast] using Rat.mul_den_eq_num q)
  apply mul_right_cancel₀ (show (q.den : K) ≠ 0 by exact_mod_cast q.den_ne_zero)
  have h (i : O →+* K) : i r * q.den = (q.num : K) := by simpa using congrArg i e
  rw [h, h]


theorem line_ext {K : Type} [Field K] [CharZero K] (f g : B.line.R →+* K)
    (e : f B.line.t = g B.line.t) : f = g := by
  let s (i : B.line.R →+* K) : Sol (algebraMap ℚ K) B.line.R :=
    ⟨i, DFunLike.congr_fun (Subsingleton.elim (i.comp _) _)⟩
  have : s f = s g := B.line.sol_ext e
  exact congrArg Sol.toRingHom this

variable (O : Subring ℚ)

theorem extend_coord {K : Type} [Field K] [CharZero K] (g : B.Coord O →+* K) :
    ∃ f : B.line.R →+* K, f.comp (algebraMap (B.Coord O) _) = g := by
  let s := B.line.eval (algebraMap ℚ K) (g (B.t O))
    ((B.ordinary_iff_line _ _).mp ((B.ordinary_t _).map g))
  refine ⟨s.toRingHom, B.coord_ext (fun r => subring_ext ((s.toRingHom.comp _).comp _)
    (g.comp _) r) ?_⟩
  rw [RingHom.comp_apply, algebraMap_coord_t]
  exact B.line.eval_t ..


theorem coord_integral [IsIntegrallyClosed O] :
    IsIntegrallyClosedIn (B.Coord O) B.line.R := by
  let i := algebraMap (B.Coord O) B.line.R
  have : CharZero B.line.R := (base B).evHom.charZero
  have : CharZero (B.Coord O) := i.charZero
  let j := algebraMap (B.Coord O) (FractionRing (B.Coord O))
  obtain ⟨f, hf⟩ := extend_coord B O j
  replace hf := DFunLike.congr_fun hf
  let e := algebraMap B.line.R (FractionRing B.line.R)
  have hi : Function.Injective i := Function.Injective.of_comp (f := f) (by
    rw [show f ∘ i = j from funext hf]
    exact IsFractionRing.injective _ _)
  have he : Function.Injective (e.comp i) := (IsFractionRing.injective B.line.R (FractionRing B.line.R)).comp hi
  have fac : (IsFractionRing.lift he).comp f = e := by
    apply line_ext
    rw [← algebraMap_coord_t B O, RingHom.comp_apply]
    rw [show f _ = _ from hf (B.t O)]
    exact IsFractionRing.lift_algebraMap ..
  let g : B.line.R →ₐ[B.Coord O] FractionRing (B.Coord O) := ⟨f, hf⟩
  have h : Function.Injective ((IsFractionRing.lift he).comp f) := by
    rw [fac]; exact IsFractionRing.injective _ _
  apply g.isIntegrallyClosedIn (Function.Injective.of_comp (f := IsFractionRing.lift he) h)
  exact coord_normal B O

end Integral

section Good

open MumfordTate.F

attribute [local instance] coord_domain coord_integral

variable (q : Nat.Primes)

abbrev coeff := (Rat.padicValuation q.val).integer

theorem coeff_int_unit (m : ℤ) : IsUnit (m : coeff q) ↔ ¬(q.val : ℤ) ∣ m := by
  rw [(Valuation.integer.integers _).isUnit_iff_valuation_eq_one,
    map_intCast, Rat.padicValuation_cast, Int.padicValuation_eq_one_iff]

theorem coeff_unit (n : ℕ) : IsUnit (n : coeff q) ↔ q.val.Coprime n := by
  simpa [q.property.coprime_iff_not_dvd, Int.natCast_dvd_natCast] using coeff_int_unit q n

theorem coeff_nonunit : ¬ IsUnit (q.val : coeff q) := by
  rw [coeff_unit, q.property.coprime_iff_not_dvd]
  simp

abbrev coord := B.Coord (coeff q)

abbrev model := spMap (algebraMap (coord B q) B.line.R)

/-- Loops that become trivial over the model localized at q. -/
def bad (k : Γ B) : Prop := (model B q).sendPath k = 1

theorem Model.good {act : Γ B →* Equiv.Perm I} {A : Cover B.line} (m : Model B act A)
    (h : ∀ k, bad B q k → act k = 1) : GoodModel B A q.val := by
  obtain ⟨D, _, _, _, _, iso⟩ := EtSite.descend (R := coord B q) (point B) A (fun k hk => by
    ext s : 1
    obtain ⟨i, rfl⟩ := m.equiv.surjective s
    rw [m.action, h k hk]
    rfl)
  exact ⟨_, coeff_nonunit q, D, _, _, inferInstance, inferInstance, iso⟩

variable {B q} {k : Γ B}

theorem bad_rootAct (hk : bad B q k) (n : ℕ) [NeZero n] (hn : q.val.Coprime n) :
    rootAct B n k = 1 := by
  let P : EtRoot (coord B q) :=
    ⟨n, NeZero.ne _, B.t (coeff q),
      ((B.ordinary_iff _).mp (B.ordinary_t _)).1, by
        rw [← map_natCast (algebraMap (coeff q) _)]
        exact ((coeff_unit q n).mpr hn).map _⟩
  have e : P.base (algebraMap _ B.line.R) = equation B n :=
    EtRoot.ext rfl (algebraMap_coord_t ..)
  apply Equiv.ext
  intro u
  have h := moves B (y := base B) k n u
  rw [← e] at h
  have := P.moves_base (algebraMap _ B.line.R) k h
  unfold bad model at hk
  rw [hk] at this
  exact Subtype.ext this.eq_refl.symm


theorem bad_mu (hk : bad B q k) (n : ℕ) [NeZero n] (hn : q.val.Coprime n)
    (s : qbar) (hs : s ^ n = 1) : gal B k s = s := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (B.a : qbar) (NeZero.pos n)
  have hst : (s * t)^n = (B.a : qbar) := by rw [mul_pow, hs, one_mul, ht]
  have : t ≠ 0 := fun e =>
    (show (B.a : qbar) ≠ 0 by exact_mod_cast B.pos.ne') (by rw [← ht, e, zero_pow (NeZero.ne _)])
  have e := (kit B).rootAct_mul k n s hs ⟨t, ht⟩ ⟨s*t, hst⟩ rfl
  rw [show (kit B).rootAct n k = 1 from bad_rootAct hk n hn] at e
  exact mul_right_cancel₀ this e.symm


open Filter

theorem eventually_coeff_unit {m : ℤ} (h : m ≠ 0) :
    ∀ᶠ q : Nat.Primes in cofinite, IsUnit (m : coeff q) := by
  have e : ∀ᶠ q : Nat.Primes in cofinite, m.natAbs < q.val :=
    (Subtype.val_injective.tendsto_cofinite).eventually
      (by simpa [Nat.cofinite_eq_atTop] using eventually_gt_atTop m.natAbs)
  exact e.mono fun q hq => (coeff_int_unit q m).mpr fun d =>
    hq.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr h) (by
      simpa using Int.natAbs_dvd_natAbs.mpr d))

end Good

section Levels

open Matrix Filter

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]

/-- The specific trace representation we will obtain on the arithmetic kit. -/
structure Report (C : Core T F) (ρ : GQ →* GL T ZHat) where
  rho : Γ C.toBase →* GL (F ⊕ T) ZHat
  continuous_rho : Continuous rho
  rho₂₁ (γ) : (rho γ).val.toBlocks₂₁ = 0
  rho₂₂ (γ) : (rho γ).val.toBlocks₂₂ = (ρ (gal C.toBase γ)).val
  arch : C.Loop → Γ C.toBase
  rho_arch (p) : rho (arch p) = GeneralLinearGroup.map (algebraMap ℤ _) (C.M p)
  gal_arch (p) : gal C.toBase (arch p) = 1

namespace Report

variable {C : Core T F} {ρ : GQ →* GL T ZHat} (R : Report C ρ)

abbrev rep : TraceRep C ρ :=
  { R with toTraceKit := kit C.toBase }

def Clear (q : Nat.Primes) : Prop :=
  ∀ (m : ℕ) [NeZero m], q.val.Coprime m →
    ∀ γ, bad C.toBase q γ → R.rep.rhoMod m γ = 1


theorem goodModel {act : Γ C.toBase →* Equiv.Perm I} {A : Cover C.line}
    (m : Model C.toBase act A) {q : Nat.Primes} (hq : R.Clear q)
    (h : R.rep.FactorsAway q.val act) : MumfordTate.F.GoodModel C.toBase A q.val := by
  obtain ⟨ℓ, _, n, _, hℓ, hn, h⟩ := h
  exact Model.good _ q m fun k hk => h k (hq _ hℓ k hk)
    (bad_rootAct hk n hn) (bad_mu hk n hn)

variable (n : ℕ) [NeZero n]

def action (J : Type) [Fintype J] [DecidableEq J] : GL J (ZMod n) →* Equiv.Perm (J → ZMod n) where
  toFun g :=
    { toFun := (g.val *ᵥ ·)
      invFun := ((g⁻¹).val *ᵥ ·)
      left_inv v := by simp
      right_inv v := by simp }
  map_one' := by ext v : 1; simp
  map_mul' := by intros; ext v : 1; simp

def full : Γ C.toBase →* Equiv.Perm (F ⊕ T → ZMod n) :=
  (action n _).comp (R.rep.rhoMod n)

theorem lc_full : IsLocallyConstant (R.full n) :=
  (R.rep.locallyConstant_rhoMod n).comp (action n _)

theorem labels : R.rep.Labels n (R.full n) id := fun _ _ => rfl

theorem factorsAway {q : ℕ} (h : q.Coprime n) :
    R.rep.FactorsAway q (R.full n) :=
  ⟨n, inferInstance, n, inferInstance, h, h, fun k hk _ _ => by
    rw [full, MonoidHom.comp_apply, hk, map_one]⟩

def topAct (ρ : GQ →* GL T ZHat) : GQ →* Equiv.Perm (T → ZMod n) :=
  (action n _).comp ((GeneralLinearGroup.map (ZHat.mod n)).comp ρ)

theorem top_full (k : Γ C.toBase) (v : F ⊕ T → ZMod n) :
    (R.full n k v) ∘ Sum.inr = topAct n ρ (gal C.toBase k) (v ∘ Sum.inr) := by
  change ((R.rep.rhoMod n k).val *ᵥ v) ∘ Sum.inr = _
  rw [← fromBlocks_toBlocks (R.rep.rhoMod n k).val, fromBlocks_mulVec, R.rep.rhoMod₂₁,
    R.rep.rhoMod₂₂, zero_mulVec, zero_add]
  rfl

include R in
theorem lc_topAct : IsLocallyConstant (topAct n ρ) := by
  have cont : Continuous (gal C.toBase) := R.rep.continuous_gal
  have qmap := cont.isClosedMap.isQuotientMap cont
    (Function.RightInverse.surjective (gal_sectionGal _))
  suffices h : IsLocallyConstant ((topAct n ρ) ∘ gal C.toBase) from
    fun s => qmap.isOpen_preimage.mp (h s)
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro k
  obtain ⟨U, ho, hk, h⟩ := (R.lc_full n).exists_open k
  exact ⟨U, ho, hk, fun l hl => Equiv.ext fun v => by
    have e (m) : ((topAct n ρ) ∘ gal C.toBase) m v =
        (R.full n m (Sum.elim 0 v)) ∘ Sum.inr :=
      (R.top_full n m (Sum.elim 0 v)).symm
    rw [e, e, h l hl]⟩

/-- If one can mark the full covers with the right labels, then levels
exist with good reduction at all clear primes coprime to the level. -/
theorem levels (h : ∀ (A : Cover C.line) (m : Model C.toBase (R.full n) A),
    ∃ mark : Mark C n A, ∀ i, mark.label (m.sheet i) = i) :
    ∃ l : Level C ρ n, ∀ q : Nat.Primes, R.Clear q → q.val.Coprime n →
      MumfordTate.F.GoodModel C.toBase l.A q.val := by
  obtain ⟨A, m⟩ := realize C.toBase (R.full n) (R.lc_full n)
  obtain ⟨m⟩ := m
  obtain ⟨mark, hm⟩ := h A m
  have bij : Function.Bijective mark.label := by
    apply (m.sheet.bijective.of_comp_iff _).mp
    rw [show mark.label ∘ m.sheet = id from funext hm]
    exact Function.bijective_id
  obtain ⟨η, inj, eqv, a, ha, hs⟩ := m.separator _ (R.lc_topAct n)
    (fun v => v ∘ Sum.inr) (R.top_full n)
  have separates (s : C.Sheet A) : s.val a = (η (mark.top s) : ℂ) := by
    obtain ⟨i, rfl⟩ := m.sheet.surjective s
    unfold Mark.top
    rw [hs, hm]
    rfl
  exact ⟨⟨A, mark, bij, η, inj, eqv, a, ha, separates⟩,
    fun q hq hn => R.goodModel m hq (R.factorsAway n hn)⟩

def FullMarks : Prop :=
  ∀ (m : ℕ) [NeZero m] (A : Cover C.line) (D : Model C.toBase (R.full m) A),
    ∃ mark : Mark C m A, ∀ i, mark.label (D.sheet i) = i

theorem allLevels (h : R.FullMarks) : AllLevels C ρ :=
  fun m _ => (R.levels m (h m)).nonempty

theorem goodLevels (h : R.FullMarks) (hc : ∀ᶠ q : Nat.Primes in cofinite, R.Clear q) :
    ∀ᶠ q : Nat.Primes in cofinite, MumfordTate.F.GoodLevels C ρ q.val :=
  hc.mono fun q hq m _ hm => by
    obtain ⟨l, hl⟩ := R.levels m (h m)
    exact ⟨l, hl q hq hm⟩


open scoped LaurentSeries

variable {p : ℕ} [Fact p.Prime] {y : TracePt C.line}

theorem hasPackets
    (ev : ℚ⸨X⸩ → y.Ω) (decays : ℚ⸨X⸩ → Prop)
    (read : Arrow C.toBase y → F ⊕ T → ℤ_[p])
    (hc : ∀ᶠ q : Nat.Primes in cofinite, R.Clear q)
    (mon : ∀ {I : Type} {act : Γ C.toBase →* Equiv.Perm I} {A : Cover C.line}
      (m : Model C.toBase act A) (g : Path C.anchor C.anchor) (i j : I),
      C.Along A g (m.sheet i) (m.sheet j) → j = act (R.arch (.mk g)) i)
    (h : ∀ (n : ℕ) (I : Type) [Finite I] (act : Γ C.toBase →* Equiv.Perm I) label,
      R.rep.Labels (p^n) act label →
      ∀ (A : Cover C.line) (m : Model C.toBase act A),
        ∃ mark : Mark C (p^n) A, (∀ i, mark.label (m.sheet i) = label i) ∧
          (∀ r j, decays ((mark.J r).coord A.basis j)) ∧
          ∀ r (g : Arrow C.toBase y) i,
            ∑ j, ev ((mark.J r).coord A.basis j) * (m.atPath g i).val (A.basis j) =
              if (fun k => PadicInt.toZModPow n (read g k)) ⬝ᵥ label i = r then 1 else 0) :
    R.rep.HasPackets ev decays read := by
  refine ⟨_, hc, ?_⟩
  intro n I _ act label lc hlabel
  obtain ⟨A, ⟨m⟩⟩ := realize C.toBase act lc
  obtain ⟨mark, hm, hd, he⟩ := h n I act label hlabel A m
  exact ⟨⟨A, m.trace, mark, hm, mon m⟩, ⟨hd, he⟩, fun q hq => R.goodModel m hq⟩

end Report
end Levels

end ArithKit
end OAI.NumberTheory.Transcendence.MeasureET
