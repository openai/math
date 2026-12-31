module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Echo
public import Mathlib.Algebra.Group.Subgroup.Ker
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Calculus of echoes

Interface for working without choice of presentations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Echo

open EN
open ALab (ofFinite)

variable {G : Geo finiteKit} {R : Type} [AddCommGroup R]
variable {Q : Type} [AddCommGroup Q] [Finite Q]

/-- Facts about one presentation (part of the echo API). -/
structure Details (P : Echo G R) (p : R →+ Q) (e : Em G (ofFinite Q)) : Prop where
  view_eq : P.view p = e
  lon_eq : lon e.state = P.len
  sq_eq : dist e.state 0 ^ 2 = P.sq
  le_iff {P' e'} (h : Rep P' p e') : P ≤ P' ↔ e ≤ e'
  bound_iff {t : ℝ} : 0 ≤ t → (P.Bound t ↔ e ≤ Em.c G _ t)
  downward {P' : Echo G R} : P' ≤ P → P'.Fits p
  upward {T : Type} [AddCommGroup T] [Finite T]
    {q : R →+ T} : Function.Surjective q → q.ker ≤ p.ker → P.Fits q
  sup {P' : Echo G R} : P'.Fits p → (P ⊔ P').Fits p

/-- Facts about one echo. -/
structure Facts (P : Echo G R) : Prop where
  details {T : Type} [AddCommGroup T] [Finite T] {p : R →+ T} {e}
    (r : P.Rep p e) : Details P p e
  display : P.Rep P.display.map P.display.e
  bound : ∃ t, P.Bound t
  bound_mono {t t'} : P.Bound t → t ≤ t' → P.Bound t'
  trim_spec {t : ℝ} : 0 ≤ t → IsGreatest {P' | P' ≤ P ∧ P'.Bound t} (P.trim t)
  drop_reads {t : ℝ} {A} {x : State G A} {f} : 0 ≤ t → LowAll x 0 →
    ((P.drop t).Reads x f ↔ P.Reads (warm x t) f)
  drop_le {t : ℝ} : 0 ≤ t → P.drop t ≤ P
  reads_const {A} {x : State G A} (c : R) : P.Reads x (fun _ => c)
  reads_add {A} {x : State G A} {f g} : P.Reads x f → P.Reads x g → P.Reads x (fun a => f a + g a)
  reads_sub {A} {x : State G A} {f g} : P.Reads x f → P.Reads x g → P.Reads x (fun a => f a - g a)
  len_strict {P' : Echo G R} : P < P' → P.len < P'.len
  sq_mono {P' : Echo G R} : P ≤ P' → P.sq ≤ P'.sq

/-- Interface to the echo representation/calculus theorem. -/
class API (G : Geo finiteKit) : Prop where
  em_trans {A} {x y z : Em G A} : x ≤ y → y ≤ z → x ≤ z
  facts {X : Type} [AddCommGroup X] (P : Echo G X) : Facts P
  fits_id {X : Type} [AddCommGroup X] [Finite X] (P : Echo G X) : P.Fits (.id _)

export API (facts fits_id)

variable [API G] {P P' : Echo G R} {p : R →+ Q} {e : Em G (ofFinite Q)}

lemma display_rep (P : Echo G R) : P.Rep P.display.map P.display.e :=
  (facts P).display

lemma Rep.details (r : P.Rep p e) : Details P p e :=
  (facts P).details r

omit [API G] in
lemma Fits.surj (f : P.Fits p) : Function.Surjective p := f.rep.surj

lemma Fits.down (f : P.Fits p) (h : P' ≤ P) : P'.Fits p :=
  f.rep.details.downward h

lemma Fits.up {T : Type} [AddCommGroup T] [Finite T] {q : R →+ T}
    (f : P.Fits p) (hq : Function.Surjective q) (hk : q.ker ≤ p.ker) : P.Fits q :=
  f.rep.details.upward hq hk

lemma Fits.sup (f : P.Fits p) (f' : P'.Fits p) : (P ⊔ P').Fits p :=
  f.rep.details.sup f'

lemma exists_common (P P' : Echo G R) :
    ∃ d : Display G R, P.Fits d.map ∧ P'.Fits d.map :=
  let both := (P ⊔ P').display_rep.fits
  ⟨_, both.down le_sup_left, both.down le_sup_right⟩

lemma le_tap_iff (P : Echo G R) (hp : Function.Surjective p) {t : ℝ} (ht : 0 ≤ t) :
    P ≤ tap G p t ↔ P.Fits p ∧ P.Bound t := by
  have r := rep_tap (G := G) hp ht
  exact ⟨fun h => ⟨r.fits.down h, (bound_tap p ht).mono h⟩,
    fun ⟨f, b⟩ => (f.rep.details.le_iff r).mpr ((f.rep.details.bound_iff ht).mp b)⟩

lemma Fits.le_tap (f : P.Fits p) {t : ℝ} (b : P.Bound t) : P ≤ tap G p t :=
  (le_tap_iff P f.surj b.1).mpr ⟨f,b⟩

lemma Bound.up {t t' : ℝ} (b : P.Bound t) (h : t ≤ t') : P.Bound t' :=
  (facts P).bound_mono b h

lemma reads_const (P : Echo G R) {A} {x : State G A} (c : R) :
    P.Reads x (fun _ => c) :=
  (facts P).reads_const c

lemma Reads.add {A} {x : State G A} {f g} (a : P.Reads x f) (b : P.Reads x g) :
    P.Reads x (fun i => f i + g i) :=
  (facts P).reads_add a b

lemma Reads.sub {A} {x : State G A} {f g} (a : P.Reads x f) (b : P.Reads x g) :
    P.Reads x (fun i => f i - g i) :=
  (facts P).reads_sub a b

lemma len_strictMono : StrictMono (len : Echo G R → ℝ) :=
  fun P _ => (facts P).len_strict

lemma sq_mono : Monotone (sq : Echo G R → ℝ) :=
  fun P _ => (facts P).sq_mono

lemma eq_of_le_len (h : P ≤ P') (e : P'.len ≤ P.len) : P = P' :=
  by_contra fun hn => (len_strictMono (lt_of_le_of_ne h hn)).not_ge e

lemma trim_le (P : Echo G R) {t : ℝ} (ht : 0 ≤ t) : P.trim t ≤ P :=
  ((facts P).trim_spec ht).1.1

lemma trim_bound (P : Echo G R) {t : ℝ} (ht : 0 ≤ t) : (P.trim t).Bound t :=
  ((facts P).trim_spec ht).1.2

lemma le_trim {t : ℝ} (le : P ≤ P') (b : P.Bound t) : P ≤ P'.trim t :=
  ((facts P').trim_spec b.1).2 ⟨le,b⟩


lemma len_bot : len (⊥ : Echo G R) = 0 := by
  have h := rep_bot (G := G) (⊥ : Echo G R).display_rep.surj
  rw [← h.details.lon_eq, Em.state_c, anchor_zero, lon_zero]

lemma sq_bot : sq (⊥ : Echo G R) = 0 := by
  have h := rep_bot (G := G) (⊥ : Echo G R).display_rep.surj
  rw [← h.details.sq_eq, Em.state_c, anchor_zero, dist_self]
  norm_num

end OAI.NumberTheory.Langlands.WeightMonodromy.Echo
