module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Dock
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Ring
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Nil
import OAI.NumberTheory.Langlands.LatticeModifications.JetFil
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Residue conditions on Lang solutions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

namespace Dock

open _root_.WittVector AG Filter

private lemma gauge_surj {R S E : Type} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (hs : Function.Surjective f) (hu : ∀ x, IsUnit (f x) → IsUnit x) :
    Function.Surjective (Gauge.map (n := n) (E := E) f) := by
  intro g
  let a : MatFamily n E R := fun e => (g e).val.map (Function.surjInv hs)
  have ha (e) : f.mapMatrix (a e) = (g e).val :=
    Matrix.ext fun _ _ => Function.surjInv_eq hs _
  have u (e) : IsUnit (a e) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    apply hu
    rw [RingHom.map_det, ha, ← Matrix.isUnit_iff_isUnit_det]
    exact Units.isUnit _
  exact ⟨fun e => (u e).unit, funext fun e => Units.ext (ha e)⟩

variable {p : ℕ} [Fact p.Prime] {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
variable (d : Dock p R) (e : Dock p S) (k : ℕ)

def special (f : R →+* S) (h : f d.r = 0) : d.A →+* WittVector p S :=
  d.along (.all p S) f (show (0 : S) ∣ f d.r by simp [h])

lemma special_pay (f : R →+* S) (h) (x) : d.special f h (d.pay x) = WittVector.map f x :=
  d.along_pay (.all p S) ..

lemma special_bar (f : R →+* S) (h) {t} (ht : f t = 0) :
    d.special f h (d.bar t) = p := by
  unfold bar
  rw [special_pay, map_sub, map_teichmuller, ht, map_natCast, teichmuller_zero, sub_zero]

variable [ZeroCast S p] [PerfectRing S p] [ZeroCast T p] [PerfectRing T p]

def exit (f : R →+* S) (h : f d.r = 0) : d.Slip k →+* JetRing p k S :=
  (d.token k).lift (JetRing.of.comp (d.special f h)) (by
    rw [map_pow, map_natCast]
    exact JetRing.pow_eq_zero _)

lemma exit_pay (f : R →+* S) (h) (x) :
    d.exit k f h ((d.token k).pay x) = JetRing.of (d.special f h x) :=
  (d.token k).lift_pay (JetRing.of.comp (d.special f h)) _ _

lemma exit_print (f : R →+* S) (h) (x) :
    d.exit k f h (d.print k x) = JetRing.of (WittVector.map f x) := by
  unfold print; rw [RingHom.comp_apply, exit_pay, special_pay]

lemma map_exit (f : R →+* S) (h) (g : S →+* T) (h') (x) :
    JetRing.map g (d.exit k f h x) = d.exit k (g.comp f) h' x := by
  obtain ⟨x,rfl⟩ := d.print_surj k x
  rw [exit_print, exit_print, JetRing.map_of]
  rfl

omit [ZeroCast S p] [PerfectRing S p] in
lemma exit_along (f : R →+* S) (h) (g : S →+* T) (h') (h'') (x) :
    e.exit k g h' (trim p k (d.along e f h) x) = d.exit k (g.comp f) h'' x := by
  obtain ⟨x,rfl⟩ := d.print_surj k x
  rw [along_print, exit_print, exit_print]
  rfl

variable [ZeroCast R p] {n : ℕ} {E : Type} (σ : Equiv.Perm E)

abbrev flow : Gauge n E (d.Slip k) →* Gauge n E (d.Slip k) :=
  Gauge.shiftMap σ (trim p k d.F)

lemma exit_flow (f : R →+* S) (h) (x : Gauge n E (d.Slip k)) :
    Gauge.map (d.exit k f h) (d.flow k σ x) =
     Gauge.shiftMap σ (JetRing.map (pfrob S p)) (Gauge.map (d.exit k f h) x) := by
  suffices q : ∀ a, (d.exit k f h) (trim p k d.F a) = JetRing.map (pfrob S p) (d.exit k f h a) by
    exact funext fun _ => Units.ext (Matrix.ext fun _ _ => q _)
  intro a
  obtain ⟨a,rfl⟩ := d.print_surj k a
  rw [F_print, exit_print, exit_print, JetRing.map_of]
  apply congrArg
  ext
  exact map_pow f _ _

omit [PerfectRing S p] in
lemma along_flow (f : R →+* S) (h) (x : Gauge n E (d.Slip k)) :
    Gauge.map (trim p k (d.along e f h)) (d.flow k σ x) =
      e.flow k σ (Gauge.map (trim p k (d.along e f h)) x) := by
  suffices q : ∀ a, trim p k (d.along e f h) (trim p k d.F a) =
      trim p k e.F (trim p k (d.along e f h) a) by
    exact funext fun _ => Units.ext (Matrix.ext fun _ _ => q _)
  intro a
  obtain ⟨a,rfl⟩ := (d.token k).surj a
  rw [trim_pay, trim_pay, trim_pay, trim_pay, along_F]

variable (f : R →+* S) (h : f d.r = 0)
  (reflect : ∀ x, f x = 0 → ∃ n : ℕ, d.r ∣ x^n)
include reflect

omit reflect [ZeroCast R p] in
private lemma killed : d.print k (teichmuller p d.r) = 0 := by
  unfold print
  rw [RingHom.comp_apply, d.fund.cost, map_zero]

lemma exit_gauge_surj (hk : 0 < k) (surj : Function.Surjective f) :
    Function.Surjective (Gauge.map (n := n) (E := E) (d.exit k f h)) := by
  apply gauge_surj
  · intro y
    obtain ⟨y,rfl⟩ := JetRing.of_surjective y
    obtain ⟨x,rfl⟩ := WittVector.map_surjective f surj y
    exact ⟨_,d.exit_print k f h x⟩
  · intro x hx
    obtain ⟨x,rfl⟩ := d.print_surj k x
    apply witt_unit d.r f reflect surj _ (d.killed k)
    rw [exit_print] at hx
    have w := hx.map (JetRing.residue (by exact_mod_cast hk))
    rw [JetRing.residue_of] at w
    exact w

variable [PerfectRing R p]

lemma exit_nil (x : d.Slip k) (h0 : d.exit k f h x = 0) :
    ∀ᶠ i : ℕ in atTop, (trim p k d.F)^[i] x = 0 := by
  obtain ⟨x,rfl⟩ := d.print_surj k x
  rw [exit_print, JetRing.of_eq_zero_iff_dvd] at h0
  have comm : Function.Semiconj (d.print k) Witt.frob (trim p k d.F) :=
    fun a => (d.F_print k a).symm
  filter_upwards [witt_nil d.r k f reflect (d.print k)
    (d.killed k) (cut_pow p k) x h0] with i hi using (comm.iterate_right i x).symm.trans hi

variable [Finite E]

lemma flow_nil (x y : Gauge n E (d.Slip k))
    (he : Gauge.map (d.exit k f h) x = Gauge.map (d.exit k f h) y) :
    ∃ m : ℕ, (d.flow k σ)^[m] x = (d.flow k σ)^[m] y := by
  let g := trim p k d.F
  have ev : ∀ᶠ m : ℕ in atTop, ∀ e i j, g^[m] ((x e).val i j - (y e).val i j) = 0 := by
    simp only [eventually_all]
    intro e i j
    apply d.exit_nil k f h reflect
    rw [map_sub, sub_eq_zero]
    exact congrArg (fun z => (z e).val i j) he
  obtain ⟨m,hm⟩ := ev.exists
  refine ⟨m,?_⟩
  clear ev he
  induction m generalizing x y with
  | zero =>
    exact funext fun e => Units.ext (Matrix.ext fun i j => sub_eq_zero.mp (hm e i j))
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    apply ih
    intro e i j
    specialize hm (σ.symm e) i j
    rw [Function.iterate_succ_apply, map_sub] at hm
    exact hm

lemma unique {b x y : Gauge n E (d.Slip k)}
    (hx : d.flow k σ x * b = x) (hy : d.flow k σ y * b = y)
    (he : Gauge.map (d.exit k f h) x = Gauge.map (d.exit k f h) y) :
    x = y :=
  lang_unique _ _ (d.flow_nil k σ f h reflect) hx hy he

lemma solve (hk : 0 < k) (surj : Function.Surjective f)
    (b : Gauge n E (d.Slip k)) (c : Gauge n E (JetRing p k S))
    (hc : Gauge.shiftMap σ (JetRing.map (pfrob S p)) c * Gauge.map (d.exit k f h) b = c) :
    ∃ x, Gauge.map (d.exit k f h) x = c ∧ d.flow k σ x * b = x := by
  refine lang_lift _ _ (d.flow_nil k σ f h reflect) b c ?_ (d.exit_gauge_surj k f h reflect hk surj c)
  intro x hx
  rw [_root_.map_mul, exit_flow, hx, hc]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Dock
