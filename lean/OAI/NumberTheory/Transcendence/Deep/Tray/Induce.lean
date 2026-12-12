module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Basic

/-!
# Jointly inducing frame structures

* `JointDP`: inducing divided powers along a jointly injective family.
  Compare `DividedPowers.ofInjective`; here the ideal is induced.
* `Tray.Frame.Joint`: inducing a frame structure given CDGA maps into
  frames.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence

open Function

public section

section
variable {R : Type*} {ι : Type*} {S : ι → Type*}
    [CommSemiring R] [∀ i, CommSemiring (S i)]
    {I : Ideal R} {J : ∀ i, Ideal (S i)}
    {D : ∀ i, DividedPowers (J i)} {f : ∀ i, R →+* S i}

/-- Hypotheses for inducing divided powers. -/
structure JointDP (I : Ideal R) (D : ∀ i, DividedPowers (J i))
    (f : ∀ i, R →+* S i) : Prop where
  inj {x y} : (∀ i, f i x = f i y) → x = y
  mem {x} : x ∈ I ↔ ∀ i, f i x ∈ J i
  dp (n : ℕ) {x} : x ∈ I → ∃ y, ∀ i, f i y = D i n (f i x)

namespace JointDP
variable (h : JointDP I D f)

open scoped Classical in
private def γ (n : ℕ) (x : R) : R :=
  if hx : x ∈ I then (h.dp n hx).choose else 0

private lemma γ_eq (i n) {x} (hx : x ∈ I) :
    f i (h.γ n x) = D i n (f i x) := by
  rw [γ, dite_eq_left hx]
  exact (h.dp n hx).choose_spec i

private lemma γ_mem {n x} (hn : n ≠ 0) (hx : x ∈ I) : h.γ n x ∈ I :=
  h.mem.mpr fun i => by
    rw [γ_eq h i _ hx]
    exact (D i).dpow_mem hn (h.mem.mp hx i)

/-- Induced divided powers. -/
def dividedPowers : DividedPowers I where
  dpow := h.γ
  dpow_null hx := dite_eq_right hx
  dpow_zero hx := h.inj fun i => by
    rw [map_one, h.γ_eq i _ hx]
    exact (D i).dpow_zero (h.mem.mp hx i)
  dpow_one hx := h.inj fun i => by
    rw [h.γ_eq i _ hx]
    exact (D i).dpow_one (h.mem.mp hx i)
  dpow_mem := h.γ_mem
  dpow_add hx hy := h.inj fun i => by
    rw [h.γ_eq i _ (add_mem hx hy), map_add, map_sum]
    simp only [map_mul, h.γ_eq i _ hx, h.γ_eq i _ hy]
    exact (D i).dpow_add (h.mem.mp hx i) (h.mem.mp hy i)
  dpow_mul hx := h.inj fun i => by
    rw [h.γ_eq i _ (I.mul_mem_left _ hx), map_mul, map_mul, map_pow, h.γ_eq i _ hx]
    exact (D i).dpow_mul (h.mem.mp hx i)
  mul_dpow hx := h.inj fun i => by
    simp only [map_mul, map_natCast, h.γ_eq i _ hx]
    exact (D i).mul_dpow (h.mem.mp hx i)
  dpow_comp hn hx := h.inj fun i => by
    rw [h.γ_eq i _ (h.γ_mem hn hx), map_mul, map_natCast, h.γ_eq i _ hx, h.γ_eq i _ hx]
    exact (D i).dpow_comp hn (h.mem.mp hx i)

lemma map (i n) {x} (hx : x ∈ I) :
    f i (h.dividedPowers n x) = D i n (f i x) :=
  h.γ_eq i n hx

end JointDP
end

namespace Tray.Frame

variable {ι : Type*} {A : CDGA} {T : ι → Frame}
    {φ : ∀ i, A.Hom (T i)}

/-- Hypotheses for inducing frame structure. -/
structure Joint (T : ι → Frame) (φ : ∀ i, A.Hom (T i)) : Prop where
  inj {x y} : (∀ i, (φ i).f x = (φ i).f y) → x = y
  shadow (x : A) :
    ∃ a : A.deg0, ∀ i, (φ i).f x - (φ i).f a ∈ (T i).F 1
  dp (n : ℕ) {x} : (∀ i, (φ i).f0 x ∈ (T i).J) →
    ∃ y, ∀ i, (φ i).f0 y = (T i).pd n ((φ i).f0 x)

namespace Joint
variable (h : Joint T φ)

/-- Filtration (intersection of preimages). -/
@[expose] def fil (T : ι → Frame) (φ : ∀ i, A.Hom (T i)) (n : ℕ) : A.DGIdeal where
  carrier := {x | ∀ i, x ∈ ((T i).F n).comap (φ i)}
  zero_mem' _ := zero_mem _
  add_mem' hx hy i := add_mem (hx i) (hy i)
  neg_mem' hx i := neg_mem (hx i)
  mul_mem_left' a _ hx i := (((T i).F n).comap _).mul_mem_left a (hx i)
  mul_mem_right' a _ hx i := (((T i).F n).comap _).mul_mem_right a (hx i)
  sign_mem' hx i := (((T i).F n).comap _).sign_mem (hx i)
  d_mem' hx i := (((T i).F n).comap _).d_mem (hx i)

lemma fil_mem {n x} : x ∈ fil T φ n ↔ ∀ i, (φ i).f x ∈ (T i).F n := Iff.rfl

lemma fil_mem0 {n x} :
    x ∈ (fil T φ n).deg0 ↔ ∀ i, (φ i).f0 x ∈ ((T i).F n).deg0 := Iff.rfl

include h in
lemma jdp :
    JointDP (fil T φ 1).deg0 (fun i => (T i).pd) (fun i => (φ i).f0) where
  inj e := GA.Piece.ext (h.inj fun i => congrArg GA.Piece.val (e i))
  mem := Iff.rfl
  dp := h.dp

/-- Induce the frame structure. -/
abbrev frame : Frame where
  toCDGA := A
  nonneg n hn := le_bot_iff.mp fun _ hx =>
    h.inj (fun i => ((T i).eq_zero_neg hn ((φ i).map_mem hx)).trans (map_zero _).symm)
  F := fil T φ
  F_zero := top_le_iff.mp fun _ _ => fil_mem.mpr (by simp)
  F_anti _ _ hn _ hx := fil_mem.mpr fun i => (T i).F_anti hn (hx i)
  F_mul hx hy := fil_mem.mpr fun i => by
    rw [map_mul]
    exact (T i).F_mul (hx i) (hy i)
  deg_F hx := fil_mem.mpr fun i => (T i).deg_F ((φ i).map_mem hx)
  shadow x := by simpa only [fil_mem, map_sub] using h.shadow x
  pd := h.jdp.dividedPowers
  F_dpow n hn hx := fil_mem0.mpr fun i => by
    rw [h.jdp.map i n (fil_mem.mpr fun j => (T j).F_anti hn (hx j))]
    exact (T i).F_dpow n hn (hx i)
  d_dpow n _ hx := h.inj fun i => by
    rw [(φ i).map_d, (φ i).map_smul, (φ i).map_d,
      ← (φ i).coe_f0, ← (φ i).coe_f0,
      h.jdp.map i _ hx, h.jdp.map i _ hx]
    exact (T i).d_dpow n (hx i)

lemma mem_F {n x} : x ∈ h.frame.F n ↔ ∀ i, (φ i).f x ∈ (T i).F n := Iff.rfl

/-- The given maps as frame morphisms. -/
abbrev hom (i) : h.frame.Hom (T i) where
  toCDGA := φ i
  map_F hx := hx i
  map_dpow n _ hx := h.jdp.map i n hx

lemma atLevel {L : ℕ∞} (ha : ∀ i, (T i).At L) : h.frame.At L :=
  fun _ hn => le_bot_iff.mp fun _ hx => CDGA.DGIdeal.mem_bot.mpr
    (h.inj fun i => ((ha i).eq_zero hn (hx i)).trans (map_zero _).symm)

/-- A CDGA map into the induced frame that is known to be a frame
map after all the inducing maps, is a frame map itself. -/
abbrev lift {B : Frame} (g : B.toCDGA.Hom A) (k : ∀ i, B.Hom (T i))
    (e : ∀ i, (φ i).comp g = (k i).toCDGA) : B.Hom h.frame where
  toCDGA := g
  map_F hx := h.mem_F.mpr fun i => (CDGA.Hom.congr_f (e i) _).symm ▸ (k i).map_F hx
  map_dpow n x hx := h.jdp.inj fun i => by
    have e0 (y : B.deg0) : (φ i).f0 (g.f0 y) = (k i).f0 y :=
      GA.Piece.ext (CDGA.Hom.congr_f (e i) y)
    have hg : g.f0 x ∈ h.frame.J :=
      h.mem_F.mpr fun j => (CDGA.Hom.congr_f (e j) _).symm ▸ (k j).map_F hx
    rw [e0, (h.hom i).map_dpow n hg, (k i).map_dpow n hx, e0]

end Joint
end Tray.Frame
end
end OAI.NumberTheory.Transcendence
