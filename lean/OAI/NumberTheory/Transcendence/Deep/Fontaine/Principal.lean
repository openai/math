module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.RingHom

/-!
# Principal adic arithmetic for period rings

`Whole r` and `AdicOf r f` describe completeness for a principal
ideal, and maps exhibiting completion. They let us work with divisibility
while hiding implementation and controlling instance paths through the
many coefficient ring constructions of P1. See `adicOf_mathlib` for the
Mathlib model; `AdicOf.lift` for universality.

`PadicFinish p R` wraps the completion wrt a natural number.

`PA.Strict` lemmas about length-two regular sequences will be used for
generators of kernels.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

namespace PA

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable {r s x y z : R}

/-- Congruence transitivity. -/
lemma tri (h : r ∣ x - y) (k : r ∣ y - z) : r ∣ x - z := by
  simpa only [sub_add_sub_cancel] using dvd_add h k

lemma rev (h : r ∣ x - y) : r ∣ y - x := by
  rwa [← neg_sub, dvd_neg]

lemma left (h : r ∣ x - y) (z : R) : r ∣ z * x - z * y := by
  rw [← mul_sub]; exact dvd_mul_of_dvd_right h _

lemma mapSub (f : R →+* S) (h : r ∣ x - y) : f r ∣ f x - f y := by
  rw [← map_sub]; exact map_dvd f h

lemma mapPow (f : R →+* S) {n : ℕ} (h : r ^ n ∣ x - y) : (f r) ^ n ∣ f x - f y := by
  rw [← map_pow]; exact mapSub f h

lemma cancel (hr : IsRegular r) (h : r * s ∣ r * x) : s ∣ x := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, hr.left (hw.trans (mul_assoc ..))⟩

lemma chain (a : ℕ → R) (h : ∀ n, r ^ n ∣ a (n+1) - a n) :
    ∀ {m n : ℕ}, m ≤ n → r ^ m ∣ a n - a m := by
  intro m n hmn
  induction hmn with
  | refl => simp
  | step hmk ih => exact tri ((pow_dvd_pow _ hmk).trans (h _)) ih

end PA

variable {R S T U : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable {r : R}

structure Whole (r : R) : Prop where
  sep : ∀ {x : R}, (∀ n : ℕ, r ^ n ∣ x) → x = 0
  complete : ∀ a : ℕ → R, (∀ n, r ^ n ∣ a (n+1) - a n) →
    ∃ x, ∀ n, r ^ n ∣ x - a n

namespace Whole

lemma mod_iff (r x y : R) (n : ℕ) :
    x ≡ y [SMOD (Ideal.span {r}) ^ n • (⊤ : Ideal R)] ↔ r ^ n ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

lemma iff (r : R) : Whole r ↔ IsAdicComplete (Ideal.span {r}) R := by
  refine ⟨fun h => { toIsHausdorff := ⟨?_⟩, toIsPrecomplete := ⟨?_⟩ }, fun h => ⟨?_, ?_⟩⟩
  · simp only [mod_iff, sub_zero]
    exact fun _ => h.sep
  · simp only [mod_iff]
    intro a ha
    obtain ⟨x, hx⟩ := h.complete a (fun n => PA.rev (ha (Nat.le_succ n)))
    exact ⟨x, fun n => PA.rev (hx n)⟩
  · intro x; simpa only [mod_iff, sub_zero] using h.haus x
  · intro a ha
    have hh := h.prec (f := a)
    simp only [mod_iff] at hh
    obtain ⟨x, hx⟩ := hh (fun hmn => PA.rev (PA.chain a ha hmn))
    exact ⟨x, fun n => PA.rev (hx n)⟩

lemma eq (h : Whole r) {x y : R} (ha : ∀ n : ℕ, r ^ n ∣ x - y) : x = y :=
  sub_eq_zero.mp (h.sep ha)

lemma of_nilpotent (hr : IsNilpotent r) : Whole r := by
  obtain ⟨n, hn⟩ := hr
  constructor
  · intro x hx; simpa only [hn, zero_dvd_iff] using hx n
  · intro a ha
    refine ⟨a n, fun m => ?_⟩
    rcases le_total m n with h | h
    · exact PA.chain a ha h
    · have e := PA.rev (PA.chain a ha h)
      rw [hn, zero_dvd_iff] at e
      rw [e]; exact dvd_zero _

lemma associate (h : Whole r) {s : R} (h₁ : r ∣ s) (h₂ : s ∣ r) : Whole s where
  sep H := h.sep fun n => (pow_dvd_pow_of_dvd h₁ n).trans (H n)
  complete a ha := by
    obtain ⟨x,hx⟩ := h.complete a fun n => (pow_dvd_pow_of_dvd h₁ n).trans (ha n)
    exact ⟨x, fun n => (pow_dvd_pow_of_dvd h₂ n).trans (hx n)⟩

lemma unit (h : Whole r) {x : R} (hx : r ∣ x-1) : IsUnit x := by
  let := (iff r).mp h
  have hj := IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton.mpr hx)
  simpa using Ideal.mem_jacobson_bot.mp hj 1

end Whole

/-- Universal characterization of completion of a principal ideal. -/
structure AdicOf (r : R) (f : R →+* S) : Prop where
  whole : Whole (f r)
  reflect : ∀ {n : ℕ} {x : R}, f r ^ n ∣ f x → r ^ n ∣ x
  dense (n : ℕ) (y : S) : ∃ x, f r ^ n ∣ y - f x

namespace AdicOf

variable {f : R →+* S}

lemma self (h : Whole r) : AdicOf r (RingHom.id R) where
  whole := h
  reflect h := h
  dense := fun _ x => ⟨x, by simp⟩

lemma ext (h : AdicOf r f) {i j : S →+* T} (ht : Whole (i (f r)))
    (he : ∀ x, i (f x) = j (f x)) (y : S) : i y = j y := by
  apply ht.eq
  intro n
  obtain ⟨x,hx⟩ := h.dense n y
  apply PA.tri (PA.mapPow i hx)
  rw [he x, he r]
  exact PA.rev (PA.mapPow j hx)

lemma regular (h : AdicOf r f) (hr : IsRegular r) : IsRegular (f r) := by
  have hl : IsLeftRegular (f r) := by
    intro a b hab
    have hz : f r * (a-b) = 0 := by rw [mul_sub]; exact sub_eq_zero.mpr hab
    apply h.whole.eq
    intro n
    obtain ⟨x,hx⟩ := h.dense n (a-b)
    have hx' : f r ^ (n+1) ∣ f (r*x) := by
      obtain ⟨y,hy⟩ := PA.rev hx
      refine ⟨y, ?_⟩
      rw [pow_succ', mul_assoc, ← hy, mul_sub, hz, sub_zero, map_mul]
    replace hx' := h.reflect hx'
    rw [pow_succ'] at hx'
    have := map_dvd f (PA.cancel hr hx')
    rw [map_pow] at this
    exact (sub_add_cancel (a-b) (f x)) ▸ dvd_add hx this
  exact ⟨hl, fun a b e => hl <| (mul_comm _ a).trans (e.trans (mul_comm _ _))⟩

lemma add_dvd {s a b c d : T} (h₁ : s ∣ a-c) (h₂ : s ∣ b-d) :
    s ∣ (a+b) - (c+d) := by
  simpa only [sub_add_sub_comm] using dvd_add h₁ h₂

lemma mul_dvd {s a b c d : T} (h₁ : s ∣ a-c) (h₂ : s ∣ b-d) :
    s ∣ (a*b) - (c*d) := by
  apply PA.tri (PA.left h₂ a)
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left h₁ _

lemma exists_lift (h : AdicOf r f) (g : R →+* T) (ht : Whole (g r)) :
    ∃ i : S →+* T, ∀ x, i (f x) = g x := by
  have transfer {n : ℕ} {a b} (hh : f r ^ n ∣ f a - f b) : g r ^ n ∣ g a - g b :=
    PA.mapPow g (h.reflect (by rwa [map_sub]))
  have build (y : S) :
      ∃ z, ∀ (n : ℕ) x, f r ^ n ∣ y-f x → g r ^ n ∣ z-g x := by
    choose a ha using fun n => h.dense n y
    obtain ⟨z,hz⟩ := ht.complete (fun n => g (a n)) fun n =>
      transfer <| PA.tri
        (PA.rev <| (pow_dvd_pow _ (Nat.le_succ n)).trans (ha (n+1))) (ha n)
    exact ⟨z, fun n x hh => PA.tri (hz n) (transfer <| PA.tri (PA.rev (ha n)) hh)⟩
  choose i hi using build
  have he (x) : i (f x) = g x := ht.eq fun n => hi _ _ _ (by simp)
  refine ⟨⟨⟨⟨i, ?_⟩, ?_⟩, ?_, ?_⟩, he⟩
  · simpa using he 1
  · intro x y
    change i (x*y) = i x * i y
    apply ht.eq
    intro n
    obtain ⟨a,ha⟩ := h.dense n x
    obtain ⟨b,hb⟩ := h.dense n y
    apply PA.tri (hi _ n (a*b) (by rw [map_mul]; exact mul_dvd ha hb))
    rw [map_mul]
    exact PA.rev (mul_dvd (hi _ _ _ ha) (hi _ _ _ hb))
  · change i 0 = _
    simpa using he 0
  · intro x y
    change i (x+y) = i x + i y
    apply ht.eq
    intro n
    obtain ⟨a,ha⟩ := h.dense n x
    obtain ⟨b,hb⟩ := h.dense n y
    apply PA.tri (hi _ n (a+b) (by rw [map_add]; exact add_dvd ha hb))
    rw [map_add]
    exact PA.rev (add_dvd (hi _ _ _ ha) (hi _ _ _ hb))

def lift (h : AdicOf r f) (g : R →+* T) (ht : Whole (g r)) : S →+* T :=
  (h.exists_lift g ht).choose

lemma lift_of (h : AdicOf r f) (g : R →+* T) (ht : Whole (g r)) (x : R) :
    h.lift g ht (f x) = g x :=
  (h.exists_lift g ht).choose_spec x

end AdicOf

lemma adicOf_mathlib (I : Ideal R) (h : I = Ideal.span {r}) :
    AdicOf r (algebraMap R (AdicCompletion I R)) := by
  have fg : I.FG := by rw [h]; exact Submodule.fg_span_singleton _
  have hp (n : ℕ) : I ^ n = Ideal.span {r^n} := by rw [h, Ideal.span_singleton_pow]
  constructor
  · rw [Whole.iff]
    have := (IsAdicComplete.map_algebraMap_iff (S := AdicCompletion I R) I _).mpr
      (AdicCompletion.isAdicComplete (M := R) fg)
    have he : I.map (algebraMap R (AdicCompletion I R)) =
        Ideal.span {algebraMap R (AdicCompletion I R) r} := by
      subst I; rw [Ideal.map_span, Set.image_singleton]
    rwa [he] at this
  · intro n x hx
    rw [← map_pow] at hx
    have := map_dvd (AdicCompletion.evalₐ I n) hx
    simp only [AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply,
      AdicCompletion.evalₐ_of] at this
    rw [hp] at this
    rwa [show Ideal.Quotient.mk (Ideal.span {r^n}) (r^n) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_span_singleton.mpr dvd_rfl),
      zero_dvd_iff, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at this
  · intro n y
    obtain ⟨x,hx⟩ := Submodule.mkQ_surjective _ (AdicCompletion.eval I R n y)
    refine ⟨x, ?_⟩
    have hm : y - algebraMap R (AdicCompletion I R) x ∈
        I ^ n • (⊤ : Submodule R (AdicCompletion I R)) := by
      rw [AdicCompletion.pow_smul_top_eq_ker_eval fg, LinearMap.mem_ker, map_sub,
        AdicCompletion.algebraMap_apply, Algebra.algebraMap_self_apply, AdicCompletion.eval_of,
        hx, sub_self]
    rw [hp n] at hm
    rw [← map_pow]
    refine Submodule.smul_induction_on hm (p := fun z => _ ∣ z) ?_ (fun _ _ => dvd_add)
    intro a ha b _
    rw [Algebra.smul_def]
    exact dvd_mul_of_dvd_left (map_dvd _ (Ideal.mem_span_singleton.mp ha)) _

/-- Wrapped to keep instance paths short. -/
def PadicFinish (p : ℕ) (R : Type*) [CommRing R] :=
  AdicCompletion (Ideal.span {(p : R)}) R
deriving CommRing

namespace PadicFinish

variable {p : ℕ}

def of (p : ℕ) (R : Type*) [CommRing R] : R →+* PadicFinish p R :=
  algebraMap R (AdicCompletion (Ideal.span {(p : R)}) R)

lemma adicOf (p : ℕ) (R : Type*) [CommRing R] : AdicOf (p : R) (of p R) :=
  adicOf_mathlib _ rfl

lemma whole (p : ℕ) (R : Type*) [CommRing R] : Whole (p : PadicFinish p R) := by
  simpa only [map_natCast] using (adicOf p R).whole

lemma dense (y : PadicFinish p R) (n : ℕ) : ∃ x : R,
    (p : PadicFinish p R) ^ n ∣ y - of p R x := by
  simpa only [map_natCast] using (adicOf p R).dense n y

lemma reflect {x : R} {n : ℕ}
    (h : (p : PadicFinish p R) ^ n ∣ of p R x) : (p : R)^n ∣ x :=
  (adicOf p R).reflect (by rwa [map_natCast])

lemma regular (h : IsRegular (p : R)) : IsRegular (p : PadicFinish p R) := by
  simpa only [map_natCast] using (adicOf p R).regular h

lemma ext {f g : PadicFinish p R →+* S} (hs : Whole (p : S))
    (h : ∀ x, f (of p R x) = g (of p R x)) (y) : f y = g y :=
  (adicOf p R).ext (by rwa [map_natCast, map_natCast]) h y

def lift (f : R →+* S) (hs : Whole (p : S)) : PadicFinish p R →+* S :=
  (adicOf p R).lift f (by rwa [map_natCast])

lemma lift_of (f : R →+* S) (hs : Whole (p : S)) (x : R) :
    lift f hs (of p R x) = f x :=
  (adicOf p R).lift_of _ _ _

def un (h : Whole (p : R)) : PadicFinish p R →+* R :=
  lift (RingHom.id R) h

lemma un_of (h : Whole (p : R)) (x : R) : un h (of p R x) = x :=
  lift_of _ h _

lemma of_un (h : Whole (p : R)) (y : PadicFinish p R) : of p R (un h y) = y :=
  ext (f := (of p R).comp (un h)) (g := RingHom.id _) (whole _ _) (by intro; rw [RingHom.comp_apply,
    un_of, RingHom.id_apply]) _

def map (p : ℕ) (f : R →+* S) : PadicFinish p R →+* PadicFinish p S :=
  lift ((of p _).comp f) (whole _ _)

lemma map_of (p : ℕ) (f : R →+* S) (x : R) :
    map p f (of p _ x) = of p _ (f x) :=
  lift_of _ _ _

lemma lift_map (g : S →+* T) (ht : Whole (p : T)) (f : R →+* S) (y) :
    lift g ht (map p f y) = lift (g.comp f) ht y := by
  exact ext (f := (lift g ht).comp (map p f)) ht
    (by intro; rw [RingHom.comp_apply, map_of, lift_of, lift_of, RingHom.comp_apply]) y

lemma map_comp (p : ℕ) (g : S →+* T) (f : R →+* S) (y) :
    map p (g.comp f) y = map p g (map p f y) := by
  exact ext (g := (map p g).comp (map p f)) (whole _ _)
    (by intro; rw [RingHom.comp_apply (map p g), map_of, map_of, map_of, RingHom.comp_apply]) y

lemma map_id (p : ℕ) (y) : map p (RingHom.id R) y = y :=
  ext (g := RingHom.id _) (whole _ _)
    (by intro; rw [map_of, RingHom.id_apply, RingHom.id_apply]) y

end PadicFinish

namespace Whole

lemma surj (h : Whole r) (f : R →+* S) (hs : Whole (f r))
    (h₀ : ∀ y, ∃ x, f r ∣ y-f x) : Function.Surjective f := by
  let := (iff _).mp h
  have em : (Ideal.span {r}).map f = Ideal.span {f r} := by rw [Ideal.map_span, Set.image_singleton]
  let : IsAdicComplete ((Ideal.span {r}).map f) S :=
    em.symm ▸ (iff _).mp hs
  apply surjective_of_mk_map_comp_surjective (I := Ideal.span {r})
  rw [em]
  intro z
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨x,hx⟩ := h₀ y
  exact ⟨x, (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hx)).symm⟩

lemma injective (h : Whole r) (f : R →+* S) (hs : IsRegular (f r))
    (h₀ : ∀ x, f r ∣ f x → r ∣ x) : Function.Injective f := by
  have hk {x} (hx : f x = 0) (n : ℕ) : r^n ∣ x := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      obtain ⟨y, rfl⟩ := h₀ x (by simp [hx])
      rw [map_mul, ← mul_zero (f r)] at hx
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih (hs.left hx))
  intro x y hxy
  exact h.eq (hk (by rw [map_sub,hxy,sub_self]))

end Whole

structure PA.Strict (r d : R) : Prop where
  regular : IsRegular r
  strict : ∀ x, r ∣ d*x → r ∣ x

namespace PA.Strict

variable {d : R}

lemma pow (h : PA.Strict r d) (n : ℕ) : PA.Strict (r^n) d where
  regular := h.regular.pow n
  strict := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      rw [pow_succ'] at *
      obtain ⟨x,rfl⟩ := h.strict _ ((dvd_mul_right _ _).trans hx)
      rw [mul_left_comm] at hx
      exact mul_dvd_mul_left _ (ih x (PA.cancel h.regular hx))

lemma left (h : PA.Strict r d) (hr : Whole r) : IsLeftRegular d := by
  intro x y hxy
  exact hr.eq fun n => (h.pow n).strict _ (by rw [mul_sub]; simp [show d*x = d*y from hxy])

lemma symm (h : PA.Strict r d) (hr : Whole r) : PA.Strict d r where
  regular := ⟨h.left hr, fun a b hab =>
    h.left hr <| (mul_comm _ a).trans (hab.trans (mul_comm _ _))⟩
  strict := by
    intro x hx
    obtain ⟨y,hy⟩ := hx
    obtain ⟨z, rfl⟩ := h.strict y ⟨x, hy.symm⟩
    rw [mul_left_comm d] at hy
    exact ⟨z,h.regular.left hy⟩

lemma closed (h : PA.Strict r d) (hr : Whole r)
    {x : R} (hx : ∀ n : ℕ, ∃ y, r^n ∣ x-d*y) : d ∣ x := by
  choose y hy using hx
  have hstep (n : ℕ) : r^n ∣ y (n+1) - y n := by
    apply (h.pow n).strict
    rw [mul_sub]
    exact PA.tri ((pow_dvd_pow _ (Nat.le_succ n)).trans (PA.rev (hy (n+1)))) (hy n)
  obtain ⟨z,hz⟩ := hr.complete y hstep
  exact ⟨z, hr.eq fun n => PA.tri (hy n) (PA.rev (PA.left (hz n) d))⟩

lemma dvd_of_kernel (h : PA.Strict r d) (hr : Whole r)
    (f : R →+* S) (hd : f d = 0) (hs : IsRegular (f r))
    (hstep : ∀ x, f x = 0 → ∃ y, r ∣ x-d*y) {x} (hx : f x = 0) :
    d ∣ x := by
  apply h.closed hr
  intro n
  induction n generalizing x with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨y,z,hz⟩ := hstep x hx
    have hf := congrArg f hz
    rw [map_sub, hx, map_mul, hd, zero_mul, sub_zero, map_mul] at hf
    obtain ⟨a,ha⟩ := ih (hs.left (hf.symm.trans (mul_zero _).symm))
    refine ⟨y+r*a, ?_⟩
    rw [pow_succ', mul_add, ← sub_sub, hz, mul_left_comm d, ← mul_sub]
    exact mul_dvd_mul_left _ ha

end PA.Strict

end

end OAI.NumberTheory.Transcendence.Deep
