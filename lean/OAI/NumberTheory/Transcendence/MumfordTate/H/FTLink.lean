module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.FTFinitude
public import OAI.NumberTheory.Transcendence.Shared.TateLocal
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.RingTheory.Bezout

/-!
# Silent links from Tate paths

Over an algebraically closed complete ultrametric field of characteristic
zero and residue characteristic ≠ ℓ, the cover of a punctured closed disc
adjoining ℓ-power roots of the coordinate gives a silent link between any
two evaluations lifting equivariantly.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.FT

namespace Seq

variable {A B : Type} [CommRing A] [CommRing B] (s : A →+* A)

def sys (i j : ℕ) (_ : i ≤ j) : A →+* A := s^(j-i)

instance : DirectedSystem (fun _ => A) (fun i j h => sys s i j h) where
  map_self := by simp [sys]
  map_map := by
    intro k j i hij hjk x
    dsimp only [sys]
    rw [show k-i=k-j+(j-i) by omega, pow_add]
    rfl

abbrev D := DirectLimit (fun _ => A) (sys s)

abbrev of (i : ℕ) : A →+* D s := DirectLimit.Ring.of _ (sys s) i

lemma succ (i) (a : A) : of s (i+1) (s a) = of s i a := by
  have := DirectLimit.Ring.of_f (f := sys s) (Nat.le_succ i) a
  rwa [show sys s i (i+1) _ = s by simp [sys]] at this

lemma repr (x y : D s) : ∃ i a b, of s i a = x ∧ of s i b = y :=
  DirectLimit.induction₂ _ (fun _ _ _ => ⟨_,_,_,rfl,rfl⟩) x y

lemma descend {i : ℕ} {a b : A} (h : of s i a = of s i b) :
    ∃ (j : ℕ) (t : A →+* A), t a = t b ∧ ∀ x, of s j (t x) = of s i x := by
  obtain ⟨j,hij,_,e⟩ := Quotient.exact h
  exact ⟨j, sys s i j hij, e, DirectLimit.Ring.of_f (f := sys s) hij⟩

lemma domain [IsDomain A] : IsDomain (D s) := by
  have : NoZeroDivisors (D s) := by
    constructor
    intro x y e
    obtain ⟨i,a,b,rfl,rfl⟩ := repr s x y
    rw [← map_mul, ← map_zero (of s i)] at e
    obtain ⟨j,t,e',h⟩ := descend s e
    rw [map_mul, map_zero, mul_eq_zero] at e'
    rw [← h, ← h b]
    exact e'.imp (by intro p; rw [p,map_zero]) (by intro p; rw [p,map_zero])
  exact NoZeroDivisors.to_isDomain _

lemma bezout [IsBezout A] : IsBezout (D s) := by
  rw [IsBezout.iff_span_pair_isPrincipal]
  intro x y
  obtain ⟨i,a,b,rfl,rfl⟩ := repr s x y
  obtain ⟨c,hc⟩ := (IsBezout.span_pair_isPrincipal a b).principal
  have h : Ideal.span {a,b} = Ideal.span {c} := hc
  apply_fun Ideal.map (of s i) at h
  simp only [Ideal.map_span, Set.image_insert_eq, Set.image_singleton] at h
  exact ⟨_,h⟩

lemma divUnit (ℓ : ℕ) (hs : ∀ a, IsUnit a → ∃ b, b^ℓ = s a)
    (x : D s) (hx : IsUnit x) : ∃ y, y^ℓ = x := by
  obtain ⟨y,e⟩ := isUnit_iff_exists_inv.mp hx
  obtain ⟨i,a,b,rfl,rfl⟩ := repr s x y
  rw [← map_mul, ← map_one (of s i)] at e
  obtain ⟨j,t,e',h⟩ := descend s e
  rw [map_mul, map_one] at e'
  obtain ⟨c,hc⟩ := hs _ (isUnit_iff_exists_inv.mpr ⟨_, e'⟩)
  exact ⟨of s (j+1) c, by rw [← map_pow, hc, succ, h]⟩

lemma lift (f : ℕ → A →+* B) (h : ∀ i a, f (i+1) (s a) = f i a) :
    ∃ t : D s →+* B, ∀ i a, t (of s i a) = f i a := by
  refine ⟨DirectLimit.Ring.lift _ _ _ f ?_, fun _ _ => rfl⟩
  intro i j hij a
  induction j, hij using Nat.le_induction with
  | base => simp [sys]
  | succ j hij ih =>
    rw [sys, show j+1-i=(j-i)+1 by omega, pow_succ']
    exact (h j _).trans ih


variable {K : Type} [Field K] {σ : K →+* K} {X : Scheme.{0}}
    (τ : A →+* A) (f : Sp A ⟶ X)

def Lifted (x : Fix X σ) : Prop :=
  ∃ a : ℕ → A →+* K, Sp.map (a 0) ≫ f = x.val ∧
    (∀ i, (a (i+1)).comp s = a i) ∧ ∀ i, σ.comp (a i) = (a i).comp τ

lemma stable_eq [IsAlgClosed K] [CharZero K] [IsDomain A] [IsBezout A]
    {ℓ : ℕ} [NeZero ℓ] {α : Type} {m : Fix X σ → α}
    (hm : Stable ℓ m) (c : K →+* A)
    (hs : ∀ a, IsUnit a → ∃ b, b^ℓ = s a)
    (comm : τ.comp s = s.comp τ)
    (hf : Sp.map τ ≫ f = f)
    {x y} (hx : Lifted s τ f x) (hy : Lifted s τ f y) :
    m x = m y := by
  have := domain s
  have := bezout s
  have inj := ((of s 0).comp c).injective
  have := charZero_of_injective_ringHom inj
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K ℓ
  have sil := silent_of_bezout (hζ.map_of_injective inj) (divUnit s ℓ hs)
  obtain ⟨t,ht⟩ := lift s (fun i => (of s i).comp τ) (by
    intro i a
    change of _ _ (τ.comp s a) = _
    rw [comm, RingHom.comp_apply, succ]; rfl)
  let p := Sp.map (of s 0) ≫ f
  have fixed : Sp.map t ≫ p = p := by
    unfold p
    rw [← Category.assoc, ← Sp.map_comp,
      show t.comp (of s 0) = _ from RingHom.ext (ht 0), Sp.map_comp, Category.assoc, hf]
  have lift_pt {z : Fix X σ} (hz : Lifted s τ f z) :
      ∃ a, a ≫ p = z.val ∧ Sp.map σ ≫ a = a ≫ Sp.map t := by
    obtain ⟨a,hz,ha,hσ⟩ := hz
    obtain ⟨b,hb⟩ := lift s a (fun i => DFunLike.congr_fun (ha i))
    refine ⟨Sp.map b, ?_, ?_⟩
    · unfold p
      rw [← Category.assoc, ← Sp.map_comp,
        show b.comp (of s 0) = _ from RingHom.ext (hb 0), hz]
    rw [← Sp.map_comp, ← Sp.map_comp]
    refine congrArg _ (RingHom.ext fun u => ?_)
    obtain ⟨i,v,_,rfl,_⟩ := repr s u u
    rw [RingHom.comp_apply, RingHom.comp_apply, hb, ht, RingHom.comp_apply, hb]
    exact DFunLike.congr_fun (hσ i) v
  obtain ⟨a,a₁,a₂⟩ := lift_pt hx
  obtain ⟨b,b₁,b₂⟩ := lift_pt hy
  exact hm x y _ sil p _ fixed a b a₁ b₁ a₂ b₂

end Seq

lemma root_localized {R S : Type} [CommRing R] [CommRing S] [IsDomain R]
    [Algebra R S] {t : R} (hp : Prime t) [IsLocalization.Away t S]
    (ℓ : ℕ) (roots : ∀ a : R, IsUnit a → ∃ b, b^ℓ = a)
    (s : S →+* S) (st : s (algebraMap R S t) = (algebraMap R S t)^ℓ)
    (x : S) (hx : IsUnit x) : ∃ y, y^ℓ = s x := by
  have u : IsUnit (algebraMap R S t) := IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨n,a,h⟩ := IsLocalization.Away.surj t x
  obtain ⟨k,hk⟩ := (IsLocalization.Away.algebraMap_isUnit_iff (S := S) t (y := a)).mp (by
    rw [← h]; exact hx.mul (u.pow _))
  obtain ⟨i,_,ass⟩ := (dvd_prime_pow hp k).mp hk
  obtain ⟨w,e⟩ := ass.symm
  obtain ⟨b,hb⟩ := roots w w.isUnit
  rw [← e, map_mul, map_pow, ← hb, map_pow] at h
  apply_fun s at h
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, st,
    pow_right_comm _ ℓ i, pow_right_comm _ ℓ n, ← mul_pow] at h
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp (u.pow n)
  exact ⟨_ * v, by rw [mul_pow, ← h, mul_assoc, ← mul_pow, hv, one_pow, mul_one]⟩

@[expose] public section

open PowerSeries PowerSeries.Tate

variable (K : Type) [NormedField K] [IsUltrametricDist K]

/-- Functions on the punctured disc (affine open). -/
abbrev Disc := Localization.Away (var : Tate K 1)

namespace Disc

variable {K}

def ι : Tate K 1 →+* Disc K := algebraMap _ _

lemma unit : IsUnit (ι (K := K) var) :=
  IsLocalization.Away.algebraMap_isUnit _

def twist {σ : K →+* K} (hs : ∀ a, ‖σ a‖ = ‖a‖) : Disc K →+* Disc K :=
  IsLocalization.Away.lift var (g := ι.comp (Tate.twist hs)) (by
    rw [RingHom.comp_apply, twist_var]; exact unit)

lemma twist_ι {σ : K →+* K} (hs : ∀ a, ‖σ a‖ = ‖a‖) (z : Tate K 1) :
    twist hs (ι z) = ι (Tate.twist hs z) :=
  IsLocalization.Away.lift_eq _ _ _

variable [CompleteSpace K]

def eval {a : K} (n : ‖a‖ ≤ 1) (h : a ≠ 0) : Disc K →+* K :=
  IsLocalization.Away.lift var (g := (Tate.eval (K := K) n).toRingHom) (by simpa)

lemma eval_ι {a : K} (n : ‖a‖ ≤ 1) (h : a ≠ 0) (z : Tate K 1) :
    eval n h (ι z) = Tate.eval n z :=
  IsLocalization.Away.lift_eq _ _ _


end Disc

variable {K}

omit [IsUltrametricDist K] in
/-- Has compatible roots, fixed by σ. -/
def Roots (σ : K →+* K) (ℓ : ℕ) (a : K) : Prop :=
  ∃ r : ℕ → K, r 0 = a ∧ ∀ i, r (i+1)^ℓ = r i ∧ σ (r i) = r i

end

namespace Disc

open PowerSeries PowerSeries.Tate

variable {K : Type} [NormedField K] [IsUltrametricDist K]

lemma ext {B : Type} [CommRing B] {f g : Disc K →+* B}
    (h : ∀ z, f (ι z) = g (ι z)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (var : Tate K 1)) (RingHom.ext h)

variable [CompleteSpace K] (ℓ : ℕ)

lemma principal : IsPrincipalIdealRing (Disc K) := by
  refine ⟨fun I => ?_⟩
  rw [← IsLocalization.map_under (Submonoid.powers (var : Tate K 1)) _ I]
  exact Submodule.IsPrincipal.map_ringHom _ inferInstance

def pre : Tate K 1 →ₐ[K] Tate K 1 :=
  Tate.eval (x := var^ℓ) (by simp [norm_pow])

lemma pre_t : pre (K := K) ℓ var = var^ℓ := eval_var _

def step : Disc K →+* Disc K :=
  IsLocalization.Away.lift var (g := ι.comp (pre (K := K) ℓ).toRingHom) (by
    change IsUnit (ι (pre _ var))
    rw [pre_t, map_pow]
    exact unit.pow _)

lemma step_ι (z : Tate K 1) : step ℓ (ι z) = ι (pre ℓ z) :=
  IsLocalization.Away.lift_eq _ _ _

variable {σ : K →+* K} (hs : ∀ a, ‖σ a‖ = ‖a‖)

lemma commute : (twist hs).comp (step ℓ) = (step ℓ).comp (twist hs) :=
  ext fun z => by
    rw [RingHom.comp_apply, RingHom.comp_apply, step_ι, twist_ι, twist_ι, step_ι]
    exact congrArg _ (twist_eval hs _ (norm_twist hs) (twist_const hs)
      (x := (var : Tate K 1)^ℓ) _ (by rw [map_pow, twist_var]) z).symm

variable {ℓ} [NeZero ℓ] {X : Scheme.{0}} {f : Sp (Disc K) ⟶ X}

lemma lifted {a : K} {n : ‖a‖ ≤ 1} {h : a ≠ 0}
    {x : Fix X σ} (p : Sp.map (eval n h) ≫ f = x.val)
    (roots : Roots σ ℓ a) :
    Seq.Lifted (step ℓ) (twist hs) f x := by
  obtain ⟨r,rfl,hr⟩ := roots
  have nz (i) : r i ≠ 0 := by
    induction i with
    | zero => exact h
    | succ i ih =>
      intro e
      exact ih (by rw [← (hr i).1, e, zero_pow (NeZero.ne _)])
  have bd (i) : ‖r i‖ ≤ 1 := by
    induction i with
    | zero => exact n
    | succ i ih =>
      by_contra! e
      exact ih.not_gt (by rw [← (hr i).1, norm_pow]; exact one_lt_pow₀ e (NeZero.ne _))
  refine ⟨fun i => eval (bd i) (nz i), p, fun i => ext fun z => ?_, fun i => ext fun z => ?_⟩
  · rw [RingHom.comp_apply, step_ι, eval_ι, eval_ι]
    refine DFunLike.congr_fun (hom_ext ((Tate.eval (bd (i+1))).comp (pre (K := K) ℓ))
      (Tate.eval (bd i)) (by unfold pre; exact (Tate.continuous_eval (bd (i+1))).comp (Tate.continuous_eval (by simp [norm_pow])))
       (continuous_eval _) ?_) z
    rw [AlgHom.comp_apply, pre_t, map_pow, eval_var, eval_var, (hr i).1]
  · rw [RingHom.comp_apply, RingHom.comp_apply, twist_ι, eval_ι, eval_ι]
    exact (twist_eval hs σ hs (fun _ => rfl) _ (hr i).2 z).symm

public lemma link [IsAlgClosed K] [CharZero K] (nl : ‖(ℓ : K)‖ = 1)
    {α : Type} {m : Fix X σ → α} (hm : Stable ℓ m)
    (hf : Sp.map (twist hs) ≫ f = f)
    {a b : K} {na : ‖a‖ ≤ 1} {nb : ‖b‖ ≤ 1} {ha : a ≠ 0} {hb : b ≠ 0}
    {x y : Fix X σ}
    (p : Sp.map (eval na ha) ≫ f = x.val)
    (q : Sp.map (eval nb hb) ≫ f = y.val)
    (ra : Roots σ ℓ a) (rb : Roots σ ℓ b) :
    m x = m y := by
  have := IsLocalization.Away.isDomain (Disc K) (var_ne_zero (K := K) (r := 1))
  have := principal (K := K)
  refine Seq.stable_eq (step ℓ) (twist hs) f hm (ι.comp (algebraMap K _)) ?_ (commute ℓ hs)
    hf (lifted hs p ra) (lifted hs q rb)
  refine root_localized (prime_var (K := K)) ℓ
    (fun _ => unit_divisible ℓ nl (fun a => IsAlgClosed.exists_pow_nat_eq a (NeZero.pos _))) _ ?_
  change step ℓ (ι var) = (ι (K := K) var)^ℓ
  rw [step_ι, pre_t, map_pow]

end Disc

end OAI.NumberTheory.Transcendence.MumfordTate.H.FT
