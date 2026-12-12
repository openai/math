module

public import OAI.NumberTheory.Transcendence.Modularity.Galois.UnitParam
public import OAI.NumberTheory.Transcendence.Modularity.EighthRoot
public import OAI.NumberTheory.Transcendence.Modularity.Switch.Intersection
public import OAI.NumberTheory.Transcendence.Modularity.Switch.Off

/-!
# Quadratic signs in cyclotomic towers for 2 and 5
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.Switch

open Arith Arith.Local UnitParam

abbrev p₂ : Nat.Primes := ⟨2, by decide⟩
abbrev p₃ : Nat.Primes := ⟨3, by decide⟩
abbrev p₅ : Nat.Primes := ⟨5, by decide⟩


namespace Signs

lemma square {p : Nat.Primes} (u : ℤ_[p]ˣ) (hr : IsSquare (red p u))
    (hl : (2:ℤ_[p]) ∣ Multiplicative.toAdd (log p u)) : IsSquare u := by
  obtain ⟨r,hr⟩ := hr
  obtain ⟨x,hx⟩ := hl
  obtain ⟨v,hv⟩ := (equiv p).surjective (r, Multiplicative.ofAdd x)
  use v
  apply (equiv p).injective
  rw [map_mul,hv,equiv_apply]
  exact Prod.ext hr (Multiplicative.toAdd.injective (hx.trans (two_mul _)))

lemma odd {p : Nat.Primes} (h : (2 : ZMod p) ≠ 0) (u : ℤ_[p]ˣ) (hr : IsSquare (red p u)) :
    IsSquare u := by
  have hu : IsUnit (2 : ℤ_[p]) := by
    by_contra hn
    change _ ∈ IsLocalRing.maximalIdeal ℤ_[p] at hn
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_ofNat] at hn
    exact h hn
  exact square u hr hu.dvd

lemma threeSq (g : GQ) (h : (cycMod p₃ g).val = 1) : IsSquare (cycQ p₃ g) := by
  apply odd (by decide)
  use 1
  rw [one_mul]
  apply Units.ext
  change PadicInt.toZModPow 1 (cycQ p₃ g).val = 1
  change PadicInt.toZMod (cycQ p₃ g).val = 1 at h
  rw [← map_one PadicInt.toZMod, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZMod] at h
  rw [← map_one (PadicInt.toZModPow 1), ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZModPow, pow_one, ← PadicInt.maximalIdeal_eq_span_p]
  exact h


lemma conjugate_real {d : ℚ} {x : qbar} (hx : x^2 = d) (hd : 0 ≤ d) : conjQ x = x := by
  let r := Real.sqrt d
  have hr : r^2 = d := Real.sq_sqrt (by exact_mod_cast hd)
  have : (x:ℂ)^2 = (r:ℂ)^2 := by
    rw [← Complex.ofReal_pow,hr]
    simpa using congrArg Subtype.val hx
  apply Subtype.ext
  rw [coe_conjQ]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h|h <;> rw [h] <;> simp

lemma conjugate_nonreal {d : ℚ} {x : qbar} (hx : x^2 = d) (hd : d < 0) : conjQ x ≠ x := by
  intro h
  have hr := Complex.conj_eq_iff_re.mp ((coe_conjQ x).symm.trans (congrArg Subtype.val h))
  have : (x:ℂ).re ^ 2 = (d:ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, hr, Complex.ofReal_ratCast]
    simpa using congrArg Subtype.val hx
  exact (show (d:ℝ) < 0 by exact_mod_cast hd).not_ge (this ▸ sq_nonneg _)


lemma rational (x : qbar) (h : ∀ g : GQ, g x = x) : ∃ q : ℚ, ↑q = x := by
  obtain ⟨q,hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr h
  exact ⟨q, by simpa using hq⟩

structure Root (p : Nat.Primes) (d : ℚ) (x : qbar) : Prop where
  sq : x^2 = d
  fixed : ∀ g : GQ, cycQ p g = 1 → g x = x

variable {p : Nat.Primes} {d : ℚ} {x : qbar}

lemma yield_square (hx : x^2 = d) (h : ∀ g : GQ, g x = x) : IsSquare d := by
  obtain ⟨q,rfl⟩ := rational x h
  use q
  rw [sq] at hx
  exact_mod_cast hx.symm

lemma Root.pm (h : Root p d x) (g : GQ) : g x = x ∨ g x = -x := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, h.sq, map_ratCast]

lemma Root.plus (h : Root p d x) (g : GQ) (hg : IsSquare (cycQ p g)) : g x = x := by
  obtain ⟨t,ht⟩ := hg
  obtain ⟨b,rfl⟩ := cycQ_surjective p t
  have h' := h.fixed ((b*b)⁻¹*g) (by simp [ht])
  have : g x = (b*b) x := by simpa using congrArg (b*b) h'
  rw [this, AlgEquiv.mul_apply]
  rcases h.pm b with e|e <;> simp [e]


def bit (g : GQ) : ZMod p₂ :=
  PadicInt.toZMod (Multiplicative.toAdd (log p₂ (cycQ p₂ g)))

lemma bit_mul (g k : GQ) : bit (g*k) = bit g + bit k := by simp [bit]

lemma Root.zero_bit (h : Root p₂ d x) (hd : 0 ≤ d) (g : GQ) (hg : bit g = 0) : g x = x := by
  have hl : (2:ℤ_[p₂]) ∣ Multiplicative.toAdd (log p₂ (cycQ p₂ g)) := by
    rw [bit, ← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton] at hg
    simpa [p₂] using hg
  rcases (by decide : ∀ t : Torsion p₂, t = 1 ∨ t = -1) (red p₂ (cycQ p₂ g)) with j|j
  · exact h.plus g (square _ ⟨1,by simp [j]⟩ hl)
  · suffices (g * conjQ) x = x by rwa [AlgEquiv.mul_apply, conjugate_real h.sq hd] at this
    apply h.plus
    rw [map_mul, cycQ_conjQ]
    apply square
    · use 1; rw [map_mul,j]; simp [red]
    · rw [map_mul, log_neg,mul_one]; exact hl

lemma Root.one_bit (h : Root p₂ d x) (hd : 0 ≤ d) (hn : ¬ IsSquare d)
    (g : GQ) (hg : bit g ≠ 0) : g x = -x := by
  refine (h.pm g).resolve_left fun e => hn (yield_square h.sq fun k => ?_)
  by_cases hk : bit k = 0
  · exact h.zero_bit hd k hk
  · suffices (k*g) x = x by rwa [AlgEquiv.mul_apply, e] at this
    apply h.zero_bit hd
    rw [bit_mul]
    exact (by decide : ∀ a b : ZMod p₂, a ≠ 0 → b ≠ 0 → a+b=0) _ _ hk hg

lemma fixed_prim {z : qbar} {n : ℕ} (hz : IsPrimitiveRoot z (p.val^n)) (hn : n ≠ 0)
    (g : GQ) (hg : cycQ p g = 1) : g z = z := by
  have : Fact (1 < p.val^n) := ⟨one_lt_pow₀ p.2.one_lt hn⟩
  simp [cycQ_spec p g hz.pow_eq_one,hg,ZMod.val_one]

lemma Root.negative (h : Root p₂ d x) (hd : d < 0) :
    IsSquare (-d) ∨ IsSquare (-2*d) := by
  by_cases hn : IsSquare (-d)
  · exact Or.inl hn
  right
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot qbar 8
  have fix := fixed_prim (p := p₂) (n := 3) hz (by decide)
  have a : Root p₂ (-d) (x*z^2) :=
    ⟨by rw [mul_pow,h.sq,← pow_mul,eighth_fourth_pow hz];simp,
     fun g hg => by rw [map_mul,map_pow,h.fixed g hg,fix g hg]⟩
  have b : Root p₂ 2 (z+z⁻¹) :=
    ⟨by rw [eighth_add_inv_sq hz];norm_num, fun g hg => by rw [map_add,map_inv₀,fix g hg]⟩
  apply yield_square (x := (z+z⁻¹)*(x*z^2))
  · rw [mul_pow, b.sq,a.sq]; push_cast; ring
  intro g
  rw [map_mul]
  have ha := neg_nonneg.mpr hd.le
  have hb : (0:ℚ) ≤ 2 := by decide
  by_cases hg : bit g = 0
  · rw [a.zero_bit ha g hg,b.zero_bit hb g hg]
  · have : ¬ IsSquare (2:ℚ) := by simpa using nonsquare_prime 2
    rw [a.one_bit ha hn g hg,b.one_bit hb this g hg,neg_mul_neg]

lemma root_five : ∃ x, Root p₅ 5 x := by
  obtain ⟨z,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot qbar 5
  use 1+2*(z+z^4)
  constructor
  · push_cast
    have := hz.pow_eq_one
    have := hz.ne_one (by decide)
    grobner
  · intro g hg
    simp [map_ofNat, fixed_prim (p := p₅) (n := 1) hz (by decide) g hg]


lemma five_prime : Fact (Nat.Prime 5) := ⟨p₅.2⟩
attribute [local instance] five_prime

lemma conj_square : IsSquare (cycQ p₅ conjQ) := by
  apply odd (by decide)
  rw [cycQ_conjQ]
  have : red p₅ (-1) = -1 := by simp [red]
  rw [this]
  unfold IsSquare
  decide

def subgroup : Subgroup GQ where
  carrier := {g | IsSquare (cycQ p₅ g)}
  one_mem' := show IsSquare (cycQ p₅ 1) from ⟨1, by simp⟩
  mul_mem' := by simp only [Set.mem_ofPred_eq, map_mul]; exact fun h k => h.mul k
  inv_mem' := by simp only [Set.mem_ofPred_eq, map_inv]; exact fun h => h.inv

def F : IntermediateField ℚ qbar := IntermediateField.fixedField subgroup

lemma mem_F : x ∈ F ↔ ∀ g : GQ, IsSquare (cycQ p₅ g) → g x = x :=
  IntermediateField.mem_fixedField_iff _ _

lemma im (x : F) : (x.val : ℂ).im = 0 :=
  Complex.conj_eq_iff_im.mp (by rw [← coe_conjQ, mem_F.mp x.prop _ conj_square])

def re : F →+* ℝ where
  toFun x := (x.val : ℂ).re
  map_one' := by simp
  map_zero' := by simp
  map_mul' := by simp [Complex.mul_re, im]
  map_add' := by simp

-- Used locally only.
abbrev order : LinearOrder F := LinearOrder.lift' re re.injective
attribute [local instance] order

lemma strict : IsStrictOrderedRing F :=
  Function.Injective.isStrictOrderedRing re re.map_zero re.map_one re.map_add re.map_mul Iff.rfl Iff.rfl

lemma product {u v : ℤ_[p₅]ˣ} (hu : ¬ IsSquare u) (hv : ¬ IsSquare v) : IsSquare (u*v) := by
  apply odd (by decide)
  rw [map_mul]
  have aux : ∀ a b : Torsion p₅, ¬ IsSquare a → ¬ IsSquare b → IsSquare (a*b) := by
    unfold IsSquare
    decide
  exact aux _ _ (hu ∘ odd (by decide) _) (hv ∘ odd (by decide) _)

def tau (g : GQ) : F →ₐ[ℚ] F :=
  (g.toAlgHom.comp F.val).codRestrict F.toSubalgebra (by
    intro x
    change g x.val ∈ F
    rw [mem_F]
    intro k hk
    have : IsSquare (cycQ p₅ (g⁻¹*k*g)) := by simpa [mul_comm,mul_left_comm] using hk
    simpa using congrArg g (mem_F.mp x.prop _ this))

theorem five : Nonempty (Descent.Five F) := by
  obtain ⟨z,hz⟩ := root_five
  have ns : ¬ IsSquare (5:ℚ) := by simpa using nonsquare_prime 5
  obtain ⟨g,hg⟩ : ∃ g : GQ, g z ≠ z := not_forall.mp (ns ∘ yield_square hz.sq)
  refine ⟨⟨tau g,⟨z,mem_F.mpr hz.plus⟩,Subtype.ext ?_,Subtype.ext ((hz.pm g).resolve_left hg),?_,?_⟩⟩
  · change z^2 = F.val 5
    rw [map_ofNat,hz.sq]
    norm_num
  · exact fun x => Subtype.ext (mem_F.mp x.prop (g*g) ⟨_, map_mul _ _ _⟩)
  intro x hx
  have e : g x.val = x.val := congrArg Subtype.val hx
  have rat : ∀ k : GQ, k x.val = x.val := by
    intro k
    by_cases h : IsSquare (cycQ p₅ k)
    · exact mem_F.mp x.prop k h
    · simpa [e] using mem_F.mp x.prop (k*g) (by rw [map_mul]; exact product h (hg ∘ hz.plus g))
  obtain ⟨q,hq⟩ := rational _ rat
  exact ⟨q, Subtype.ext (by simpa using hq)⟩

end Signs

variable {p : Nat.Primes}

/-- The key two global conditions. -/
structure Sound (ρ : Res p) : Prop where
  strong : GR.AbsIrr (ρ.comp (cycQ p).ker.subtype)
  conj : ρ conjQ ≠ 1

lemma Sound.good {ρ : Res p} (h : Sound ρ) (hc : Continuous ρ)
    (hd : ρ.det = cycMod p) (hp : p.val ≤ 5) : ρ.Good :=
  ⟨hc, hd, h.strong.of_comp, h.conj, hp, h.strong⟩

lemma weak {ρ : Res p} (h : ¬ Sound ρ) (hd : ρ.det = cycMod p) (hp : (2:ZMod p) ≠ 0) :
    Off.Weak ρ (cycQ p) conjQ := by
  have e : (ρ conjQ).val.det = -1 := by
    rw [← GR.det_apply, hd, cycMod_conjQ]
    rfl
  refine ⟨cycQ_surjective p,hp,conjQ_mul_self,e,fun hi => h ⟨hi,?_⟩⟩
  intro he
  rw [he, Units.val_one, Matrix.det_one] at e
  grobner

lemma tracks_three {ρ : Res p₃} (h : ¬ Sound ρ) (hd : ρ.det = cycMod p₃) :
    Off.Tracks ρ :=
  Off.Weak.three (weak h hd (by decide))
    (fun g e => Signs.threeSq g (by rw [← hd]; exact e))

attribute [local instance] Signs.five_prime

lemma track_five {ρ : Res p₅} (h : ¬ Sound ρ) (hd : ρ.det = cycMod p₅) :
    ∃ u ≠ 0, ∀ g, IsSquare (cycQ p₅ g) → Off.To ρ g u u :=
  (weak h hd (by decide)).square Signs.conj_square

end OAI.NumberTheory.Transcendence.Modularity.Switch
