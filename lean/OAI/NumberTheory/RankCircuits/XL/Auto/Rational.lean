module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Compact
public import OAI.NumberTheory.RankCircuits.XL.Auto.QGroup

/-!
# Diagonal rational matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

lemma rat_integer (x : ℚ) (h : ∀ q : Primes, ‖(x : ℚ_[q])‖ ≤ 1) :
    ∃ a : ℤ, ↑a = x := by
  have e : x.den = 1 := by
    by_contra hn
    obtain ⟨q,p,d⟩ := Nat.exists_prime_and_dvd hn
    have : Fact (Nat.Prime q) := ⟨p⟩
    exact (padic_isUnit_natCast ⟨q,p⟩ _).mp (PadicInt.isUnit_den x (h _)) d
  exact ⟨x.num, by simpa [e] using x.num_div_den⟩

lemma pos_rat_unit (x : ℚ) (hx : 0 < x)
    (h : ∀ q : Primes, ‖(x : ℚ_[q])‖ = 1) : x = 1 := by
  obtain ⟨a,ha⟩ := rat_integer x fun q => (h q).le
  obtain ⟨b,hb⟩ := rat_integer x⁻¹ fun q => by simp [h]
  have e : (a : ℚ) * b = 1 := by rw [ha,hb,mul_inv_cancel₀ hx.ne']
  have u := IsUnit.of_mul_eq_one (a := a) b (by exact_mod_cast e)
  rcases Int.isUnit_iff.mp u with rfl|rfl <;> norm_num at ha <;> linarith

lemma rat_eventually_integral (x : ℚ) :
    ∀ᶠ q : Primes in cofinite, ‖(x : ℚ_[q])‖ ≤ 1 :=
  (large_not_dvd x.den_nz).mono fun _ d => Padic.norm_rat_le_one d


lemma rat_eventually_unit (x : ℚ) (h : x ≠ 0) :
    ∀ᶠ q : Primes in cofinite, ‖(x : ℚ_[q])‖ = 1 := by
  filter_upwards [rat_eventually_integral x, rat_eventually_integral x⁻¹] with q hx hy
  have p : 0 < ‖(x : ℚ_[q])‖ := norm_pos_iff.mpr (by exact_mod_cast h)
  rw [Rat.cast_inv, norm_inv, inv_le_one₀ p] at hy
  exact hx.antisymm hy

/-- Rational inclusion in a local group. -/
def qrat (q : Primes) : QG →* Gq q :=
  (GL2.map (Rat.castHom _)).comp QG.toGL2

section

variable (q : Primes) (x : QG)

@[simp] lemma qrat_a : (qrat q x).a = x.m.a := rfl
@[simp] lemma qrat_b : (qrat q x).b = x.m.b := rfl
@[simp] lemma qrat_c : (qrat q x).c = x.m.c := rfl
@[simp] lemma qrat_d : (qrat q x).d = x.m.d := rfl

@[simp] lemma det_qrat :
    (qrat q x).det = Units.map (Rat.castHom ℚ_[q]) x.m.det :=
  GL2.det_map _ _

lemma qrat_injective : Function.Injective (qrat q) :=
  fun _ _ h => QG.ext (GL2.map_injective _ (Rat.castHom ℚ_[q]).injective h)

lemma qrat_eventually_integral : ∀ᶠ q in cofinite, qrat q x ∈ integral q := by
  filter_upwards [rat_eventually_integral x.m.a, rat_eventually_integral x.m.b,
    rat_eventually_integral x.m.c, rat_eventually_integral x.m.d,
    rat_eventually_unit _ x.m.det.ne_zero] with q a b c d h
  rw [integral, mem_kin_range, det_qrat]
  exact ⟨a,b,c,d,h⟩

end

/-- Rational inclusion. -/
def irat : QG →* GA where
  toFun x := GA.of (fun q => qrat q x) (qrat_eventually_integral x)
  map_one' := GA.ext fun q => map_one (qrat q)
  map_mul' x y := GA.ext fun q => map_mul (qrat q) x y

@[simp] lemma evG_irat (q : Primes) (x : QG) : evG q (irat x) = qrat q x := rfl

lemma irat_injective : Function.Injective irat :=
  fun _ _ h => qrat_injective default (congrArg (evG _) h)

/-- Integral inclusion. -/
def sgK : SG →* KA where
  toFun x := fun q => sg ℤ_[q] x
  map_one' := funext fun _ => map_one _
  map_mul' x y := funext fun _ => map_mul _ x y

@[simp] lemma sgK_apply (γ : SG) (q : Primes) :
    sgK γ q = sg ℤ_[q] γ := rfl

@[simp] lemma kin_sg (γ : SG) (q : Primes) :
    kin q (sg _ γ) = sg _ γ := map_sg ..

@[simp] lemma qrat_sgQ (q : Primes) (γ : SG) :
    qrat q (sgQ γ) = sg _ γ := map_sg ..

@[simp] lemma irat_sgQ (γ : SG) :
    irat (sgQ γ) = ig (sgK γ) := by
  apply GA.ext
  intro q
  simp

lemma sgK_injective : Function.Injective sgK :=
  fun _ _ h => sg_injective _ (congrFun h default)

@[simp] lemma det_sgK (γ : SG) : KA.det (sgK γ) = 1 := by
  funext q
  simp

@[simp] lemma res_sgK (N : ℕ) [NeZero N] (γ : SG) :
    KA.res N (sgK γ) = sg _ γ := by
  apply KA.cut_ext
  intro q
  simp [Kq.res]

/-- Intersection of rational and standard maximal compact. -/
lemma irat_mem_range_ig (x : QG) :
    irat x ∈ ig.range ↔ ∃ γ, sgQ γ = x := by
  constructor
  · intro h
    have h' (q : Primes) := (mem_kin_range q (qrat q x)).mp ((mem_range_ig _).mp h q)
    obtain ⟨a,ha⟩ := rat_integer x.m.a (fun q => (h' q).1)
    obtain ⟨b,hb⟩ := rat_integer x.m.b (fun q => (h' q).2.1)
    obtain ⟨c,hc⟩ := rat_integer x.m.c (fun q => (h' q).2.2.1)
    obtain ⟨d,hd⟩ := rat_integer x.m.d (fun q => (h' q).2.2.2.1)
    have e := pos_rat_unit _ x.pos (fun q => by
      have := (h' q).2.2.2.2
      rw [det_qrat] at this
      exact this)
    rw [GL2.val_det, ← ha, ← hb, ← hc, ← hd] at e
    exact ⟨⟨!![a,b;c,d], by rw [Matrix.det_fin_two_of]; exact_mod_cast e⟩,
      QG.ext (GL2.ext ha hb hc hd)⟩
  · rintro ⟨γ,rfl⟩
    exact ⟨_, (irat_sgQ γ).symm⟩

lemma exists_sg_of_irat_eq_ig {x : QG} {k : KA} (h : irat x = ig k) :
    ∃ γ, sgQ γ = x ∧ sgK γ = k := by
  obtain ⟨γ,rfl⟩ := (irat_mem_range_ig x).mp ⟨_,h.symm⟩
  rw [irat_sgQ] at h
  exact ⟨γ,rfl,ig_injective h⟩

variable (q : Primes)

@[simp] lemma qrat_turn : qrat q QG.turn = GL2.turn := GL2.map_turn _

@[simp] lemma qrat_upper (x : ℚ) :
    qrat q (QG.upper x) = GL2.upper ↑x := GL2.map_upper _ _

@[simp] lemma qrat_lower (x : ℚ) :
    qrat q (QG.lower x) = GL2.lower ↑x := GL2.map_lower _ _

@[simp] lemma qrat_scalar (u : ℚˣ) :
    qrat q (QG.scalar u) = GL2.scalar (Units.map (Rat.castHom ℚ_[q]) u) :=
  GL2.map_scalar _ _

@[simp] lemma qrat_diagA (x : ℚ) (hx : 0 < x) :
    qrat q (QG.diagA x hx) =
      GL2.diagA (Units.map (Rat.castHom ℚ_[q]) (Units.mk0 _ hx.ne')) :=
  GL2.map_diagA _ _

@[simp] lemma qrat_diagD (x : ℚ) (hx : 0 < x) :
    qrat q (QG.diagD x hx) =
      GL2.diagD (Units.map (Rat.castHom ℚ_[q]) (Units.mk0 _ hx.ne')) :=
  GL2.map_diagD _ _

end OAI.NumberTheory.RankCircuits.XL.Auto
