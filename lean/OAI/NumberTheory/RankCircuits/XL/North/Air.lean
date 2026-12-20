module
public import OAI.NumberTheory.RankCircuits.XL.North.Seal
public import OAI.NumberTheory.RankCircuits.XL.North.Axis
import Mathlib.FieldTheory.Finite.Basic

/-! # Residue action and unramified quotient -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North
open Function Filter Topology

variable (p : Nat.Primes)

instance : IsGalois (ZMod p) (kL p) := ⟨⟩

/-- Restriction of a ring map to integral codomain. -/
def OL.restrict {R : Type*} [Ring R] (f : R →+* QL p) (hf : ∀ x, ‖f x‖ ≤ 1) : R →+* OL p where
  toFun x := OL.mk (f x) (hf x)
  map_zero' := by ext; simp
  map_one' := by ext; simp
  map_add' x y := by ext; simp
  map_mul' x y := by ext; simp

lemma OL.coe_restrict {R : Type*} [Ring R] (f : R →+* QL p) (hf : ∀ x, ‖f x‖ ≤ 1) (x : R) :
    (OL.restrict p f hf x : QL p) = f x := OL.coe_mk _ _

def OL.act (g : GLoc p) : OL p →+* OL p :=
  restrict p (g.toAlgHom.toRingHom.comp (algebraMap _ _))
    (fun x => by change ‖g _‖ ≤ 1; rw [norm_gloc]; exact x.bound)

lemma OL.coe_act (g : GLoc p) (x : OL p) : (OL.act p g x : QL p) = g x := OL.coe_mk _ _

private def gust (g : GLoc p) : kL p →+* kL p :=
  (red p).liftOfSurjective (red_surjective p) ⟨(red p).comp (OL.act p g), by
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, red_zero_iff, ← OL.norm_coe, OL.coe_act,
      norm_gloc, OL.norm_coe, ← red_zero_iff]
    exact hx⟩

private lemma gust_red (g : GLoc p) (x : OL p) :
    gust p g (red p x) = red p (OL.act p g x) :=
  RingHom.liftOfSurjective_comp_apply ..

lemma small_surjective : Surjective (small p) := by
  intro x
  obtain ⟨x, rfl⟩ := red_surjective p x
  exact ⟨x, small_coe p x⟩

private lemma gust_small (g : GLoc p) (x : QL p) :
    gust p g (small p x) = small p (g x) := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [← OL.coe_mk x hx, small_coe, gust_red, ← OL.coe_act, small_coe]
  rw [small_out p hx, small_out p (by rwa [norm_gloc]), map_zero]

private def galOf (e : kL p ≃+* kL p) : Gal(kL p/ZMod p) :=
  { e with
    commutes' := fun a => by
      change e _ = _
      rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast] }

def air : GLoc p →* Gal(kL p/ZMod p) where
  toFun g := galOf p
    { gust p g with
      invFun := gust p g⁻¹
      left_inv := fun x => by
        obtain ⟨x,rfl⟩ := small_surjective p x
        change gust _ _ (gust _ _ _) = _
        simp [gust_small]
      right_inv := fun x => by
        obtain ⟨x,rfl⟩ := small_surjective p x
        change gust _ _ (gust _ _ _) = _
        simp [gust_small] }
  map_one' := by
    ext x
    obtain ⟨x,rfl⟩ := small_surjective p x
    exact gust_small _ _ _
  map_mul' g h := by
    ext x
    obtain ⟨x,rfl⟩ := small_surjective p x
    change gust _ _ _ = gust _ _ (gust _ _ _)
    simp [gust_small]

lemma air_red (g : GLoc p) (x : OL p) :
    air p g (red p x) = red p (OL.act p g x) := gust_red p g x

lemma air_small (g : GLoc p) (x : QL p) :
    air p g (small p x) = small p (g x) := gust_small p g x

lemma continuous_air : Continuous (air p) := by
  apply continuous_gal
  intro g x
  obtain ⟨x, rfl⟩ := small_surjective p x
  filter_upwards [eventually_eval _ g x] with h hh
  rw [air_small, air_small, hh]

def drift : Gal(kL p/ZMod p) := galOf p (frobeniusEquiv _ p)

lemma drift_apply (x : kL p) : drift p x = x ^ (p : ℕ) := by rfl

lemma air_eq_one {g : GLoc p} : air p g = 1 ↔ g ∈ inertia p := by
  rw [mem_inertia_iff]
  constructor
  · intro h x hx
    apply (small_eq_iff p (by rwa [norm_gloc] : ‖g x‖ ≤ 1) hx).mp
    rw [← air_small, h]; rfl
  · intro h
    ext x
    obtain ⟨x, rfl⟩ := red_surjective p x
    rw [air_red, AlgEquiv.one_apply, red_eq_iff, ← OL.norm_coe, map_sub, OL.coe_act]
    exact h _ x.bound

lemma inertia_ker : inertia p = (air p).ker := Subgroup.ext fun _ => (air_eq_one p).symm

lemma air_eq_drift {g : GLoc p} : air p g = drift p ↔ Froben p g := by
  constructor
  · intro h x hx
    apply (small_eq_iff p (by rwa [norm_gloc] : ‖g x‖ ≤ 1)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx : ‖x ^ (p : ℕ)‖ ≤ 1)).mp
    rw [← air_small, h, drift_apply, small_pow]
  · intro h
    ext x
    obtain ⟨x,rfl⟩ := red_surjective p x
    rw [air_red, drift_apply, ← map_pow, red_eq_iff, ← OL.norm_coe, map_sub, OL.coe_act, map_pow]
    exact h _ x.bound

lemma small_inertia {g : GLoc p} (hg : g ∈ inertia p) (x : QL p) :
    small p (g x) = small p x := by
  rw [← air_small, (air_eq_one p).mpr hg]; rfl

lemma Froben.small_action {p : Nat.Primes} {f : GLoc p} (hf : Froben p f) (x : QL p) :
    small p (f x) = small p x ^ (p : ℕ) := by
  rw [← air_small, (air_eq_drift p).mpr hf, drift_apply]

section roots
variable {n : ℕ}

lemma norm_of_root (hn : n ≠ 0) {x : QL p} (hx : x ^ n = 1) : ‖x‖ = 1 :=
  pow_left_inj₀ (norm_nonneg _) zero_le_one hn |>.mp (by rw [← norm_pow, hx, norm_one, one_pow])

lemma root_small_one {x : QL p} (hx : x ^ n = 1) (hn : ¬(p : ℕ) ∣ n)
    (h : small p x = 1) : x = 1 := by
  let a := OL.mk x ((small_ne_zero p).mp (h ▸ one_ne_zero)).le
  have ha : red p a = 1 := by rw [← small_coe, OL.coe_mk, h]
  have hm : a ^ n = 1 := by ext; simpa [a] using hx
  have he := geom_sum_mul a n
  rw [hm, sub_self] at he
  rcases mul_eq_zero.mp he with h0 | h1
  · have hh : (n : kL p) = 0 := by simpa [ha] using congrArg (red p) h0
    exact (hn ((CharP.cast_eq_zero_iff _ (p : ℕ) _).mp hh)).elim
  · simpa [a] using congrArg (algebraMap (OL p) (QL p)) (sub_eq_zero.mp h1)

lemma eq_root {x y : QL p} (hx : x ^ n = 1) (hy : y ^ n = 1) (hn : ¬(p : ℕ) ∣ n)
    (h : small p x = small p y) : x = y := by
  have hn' : n ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
  have uy := norm_of_root p hn' hy
  have y0 : y ≠ 0 := by intro e; simp [e] at uy
  rw [← div_eq_one_iff_eq y0, div_eq_mul_inv]
  refine root_small_one p (by rw [mul_pow, hx, inv_pow, hy]; simp) hn ?_
  rw [small_mul p (norm_of_root p hn' hx).le (by simp [uy]), small_inv, h,
    mul_inv_cancel₀ ((small_ne_zero p).mpr uy)]

lemma primitive_small {x : QL p} (hx : IsPrimitiveRoot x n) (hn : ¬(p : ℕ) ∣ n) :
    IsPrimitiveRoot (small p x) n where
  pow_eq_one := by rw [← small_pow, hx.pow_eq_one, small_one]
  dvd_of_pow_eq_one i hi := hx.dvd_of_pow_eq_one i (root_small_one p
    (by rw [pow_right_comm, hx.pow_eq_one, one_pow]) hn (by rwa [small_pow]))

lemma inertia_root {g : GLoc p} (hg : g ∈ inertia p) {x : QL p}
    (hx : x ^ n = 1) (hn : ¬(p : ℕ) ∣ n) : g x = x :=
  eq_root p (by rw [← map_pow,hx,map_one]) hx hn (small_inertia p hg x)

lemma Froben.root_action {p : Nat.Primes} {f : GLoc p} (hf : Froben p f)
    {x : QL p} (hx : x ^ n = 1) (hn : ¬(p : ℕ) ∣ n) : f x = x ^ (p : ℕ) :=
  eq_root p (by rw [← map_pow,hx,map_one])
    (by rw [pow_right_comm,hx,one_pow]) hn (by rw [hf.small_action,small_pow])

lemma lift_root {a : kL p} (ha : a ^ n = 1) (hn : ¬(p : ℕ) ∣ n) :
    ∃ x, small p x = a ∧ x ^ n = 1 := by
  have : NeZero n := ⟨by rintro rfl; exact hn (dvd_zero _)⟩
  have hz := via_primitive p (NeZero.ne n)
  obtain ⟨i,_,rfl⟩ := (primitive_small p hz hn).eq_pow_of_pow_eq_one ha
  exact ⟨via p (zeta n) ^ i, small_pow .., by rw [pow_right_comm,hz.pow_eq_one,one_pow]⟩

end roots

section gal
variable (K : Type*) {L : Type*} [Field K] [Field L] [Algebra K L] [IsGalois K L]

lemma finite_gal_range (x : L) : (Set.range fun g : Gal(L/K) => g x).Finite := by
  let : TopologicalSpace L := ⊥
  let : DiscreteTopology L := ⟨rfl⟩
  exact (isCompact_range (locally_eval K x).continuous).finite_of_discrete

lemma gal_period (g : Gal(L/K)) (x : L) : ∃ d : ℕ, 0 < d ∧ (g ^ d) x = x := by
  have := (finite_gal_range K x).to_subtype
  obtain ⟨a,b,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => Set.rangeFactorization (fun g : Gal(L/K) => g x) (g^i))
  replace e : (g ^ a) x = (g ^ b) x := congrArg Subtype.val e
  wlog h : a < b generalizing a b
  · exact this b a (Ne.symm ne) e.symm (by omega)
  refine ⟨b-a, by omega, (g ^ a).injective ?_⟩
  rw [← AlgEquiv.mul_apply, ← pow_add, Nat.add_sub_of_le h.le, e]

lemma whole_of_fixed (H : Subgroup Gal(L/K)) (hc : IsClosed (H : Set Gal(L/K)))
    (h : ∀ x : L, (∀ g ∈ H, g x = x) → ∃ k, algebraMap K L k = x) : H = ⊤ := by
  have e := InfiniteGalois.fixingSubgroup_fixedField (⟨H,hc⟩ : ClosedSubgroup Gal(L/K))
  change (IntermediateField.fixedField H).fixingSubgroup = H at e
  have hf : IntermediateField.fixedField H = ⊥ :=
    bot_unique fun x hx => IntermediateField.mem_bot.mpr (h x ((IntermediateField.mem_fixedField_iff _ _).mp hx))
  rw [hf, IntermediateField.fixingSubgroup_bot] at e
  exact e.symm

end gal

lemma drift_pow (n : ℕ) (x : kL p) : (drift p ^ n) x = x ^ (p : ℕ)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, drift_apply, pow_succ (p : ℕ), pow_mul]

lemma tame_degree {d : ℕ} (hd : 0 < d) : ¬(p : ℕ) ∣ (p : ℕ)^d - 1 := by
  intro h
  have hpos : 1 < (p : ℕ)^d := one_lt_pow₀ p.2.one_lt hd.ne'
  have := Nat.dvd_sub (dvd_pow_self _ hd.ne') h
  rw [Nat.sub_sub_self hpos.le] at this
  exact p.2.not_dvd_one this

lemma residue_torsion {a : kL p} (ha : a ≠ 0) : ∃ n : ℕ, ¬(p : ℕ) ∣ n ∧ a ^ n = 1 := by
  obtain ⟨d,hd,e⟩ := gal_period _ (drift p) a
  rw [drift_pow] at e
  refine ⟨_, tame_degree p hd, mul_right_cancel₀ ha ?_⟩
  have hpos : 1 < (p : ℕ)^d := one_lt_pow₀ p.2.one_lt hd.ne'
  rw [← pow_succ, Nat.sub_add_cancel hpos.le, e, one_mul]

lemma gloc_fixed {x : QL p} (h : ∀ g : GLoc p, g x = x) :
    ∃ y, algebraMap ℚ_[p] (QL p) y = x :=
  IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed x).mpr h)

lemma gloc_fixed_int {x : QL p} (h : ∀ g : GLoc p, g x = x) (hx : ‖x‖ ≤ 1) :
    ∃ y, algebraMap ℤ_[p] (QL p) y = x := by
  obtain ⟨y,rfl⟩ := gloc_fixed p h
  rw [norm_ratQL] at hx
  exact ⟨⟨y,hx⟩, IsScalarTower.algebraMap_apply _ ℚ_[p] _ _⟩

lemma surjective_air : Surjective (air p) := by
  rw [← MonoidHom.range_eq_top]
  refine whole_of_fixed _ _ (isCompact_range (continuous_air p)).isClosed ?_
  intro a h
  obtain rfl | ha := eq_or_ne a 0
  · exact ⟨0, map_zero _⟩
  obtain ⟨n,hn,he⟩ := residue_torsion p ha
  obtain ⟨x,rfl,hx⟩ := lift_root p he hn
  have hx' : ‖x‖ = 1 := (small_ne_zero p).mp ha
  obtain ⟨y,rfl⟩ := gloc_fixed_int p (fun g => eq_root p (by rw [← map_pow,hx,map_one]) hx hn
    (by rw [← air_small]; exact h _ ⟨g,rfl⟩)) hx'.le
  exact ⟨_, (small_int p y).symm⟩

lemma exists_froben : ∃ f, Froben p f := by
  obtain ⟨f,h⟩ := surjective_air p (drift p)
  exact ⟨f, (air_eq_drift p).mp h⟩

lemma drift_generates (H : Subgroup Gal(kL p/ZMod p))
    (hc : IsClosed (H : Set Gal(kL p/ZMod p))) (hf : drift p ∈ H) : H = ⊤ := by
  refine whole_of_fixed _ _ hc ?_
  intro a h
  have ha : a ∈ (⊥ : Subfield (kL p)) :=
    (Subfield.mem_bot_iff_pow_eq_self _ p).mpr ((drift_apply p _).symm.trans (h _ hf))
  exact (show (⊥ : Subfield (kL p)) ≤ (algebraMap (ZMod p) (kL p)).fieldRange from bot_le) ha

theorem Froben.generates {p : Nat.Primes} {f : GLoc p} (hf : Froben p f) (H : Subgroup (GLoc p))
    (hc : IsClosed (H : Set (GLoc p))) (hi : inertia p ≤ H) (h : f ∈ H) : H = ⊤ := by
  have hall := drift_generates p (H.map (air p)) (hc.isCompact.image (continuous_air p)).isClosed
    ⟨f,h,(air_eq_drift p).mpr hf⟩
  apply top_unique
  intro g _
  obtain ⟨v,hv,e⟩ := show air p g ∈ H.map (air p) by rw [hall]; trivial
  have hgv : g*v⁻¹ ∈ inertia p := (air_eq_one p).mp (by rw [map_mul, map_inv,e,mul_inv_cancel])
  simpa using H.mul_mem (hi hgv) hv

lemma Froben.fixed {p : Nat.Primes} {f : GLoc p} (hf : Froben p f) {x : QL p}
    (hi : ∀ g ∈ inertia p, g x = x) (h : f x = x) :
    ∃ y, algebraMap ℚ_[p] (QL p) y = x := by
  have he := hf.generates (MulAction.stabilizer (GLoc p) x)
    (isClosed_eq (locally_eval _ x).continuous continuous_const) (fun g hg => hi g hg) h
  exact gloc_fixed p fun g => show g ∈ MulAction.stabilizer (GLoc p) x by rw [he]; trivial
