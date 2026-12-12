module

public import OAI.NumberTheory.Transcendence.Modularity.Def.SieveDetect
public import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Descending Kummer radicals (modularity)

A pth root detected in `Detect` (fixed by Ω) is already fixed on
Gal over E adjoining p-power roots of unity — by coprimality or a
commutation argument. Reduce to finite cyclotomic level.

Then for odd p a pth root already lies over E up to torsion, by
cyclicity and a root-of-unity calculation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def.Sieving

open Arith Local Filter

variable {p : Nat.Primes} {ρ : Res p} {E : IntermediateField ℚ ℂ}

structure SieveData (ρ : Res p) (E : IntermediateField ℚ ℂ) : Prop where
  good : ρ.Good
  gal : ∃ H : Subgroup (projG ρ), Admissible p H ∧
    GK E = H.comap (proj ρ).rangeRestrict

namespace SieveData

lemma le (s : SieveData ρ E) : (proj ρ).ker ≤ GK E := by
  obtain ⟨H,-,he⟩ := s.gal
  rw [he]
  intro g hg
  have : (proj ρ).rangeRestrict g = 1 := Subtype.ext hg
  rw [Subgroup.mem_comap, this]
  exact H.one_mem

private lemma no_fix_five (hp : p.val = 5) (g : GQ) (h : (cycMod p g).val = -1)
    (z : qbar) (hz : z ^ p.val = 1) (hf : g z = z) : z = 1 := by
  have he : PadicInt.toZModPow 1 (cycQ p g).val = -1 := by
    rw [eq_neg_iff_add_eq_zero, ← map_one (PadicInt.toZModPow 1), ← map_add,
      ← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one,
      ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
      map_add, map_one, ← eq_neg_iff_add_eq_zero]
    exact h
  have hv : (-1 : ZMod (p.val ^ 1)).val = 4 := by rw [hp]; decide
  have hz' : z ^ p.val ^ 1 = 1 := by rwa [pow_one]
  rw [cycQ_spec p g hz', he, hv] at hf
  rw [hp] at hz
  grobner

variable [NumberField E] {x : qbar} {u : E}

lemma fixes (s : SieveData ρ E)
    (freq : ∃ᶠ Q in Enforce ρ, ∀ q ∈ Q, HasRoots u p.val q)
    (hn : x ≠ 0) (hx : x ^ p.val = inclQbar E u)
    (a : GQ) (ha : a ∈ GK E) (ca : cycQ p a = 1) : a x = x := by
  have fixed := detect_root (d := 1) s.good s.le (u := u)
    (by rw [pow_one]; exact freq) hn (by rwa [pow_one])
  have pow (g : GQ) (hg : g ∈ GK E) : delta x g ^ p.val = 1 :=
    delta_pow hn _ (by rw [hx]; exact apply_inclQbar E ⟨g,hg⟩ u)
  have mul (g) (hg : g ∈ GK E) : delta x (a*g) = delta x a * delta x g := by
    rw [delta_mul hn, fixes_roots (p := p) (d := 1) ca (by rw [pow_one]; exact pow g hg)]
  apply (delta_eq_one hn).mp
  obtain ⟨H,adm,hH⟩ := s.gal
  by_cases dvd : p.val ∣ Nat.card H
  · -- Here p=5. The scalar g (projectively trivial) acts nontrivially on μₚ;
    -- ag and ga must act identically on x.
    have hp := adm.resolve_right (not_not.mpr dvd)
    obtain ⟨g,pg,mg⟩ := minus_five s.good hp (dvd.trans H.card_subgroup_dvd_card)
    apply no_fix_five hp g mg _ (pow a ha)
    have eq := fixed ((a*g)⁻¹ * (g*a)) ⟨by simp [ca], by simp [pg]⟩
    have e : delta x (g*a) = delta x (a*g) := by
      rw [← mul_inv_cancel_left (a*g) (g*a), delta, AlgEquiv.mul_apply, eq]
      rfl
    rw [delta_mul hn, mul g (s.le pg), mul_comm (delta x a)] at e
    exact mul_left_cancel₀ (div_ne_zero ((map_ne_zero g).mpr hn) hn) e
  · -- a^(#H) fixes x, so a does too by coprimality.
    rw [hH, Subgroup.mem_comap] at ha
    have eq : (⟨_,ha⟩ : H) ^ Nat.card H = 1 := pow_card_eq_one'
    have pw (i : ℕ) : delta x (a ^ i) = delta x a ^ i := by
      induction i with
      | zero => simp [delta, hn]
      | succ i ih =>
        rw [pow_succ', mul _ ((GK E).pow_mem (by rw [hH]; exact ha) i), ih, pow_succ']
    have pw' : delta x a ^ Nat.card H = 1 := by
      rw [← pw, delta_eq_one hn]
      apply fixed
      refine ⟨(cycQ p).ker.pow_mem ca _, ?_⟩
      apply (proj ρ).mem_ker.mpr
      rw [map_pow]
      exact congrArg (fun b : H => b.val.val) eq
    rw [← orderOf_eq_one_iff]
    exact Nat.eq_one_of_dvd_one ((p.2.coprime_iff_not_dvd.mpr dvd) ▸
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (pow a (by rw [hH]; exact ha)))
        (orderOf_dvd_of_pow_eq_one pw'))

lemma finite_level (s : SieveData ρ E)
    (freq : ∃ᶠ Q in Enforce ρ, ∀ q ∈ Q, HasRoots u p.val q)
    (hn : x ≠ 0) (hx : x ^ p.val = inclQbar E u) :
    ∃ n, ∀ g ∈ GK E, modCyc (p.val ^ (n+3)) g = 1 → g x = x := by
  have op : IsOpen {g : GQ | g x = x} := isOpen_iff_mem_nhds.mpr fun g hg =>
    (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x) g).mono fun _ e => e.trans hg
  have c := ((isClosed_GK E).inter op.isClosed_compl).isCompact
  let U (n : ℕ) := {g | modCyc (p.val ^ n) g ≠ 1}
  have mono : Monotone U := fun i j h _ hg he => hg (ker_modCyc_le (pow_dvd_pow _ h) he)
  have cover : (GK E : Set GQ) ∩ {g : GQ | g x = x}ᶜ ⊆ ⋃ n, U n := by
    rintro g ⟨hg,ne⟩
    by_contra he
    apply ne
    apply s.fixes freq hn hx g hg
    refine Units.ext (PadicInt.ext_of_toZModPow.mp fun n => ?_)
    have eq : modCyc (p.val ^ n) g = 1 :=
      by_contra fun h => he (Set.mem_iUnion.mpr ⟨n,h⟩)
    rw [cycQ_toZModPow, eq, Units.val_one, Units.val_one, map_one]
  obtain ⟨n,h⟩ := c.elim_directed_cover U
    (fun _ => isOpen_ne_fun (continuous_modCyc _) continuous_const) cover mono.directed_le
  exact ⟨n, fun g hg he => by_contra fun ne => mono (Nat.le_add_right n 3) (h ⟨hg,ne⟩) he⟩

end SieveData

/-- The goal for exceptional classes: correcting factor z = ζ * sqrt(2)^i.
Raise z to p to get κ = t * 2^i (t finite order).
The correction itself needn't live over E, only κ does. -/
def Correct (p : Nat.Primes) (E : IntermediateField ℚ ℂ) (x : qbar) : Prop :=
  ∃ (z t : qbar) (i : ℕ),
    (i = 0 ∨ p.val = 2) ∧ IsOfFinOrder t ∧ z ^ p.val = t * 2 ^ i ∧
    ∀ g ∈ GK E, g (x / z) = x / z

variable {x z : qbar}

lemma fixed_div (hn : x ≠ 0) (hz : z ≠ 0) {g : GQ}
    (e : delta x g = delta z g) : g (x / z) = x / z := by
  rw [map_div₀, div_eq_div_iff ((map_ne_zero _).mpr hz) hz, mul_comm x]
  exact (div_eq_div_iff hn hz).mp e

private lemma match_delta {g : GQ} {n : ℕ} (N : 0 < n) (hd : delta x g ^ p.val = 1)
    (he : modCyc (p.val ^ n) g = 1 → delta x g = 1) :
    ∃ z : qbar, z ^ p.val ^ n = 1 ∧ delta x g = delta z g := by
  by_cases h : modCyc (p.val ^ n) g = 1
  · exact ⟨1, one_pow _, by rw [he h]; simp [delta]⟩
  have : Fact (1 < p.val ^ n) := ⟨one_lt_pow₀ p.2.one_lt N.ne'⟩
  obtain ⟨ζ,hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot qbar (p.val ^ n)
  have zn := hz.ne_zero (NeZero.ne _)
  have dne : delta ζ g ≠ 1 := by
    rw [Ne, delta_eq_one zn]
    rw [modCyc_eq_iff hz, Units.val_one, ZMod.val_one, pow_one] at h
    exact h
  have o := orderOf_dvd_of_pow_eq_one (delta_pow zn g
    (n := p.val ^ n) (by rw [hz.pow_eq_one, map_one]))
  have : NeZero (orderOf (delta ζ g)) := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne _) o⟩
  have dvd : p.val ∣ orderOf (delta ζ g) := by
    obtain ⟨i,-,hi⟩ := (Nat.dvd_prime_pow p.2).mp o
    rw [hi]
    apply dvd_pow_self
    rintro rfl
    rw [pow_zero, orderOf_eq_one_iff] at hi
    exact dne hi
  obtain ⟨j,-,eq⟩ := (IsPrimitiveRoot.orderOf (delta ζ g)).eq_pow_of_pow_eq_one
    (orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hd).trans dvd))
  exact ⟨ζ ^ j, by rw [pow_right_comm, hz.pow_eq_one, one_pow],
    by rw [← eq, delta, delta, map_pow, div_pow]⟩

/-- Finite cyclotomic level generation criterion: if y fixed over E(μₘ),
suffices to show it fixed by automorphisms over E up to generating mod m. -/
lemma fixed_of_generate {m : ℕ} {y : qbar}
    (fix : ∀ g ∈ GK E, modCyc m g = 1 → g y = y)
    (generate : ∀ H : Subgroup (ZMod m)ˣ,
      (∀ g ∈ GK E, g y = y → modCyc m g ∈ H) → (GK E).map (modCyc m) ≤ H) :
    ∀ g ∈ GK E, g y = y := by
  intro g hg
  let B := GK E ⊓ MulAction.stabilizer GQ y
  obtain ⟨s,hs,e⟩ := generate (B.map (modCyc m))
    (fun h hh hy => ⟨h,⟨hh,MulAction.mem_stabilizer_iff.mpr hy⟩,rfl⟩)
    (show modCyc m g ∈ _ from ⟨g,hg,rfl⟩)
  have hs' : s y = y := MulAction.mem_stabilizer_iff.mp hs.2
  rw [← mul_inv_cancel_left s g, AlgEquiv.mul_apply,
    fix (s⁻¹*g) ((GK E).mul_mem ((GK E).inv_mem hs.1) hg)
      (by rw [map_mul,map_inv,e,inv_mul_cancel]), hs']

lemma correct_odd {n : ℕ} (N : 0 < n) (odd : p.val ≠ 2) (hn : x ≠ 0)
    (pow : ∀ g ∈ GK E, g (x ^ p.val) = x ^ p.val)
    (fix : ∀ g ∈ GK E, modCyc (p.val ^ n) g = 1 → g x = x) :
    Correct p E x := by
  have := ZMod.isCyclic_units_of_prime_pow _ p.2 odd n
  have : Fact (1 < p.val ^ n) := ⟨one_lt_pow₀ p.2.one_lt N.ne'⟩
  let C := (GK E).map (modCyc (p.val ^ n))
  obtain ⟨c,hc⟩ := IsCyclic.exists_generator (α := C)
  obtain ⟨g,hg,e⟩ := c.prop
  obtain ⟨z,hz,he⟩ := match_delta N (delta_pow hn g (pow g hg))
    (fun h => (delta_eq_one hn).mpr (fix g hg h)) (p := p)
  have fin : IsOfFinOrder z :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨_, NeZero.pos _, hz⟩
  refine ⟨z, z^p.val, 0, .inl rfl, fin.pow, by simp, ?_⟩
  apply fixed_of_generate (m := p.val ^ n)
  · intro s hs ps
    rw [map_div₀, fix s hs ps, modCyc_spec s hz, ps, Units.val_one, ZMod.val_one, pow_one]
  · intro H hH b hb
    have mem : c.val ∈ H := e ▸ hH g hg (fixed_div hn fin.isUnit.ne_zero he)
    obtain ⟨i,hi⟩ := hc ⟨b,hb⟩
    change c^i = _ at hi
    rw [← show c.val ^ i = b from congrArg Subtype.val hi]
    exact H.zpow_mem mem _

end OAI.NumberTheory.Transcendence.Modularity.Def.Sieving
