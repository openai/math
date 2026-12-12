module

public import OAI.NumberTheory.Transcendence.Arith.CFT.NormCharacter
public import OAI.NumberTheory.Transcendence.Arith.Local.ModCyc
public import OAI.NumberTheory.Transcendence.Arith.ArchCyc
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# Auxiliary cyclotomic characters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT.Descent

open Filter NumberField Place Local

section

variable (K : IntermediateField ℚ ℂ)
variable {m : ℕ} (φ : (ZMod m)ˣ →* qbar)

/-- A cyclotomic character. -/
def cycChar : GalChar K where
  toMonoidHom := φ.comp ((modCyc m).comp (GK K).subtype)
  isOpen_ker := ((isLocallyConstant_modCyc m) {x | φ x = 1}).preimage continuous_subtype_val

@[simp] lemma cycChar_apply (g : GK K) : cycChar K φ g = φ (modCyc m g) := rfl

variable [NumberField K] [NeZero m]

lemma exists_cycChar [CycloAux] : ∃ ψ : Hecke K, Match (cycChar K φ) ψ ∧
    (∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ m → ∀ ι : qbar →+* Qpbar p,
      FrobMatch (cycChar K φ) ψ ι) ∧
    ∀ g (h : archConj g ∈ GK K), ψ.parity (.mk (archEmb K g)) = cycChar K φ ⟨_,h⟩ := by
  obtain ⟨ψ,hf,ha⟩ := CycloAux.exists_cyclo K m φ
  have hs (p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ m) (ι : qbar →+* Qpbar p) :
      FrobMatch (cycChar K φ) ψ ι := by
    intro g hg x hx
    rw [cycChar_apply]
    exact (hf _ (by rwa [resPrime_finPlace]) x hx _ (by
      simpa [resCard_eq_absNorm] using hg.modCyc_inv hp)).symm
  refine ⟨ψ, ?_, hs, fun g h => ?_⟩
  · have hp : ∀ᶠ p : Nat.Primes in cofinite, m < p.val := by
      apply (Set.finite_Iic m).preimage Subtype.val_injective.injOn |>.subset
      exact fun p (h : ¬ m < p.val) => not_lt.mp h
    filter_upwards [hp] with p hp using hs p.val (fun hd => hp.not_ge (Nat.le_of_dvd (NeZero.pos m) hd))
  · rw [cycChar_apply, ha]
    · simp only [modCyc_archConj]
    · exact (InfinitePlace.isReal_mk_iff ..).mpr ((archConj_mem_GK_iff ..).mp h)

end

private lemma order_test {q d : ℕ} (hq : 1 < q) (hd : 0 < d)
    (a : (ZMod (q^d - 1))ˣ) (ha : a.val = q) :
    orderOf a = d := by
  have he (m : ℕ) : a ^ m = 1 ↔ q^d - 1 ∣ q^m - 1 := by
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, ha, Units.val_one,
      ← ZMod.natCast_eq_zero_iff, Nat.cast_sub (one_le_pow₀ hq.le), Nat.cast_pow, Nat.cast_one,
      sub_eq_zero]
  rw [orderOf_eq_iff hd]
  refine ⟨(he _).mpr dvd_rfl, fun m hm hm' h => ?_⟩
  have h1 : 1 < q^m := one_lt_pow₀ hq hm'.ne'
  have h2 := Nat.le_of_dvd (Nat.sub_pos_of_lt h1) ((he _).mp h)
  have h3 : q^m < q^d := pow_lt_pow_right₀ hq hm
  omega

variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K)

lemma test_frob {p : ℕ} [Fact p.Prime] {ι : qbar →+* Qpbar p}
    {g : GK K} (hg : IsGeoFrobK K ι g⁻¹) :
    ∃ (m : ℕ) (_ : NeZero m) (φ : (ZMod m)ˣ →* qbar), ¬ p ∣ m ∧ cycChar K φ g = χ g := by
  let q := resCard K ι
  have he : q = p ^ resDeg K ι := resCard_eq_pow ..
  have hp := (Fact.out : p.Prime)
  have hq : 1 < q := he.symm ▸ one_lt_pow₀ hp.one_lt (resDeg_pos K ι).ne'
  let m := q^orderOf χ - 1
  have hqd := one_lt_pow₀ hq χ.orderOf_pos.ne'
  have : NeZero m := ⟨(Nat.sub_pos_of_lt hqd).ne'⟩
  have hm : ¬ p ∣ m := by
    have ha : p ∣ q := he.symm ▸ dvd_pow_self _ (resDeg_pos K ι).ne'
    intro hb
    exact hp.not_dvd_one ((Nat.dvd_add_right hb).mp
      ((Nat.sub_add_cancel hqd.le).symm ▸ dvd_pow ha χ.orderOf_pos.ne'))
  have ho : orderOf (modCyc m g) = orderOf χ :=
    order_test hq χ.orderOf_pos _ (by simpa using hg.modCyc_inv hm)
  obtain ⟨φ,hφ⟩ := exists_char_eq (modCyc m g) (z := χ g)
    (by rw [ho, ← Char.pow_apply, pow_orderOf_eq_one, Char.one_apply])
  exact ⟨m, inferInstance, φ, hm, hφ⟩

omit [NumberField K] in
lemma test_arch (g : GQ) (h : archConj g ∈ GK K) :
    ∃ φ : (ZMod 3)ˣ →* qbar, cycChar K φ ⟨_,h⟩ = χ ⟨_,h⟩ := by
  simp only [cycChar_apply, modCyc_archConj]
  apply exists_char_eq
  have he : orderOf (-1 : (ZMod 3)ˣ) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  rw [he, sq, ← map_mul, show (⟨_,h⟩ : GK K) * ⟨_,h⟩ = 1 from Subtype.ext (archConj_mul_self g),
    map_one]

private lemma rich_root (p : ℕ) [Fact p.Prime] :
    ∃ φ : (ZMod p)ˣ →* qbar, ∀ z : qbar, z ^ (p-1) = 1 → ∃ u, φ u = z := by
  obtain ⟨a,ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card] at ha
  have : NeZero (p-1) := ⟨(Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt).ne'⟩
  have hr := isPrimitiveRoot_tateRoot (p-1)
  obtain ⟨φ,hφ⟩ := exists_char_eq a (z := tateRoot (p-1)) (by rw [ha,hr.pow_eq_one])
  refine ⟨φ, fun z hz => ?_⟩
  obtain ⟨i,_,hi⟩ := hr.eq_pow_of_pow_eq_one hz
  exact ⟨a ^ i, by rw [map_pow,hφ,hi]⟩

variable {m : ℕ} (φ : (ZMod m)ˣ →* qbar)

def test : IntermediateField ℚ ℂ := (χ / cycChar K φ).H

instance : NumberField (test χ φ) := inferInstanceAs (NumberField (χ / cycChar K φ).H)

lemma le_test : K ≤ test χ φ := Char.le_H _

lemma mem_test (g : GK K) : (g : GQ) ∈ GK (test χ φ) ↔ cycChar K φ g = χ g := by
  rw [← mem_GKrel, test, Char.GKrel_H, Char.mem_ker, Char.div_apply,
    div_eq_one_iff_eq ((cycChar K φ).ne_zero _), eq_comm]

lemma base_test :
    χ.baseChange (le_test χ φ) = cycChar _ φ :=
  Char.ext fun g =>
    ((mem_test χ φ (Subgroup.inclusion (GK_antitone (le_test χ φ)) g)).mp g.prop).symm

lemma match_test [NeZero m] [CycloAux] : ∃ η, Match (χ.baseChange (le_test χ φ)) η :=
  base_test χ φ ▸ (exists_cycChar _ φ).imp fun _ h => h.1

lemma fresh [CycloAux] (M : IntermediateField ℚ ℂ) [NumberField M] :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
      (∃ η, Match (χ.baseChange h) η) ∧
      ∀ g : GK K, ∃ δ ∈ GKrel K M, g * δ ∈ GKrel K L ∧ χ (g * δ) = χ g := by
  have hi := (eventually_inertia_le χ.H).and (eventually_inertia_le M)
  obtain ⟨n,hn⟩ := ((eventually_cofinite.mp hi).image Subtype.val).bddAbove
  obtain ⟨p,hp,hpn,hd⟩ := Nat.exists_prime_gt_modEq_one n χ.orderOf_pos.ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ,hφ⟩ := rich_root p
  refine ⟨_, inferInstance, le_test χ φ, match_test χ φ, fun g => ?_⟩
  have hil := of_not_not (fun h => hpn.not_ge (hn ⟨⟨p,hp⟩,h,rfl⟩))
  let ι : qbar →+* Qpbar p := Classical.arbitrary _
  obtain ⟨u,hu⟩ := hφ (χ g) (by
    rw [← Char.pow_apply, orderOf_dvd_iff_pow_eq_one.mp
      ((Nat.modEq_iff_dvd' hp.one_lt.le).mp hd.symm), Char.one_apply])
  obtain ⟨s,hs,he⟩ := modCyc_inertia_prime_surjective ι ((modCyc p g)⁻¹ * u)
  have hr := (mem_localGal χ.H ι).mp (hil.1 ι hs)
  let δ : GK K := ⟨_,GK_antitone χ.le_H hr⟩
  have hd' : χ δ = 1 := χ.GKrel_H.le (show δ ∈ GKrel K χ.H from hr)
  have hdg : χ (g * δ) = χ g := by rw [map_mul,hd',mul_one]
  refine ⟨δ,(mem_localGal M ι).mp (hil.2 ι hs),(mem_test χ φ (g * δ)).mpr ?_,hdg⟩
  rw [hdg,cycChar_apply,Subgroup.coe_mul,map_mul,show modCyc p δ = _ from he,
    mul_inv_cancel_left,hu]

end OAI.NumberTheory.Transcendence.Arith.CFT.Descent
