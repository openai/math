module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.TamePeriodPair
public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameExtraction
import OAI.NumberTheory.Transcendence.Groups.Structure.SSDiagonal

/-!
# Applying the digit estimate to residual inertia

Fixing a level, we choose an inertia element
with primitive value of the fundamental character and with image
of order prime to p, then use interpolation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Tame

open Matrix Groups Arith.Local

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G : Model n}
variable {p : Nat.Primes} {m b L : ℕ}

section
variable (ρ : inertia p →* GL n (kbar p))
variable (hm : ¬ p.val ∣ m)
variable (power : ∀ g, ∃ a : ℕ, ((ρ g)⁻¹ ^ m) ^ (p.val ^ a) = 1)
include hm power

private theorem primitive :
    ∃ g : inertia p, IsPrimitiveRoot (fundamental p m g) m ∧ (ρ g)⁻¹ ^ m = 1 := by
  obtain ⟨g, hg⟩ := fundamental_primitive hm
  obtain ⟨a, ha⟩ := power g
  refine ⟨g ^ (p.val ^ a), ?_, by rw [map_pow, ← inv_pow, pow_right_comm, ha]⟩
  rw [map_pow]
  exact hg.pow_of_coprime _ ((p.prop.coprime_iff_not_dvd.mpr hm).pow_left _)

variable (hb : p.val ^ b = m + 1) {w : n → ℤ}
variable (base : HasPair L (fun g => (ρ g)⁻¹) w)
include hb base

private theorem kernel_pow (g : inertia p) (h : fundamental p m g = 1) :
    ∃ a : ℕ, ρ g ^ p.val ^ a = 1 := by
  obtain ⟨a, ha⟩ := power g
  have d := base.digits hm hb power (g ^ p.val ^ a)
    (by rw [map_pow, ← inv_pow, pow_right_comm, ha])
  rw [map_pow, h, one_pow, map_pow] at d
  exact ⟨a, inv_eq_one.mp d.eq_one⟩

private theorem gen (g : inertia p) (hg : IsPrimitiveRoot (fundamental p m g) m) :
    ∀ x ∈ ρ.range, ∃ a : ℕ, ∃ y ∈ ρ.range,
      x = ((ρ g)⁻¹) ^ a * y ∧ ∃ k : ℕ, y ^ p.val ^ k = 1 := by
  rintro _ ⟨h, rfl⟩
  have : NeZero m := ⟨fun e => hm (e ▸ dvd_zero _)⟩
  obtain ⟨a, _, ha⟩ := hg.eq_pow_of_mem_rootsOfUnity
    (show ((fundamental p m h)⁻¹) ^ m = 1 by rw [inv_pow, fundamental_pow, inv_one])
  exact ⟨a, ρ (g ^ a * h), ⟨_, rfl⟩, by rw [inv_pow, map_mul, map_pow, inv_mul_cancel_left],
    kernel_pow ρ hm power hb base _ (by rw [map_mul, map_pow, ha, inv_mul_cancel])⟩

end

variable {K : IntermediateField ℚ ℂ}

def inertiaGK {ι : qbar →+* Qpbar p} (hu : inertia p ≤ localGal K ι) :
    inertia p →* GK K :=
  (resK K ι).comp (Subgroup.inclusion hu)

def inertiaRep (ρ : GK K →* GL n ZHat) {ι : qbar →+* Qpbar p}
    (hu : inertia p ≤ localGal K ι) :
    inertia p →* GL n (kbar p) :=
  (redRep ρ p).comp (inertiaGK hu)

variable {ρ : GK K →* GL n ZHat} {ι : qbar →+* Qpbar p}

theorem inertiaRep_range (hu : inertia p ≤ localGal K ι) :
    (inertiaRep ρ hu).range = localRedInertia ρ p ι := by
  ext T
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨inertiaGK hu g, (mem_inertiaAt p ι).mpr ⟨Subgroup.inclusion hu g, g.prop, rfl⟩, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨g, hg, rfl⟩ := (mem_inertiaAt p ι).mp hσ
    exact ⟨⟨g, hg⟩, rfl⟩

variable {α : inertia p →* GL n ℤ_[p]}

theorem inertia_inv_mem (mem : ∀ g, α g ∈ G.pts ℤ_[p]) (g : inertia p) :
    ((red p).comp α g)⁻¹ ∈ G.pts (kbar p) := by
  rw [← map_inv]
  exact G.map_mem _ (mem _)

theorem inertia_inv_fixed (α : inertia p →* GL n ℤ_[p]) (g : inertia p) :
    GeneralLinearGroup.map (frobenius _ p.val) ((red p).comp α g)⁻¹ =
      ((red p).comp α g)⁻¹ := by
  rw [← map_inv, red, MonoidHom.comp_apply,
    ← MonoidHom.comp_apply (GeneralLinearGroup.map (frobenius _ p.val)),
    ← GeneralLinearGroup.map_comp,
    Zp_charP_unique p ((frobenius _ p.val).comp (Zp_kbar p)) (Zp_kbar p)]

theorem Test.Valid.pow_eq_one {k l : Type} [Field k] [Fintype l] [DecidableEq l]
    {d} {r : Test n l d k} {w : l → ℤ} {μ : Cochar n k} (hv : r.Valid w G μ)
    {x} (hx : x ∈ G.pts k) {a : ℕ} (e : x ^ a = 1) : hv.gl hx ^ a = 1 :=
  Units.ext (by rw [← hv.pow hx, e, hv.one]; rfl)

theorem below_of_periods
    {s : Signature} {r : s.Family n (kbar p)} {μ : Cochar n (kbar p)}
    (mem : ∀ g, α g ∈ G.pts ℤ_[p])
    (sep : s.Separates r G μ)
    {d : ℕ}
    (hd : 1 ≤ d)
    (heq : ∀ f ∈ G.eqns, f.totalDegree ≤ d)
    (hdeg : ∀ i, s.degree i ≤ d)
    (large : 2 * (d * L) + 1 < p.val)
    (base : HasPair L (fun g => ((red p).comp α g)⁻¹) μ.1)
    (tests : ∀ i, HasPair L (fun g => (sep.valid i).gl (inertia_inv_mem mem g)) (s.weights i)) :
    ∃ ν, Below G p (tameLevel n) ((red p).comp α).range μ ν := by
  let m := p.val ^ tameLevel n - 1
  have hb : p.val ^ tameLevel n = m + 1 := (Nat.sub_add_cancel
    (Nat.one_le_pow _ _ p.prop.pos)).symm

  have hm : ¬ p.val ∣ m := fun h =>
    p.prop.not_dvd_one ((Nat.dvd_add_right h).mp (by
      rw [← hb]
      exact dvd_pow_self _ (Nat.factorial_pos _).ne'))
  have power (g) : ∃ a : ℕ, (((red p).comp α g)⁻¹ ^ m) ^ (p.val ^ a) = 1 :=
    (isUnip_iff_pow p.val).mp
      (isUnip_pow_of_fixed p.val (inertia_inv_fixed α g))
  obtain ⟨g, hg, hpow⟩ := primitive _ hm power
  have ok : RangeOK p.val m (fundamental p m g) (d * L) := by
    refine ⟨hg, Nat.pos_of_ne_zero (fun e => hm (e ▸ dvd_zero _)), ?_, by omega⟩
    intro x y eq
    change x ^ p.val = y ^ p.val at eq
    apply Units.ext
    apply (frobenius (kbar p) p.val).injective
    rw [frobenius_def, frobenius_def, ← Units.val_pow_eq_pow_val, eq, Units.val_pow_eq_pow_val]
  refine extract sep ok hb (Nat.le_mul_of_pos_left _ hd)
    (fun f hf => Nat.mul_le_mul_right _ (heq f hf))
    (fun i => Nat.mul_le_mul_right _ (hdeg i))
    (inertia_inv_mem mem g) (inertia_inv_fixed α g)
    (base.digits hm hb power g hpow) ?_ ⟨g⁻¹, map_inv ..⟩
    (gen _ hm power hb base g hg)
  intro i
  exact (tests i).digits hm hb (fun h => by
    obtain ⟨a, ha⟩ := power h
    exact ⟨a, by rw [← pow_mul]; exact (sep.valid i).pow_eq_one _ (by rwa [pow_mul])⟩) g
    ((sep.valid i).pow_eq_one _ hpow)

end OAI.NumberTheory.Transcendence.MumfordTate.J.Tame
