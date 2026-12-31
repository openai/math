module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Shipment
public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Balance
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.StampCost
import Mathlib.Tactic.FieldSimp

/-!
# The ordinary kernel already pays
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Mirror

variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LengthComplete (C i)]
variable {sites : I → Type}


open Filter
open scoped Topology Ac

namespace Shipment

variable {S : Type*} {U : UFrame I} {g : I → Gear} {B : ∀ i, (g i).N} {c : Capsule C sites}
variable (m : Shipment g B c) (s : Store sites S)

def ker (K : ∀ i, Sb (gen _ (c.bundle i))) : Plate g B :=
  fun i => (m.label i).red (K i)

/-- Ordinary epoch's kernel meets volume and captures poses in its own FG. -/
structure Peak (U : UFrame I) (c : Capsule C sites) (s : Store sites S)
    (K : ∀ i, Sb (gen _ (c.bundle i))) (r : ℝ) : Prop where
  vol : Tendsto (fun i => rk (K i) / c.unit i) U.f (𝓝 r)
  catches : ∀ (n : ℕ), ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in U.f, ∀ x ∈ s.tier i n, gap (c.cut i x) (K i) ≤ ε * c.mass i

variable {K : ∀ i, Sb (gen _ (c.bundle i))} {r : ℝ}

theorem pays_ker (h : Peak U c s K r)
    {a : S → ℝ} (ha : (m.crate s U).Room a) :
    (m.crate s U).Pays a (m.ker K) := by
  obtain ⟨_,t,ht,ha⟩ := ha
  apply Crate.Pays.anti _ ha
  intro n ε he
  have ht0 := ht.1
  have htp : 0 < t + 1 := by linarith
  filter_upwards [h.catches n _ (div_pos he htp), ht.2] with i hi hiw x hx
  have hw := s.width_pos i
  have hr := (m.label i).pos
  change s.width i * t ≤ _ at hiw
  apply le_trans ((m.label i).pressure (K i) (c.cut i x) (s.width i * t))
  rw [min_eq_left hiw, max_eq_left (mul_nonneg hw.le ht0)]
  calc
    _ ≤ s.width i * (t+1) * ((m.label i).factor * (ε / (t+1) * c.mass i)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hw.le)
        (mul_le_mul_of_nonneg_left (hi x hx) hr.le)
        (mul_nonneg hr.le (gap_nonneg ..)) (mul_pos hw htp).le
    _ = ε * (s.width i * ((m.label i).factor * c.mass i)) := by
      rw [div_eq_mul_inv]
      linear_combination s.width i * (m.label i).factor * ε * c.mass i *
        (mul_inv_cancel₀ htp.ne')

theorem cost_shift_ker (h : Peak U c s K r)
    {t} (ht : (m.crate s U).Deep t) :
    Tendsto ((m.crate s U).cost (m.ker K ⊔ (m.crate s U).slice t)) U.f (𝓝 (t*r)) := by
  apply (h.vol.const_mul t).congr'
  filter_upwards [ht.2] with i hi
  change s.width i * t ≤ _ at hi
  have hw := s.width_pos i
  have hr := (m.label i).pos
  change t * (rk (K i) / c.unit i) =
    gap ⊤ ((m.label i).red (K i) ⊔ Depths.D (s.width i * t) _) /
    (s.width i * ((m.label i).factor * c.unit i))
  rw [Stamp.cost_seed, min_eq_left hi, max_eq_left (mul_nonneg hw.le ht.1)]
  field_simp

/-- Validity on tiers suffices even if some omitted poses lack a uniform bound. -/
def Legit (U : UFrame I) (c : Capsule C sites) (s : Store sites S) :=
  (∀ i, Monotone (s.tier i)) ∧
  (∃ C, ∀ᶠ i in U.f, c.mass i ≤ C * c.unit i) ∧
  ∀ n, ∃ C, ∀ᶠ i in U.f, ∀ x ∈ s.tier i n, rk (c.cut i x) ≤ C * c.mass i

lemma legit (hc : c.Valid U) (ho : ∀ i, Monotone (s.tier i)) : Legit U c s := by
  obtain ⟨A,h⟩ := hc.cut_le
  exact ⟨ho, hc.mass_le, fun _ => ⟨A,h.mono fun _ hi x _ => hi x⟩⟩

lemma healthy [U.CI] (hc : Legit U c s) (h : Peak U c s K r) :
    (m.crate s U).Healthy where
  ci := inferInstance
  ordered := hc.1
  mass := by
    obtain ⟨k,hk⟩ := hc.2.1
    refine ⟨k,?_⟩
    filter_upwards [hk] with i hi
    change _ ≤ k * ((m.label i).factor * c.unit i)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hi (m.label i).pos.le
  bound := by
    intro n
    obtain ⟨k,hk⟩ := hc.2.2 n
    refine ⟨k,?_⟩
    filter_upwards [hk] with i hi x hx
    refine ⟨(m.label i).flat (c.cut i x),?_⟩
    apply le_trans ((m.label i).len_quot (c.cut i x)).le
    change _ ≤ _ * k * ((m.label i).factor * c.mass i)
    rw [mul_assoc _ k, mul_left_comm k]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hi x hx) (m.label i).pos.le) (g i).c.pos.le
  solvent := by
    intro t ht
    refine ⟨_, (m.pays_ker s h (Crate.deep_room ht)).sup ((m.crate s U).pays_slice t),
      t*r+1, ?_⟩
    filter_upwards [(m.cost_shift_ker s h ht).eventually
      (ge_mem_nhds (lt_add_one _))] with i hi
    exact (div_le_iff₀ ((m.crate s U).cash_pos i)).mp hi

theorem special [U.CI] (hc : Legit U c s) (h : Peak U c s K r)
    (rich : ∀ t, (m.crate s U).Deep t →
      t*r ≤ (m.crate s U).value (fun _ => t)) :
    (m.crate s U).Special (m.ker K) r :=
  Crate.special_of_currency (m.healthy s hc h) _ _
    (fun ht => m.pays_ker s h (Crate.deep_room ht)) (m.cost_shift_ker s h) (fun {t} => rich t)

end Shipment
end OAI.NumberTheory.Langlands.LatticeModifications.Epic
