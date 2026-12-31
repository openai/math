module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request
public import Mathlib.Data.Finsupp.Order

/-!
# Offset geometry

Write chart nodes at fixed horizontal positions using offsets in a chart
of initially very large width D. A nonnegative vector of offsets at
rational primes means the indicated digit arms have been removed.

At every address we start with a share of D. The positions x set the
offsets (share minus x) at those addresses. The spare address uses
a hidden prime. A hub uses only the offset of its address (if any),
so as D tends to infinity it has width tending to infinity as well;
using a hub lets us work with arbitrarily large fixed test profiles.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request

open Filter

variable {K P : GField} (r : Request K P)

local notation "Digits" => Nat.Primes →₀ ℝ

theorem spare_exists : ∃ p, p ∉ r.coords ∧ p ∉ r.primes := by
  obtain ⟨p, hp⟩ := Infinite.exists_notMem_finset (r.coords ∪ r.primes)
  exact ⟨p, not_or.mp (mt Finset.mem_union.mpr hp)⟩

/-- Rational prime associated to an address. -/
def offsetPlace (a : r.A) : Nat.Primes :=
  a.elim r.spare_exists.choose Subtype.val

theorem offsetPlace_inj : Function.Injective r.offsetPlace := by
  have hs : r.offsetPlace none ∉ r.coords := r.spare_exists.choose_spec.1
  intro a b he
  cases a <;> cases b
  · rfl
  · rename_i b; exact (hs (he.symm ▸ b.prop)).elim
  · rename_i a; exact (hs (he ▸ a.prop)).elim
  · exact congrArg _ (Subtype.ext he)

theorem addr_iff_offsetPlace (v : r.V) (a : r.A) :
    r.world.addr v = some a ↔ v.val.p = r.offsetPlace a := by
  have hv := (r.mem_places _).mp v.prop
  change r.addr _ = _ ↔ _
  unfold addr
  split
  · constructor
    · intro h; cases Option.some.inj h; rfl
    · intro h; exact congrArg some (r.offsetPlace_inj h)
  · rename_i hv'
    constructor
    · simp
    · intro h
      cases a with
      | none =>
        have hs : r.offsetPlace none ∉ r.primes := r.spare_exists.choose_spec.2
        exact (hs (h ▸ hv)).elim
      | some a => exact (hv' (h.symm ▸ a.prop)).elim

/-- Width made available for each address. -/
def share (D : ℝ) : ℝ := D / Fintype.card r.A

/-- Convenience for invalid widths. -/
def clipped (x : r.A → ℝ) : r.A → ℝ := if 0 ≤ width x then x else 0

def node (D : ℝ) (x : r.A → ℝ) : Digits :=
  ∑ a, Finsupp.single (r.offsetPlace a) (r.share D - r.clipped x a)

def spur (D : ℝ) (v : r.V) (s : ℝ) : Digits :=
  (r.world.addr v).elim 0 (fun _ => Finsupp.single v.val.p (r.share D - s))

variable {r} {D : ℝ} {x y z : r.A → ℝ} {v : r.V}

theorem clipped_width (x : r.A → ℝ) : width (r.clipped x) = max (width x) 0 := by
  unfold clipped
  split
  · exact (max_eq_left ‹_›).symm
  · rename_i h
    rw [max_eq_right (le_of_not_ge h)]
    simp [width]

theorem node_at (a : r.A) :
    r.node D x (r.offsetPlace a) = r.share D - r.clipped x a := by
  classical
  simp only [node, Finsupp.finsetSum_apply, Finsupp.single_apply, r.offsetPlace_inj.eq_iff]
  rw [Finset.sum_ite_eq' _ a, ite_eq_left (Finset.mem_univ _)]

theorem node_here (hx : 0 ≤ width x) (a : r.A) :
    r.node D x (r.offsetPlace a) = r.share D - x a := by
  simp [node_at, clipped, hx]

theorem node_extra {p} (hp : p ∉ Set.range r.offsetPlace) :
    r.node D x p = 0 := by
  have hp' : ∀ a, r.offsetPlace a ≠ p := fun a h => hp ⟨a,h⟩
  simp only [node, Finsupp.finsetSum_apply, Finsupp.single_apply,
    hp', ↓reduceIte, Finset.sum_const_zero]

theorem node_anti (hxy : x ≤ y) (hx : 0 ≤ width x) :
    r.node D y ≤ r.node D x := by
  have hy := hx.trans (Finset.sum_le_sum (fun i _ => hxy i))
  intro p
  by_cases hp : p ∈ Set.range r.offsetPlace
  · obtain ⟨a, rfl⟩ := hp
    rw [node_here hy, node_here hx]
    exact sub_le_sub_left (hxy a) _
  · rw [node_extra hp, node_extra hp]

theorem node_inf_sup (h : 0 ≤ width (x ⊓ y)) :
    r.node D (x ⊓ y) = r.node D x ⊔ r.node D y ∧
    r.node D (x ⊔ y) = r.node D x ⊓ r.node D y := by
  have hm : Monotone (width (A := r.A)) := fun _ _ h => Finset.sum_le_sum fun i _ => h i
  have hx := h.trans (hm inf_le_left)
  have hy := h.trans (hm inf_le_right)
  have hz : 0 ≤ width (x ⊔ y) := hx.trans (hm le_sup_left)
  constructor
  · ext p
    by_cases hp : p ∈ Set.range r.offsetPlace
    · obtain ⟨a, rfl⟩ := hp
      rw [Finsupp.sup_apply, node_here h, node_here hx, node_here hy,
        Pi.inf_apply, sub_inf]
    · simp [node_extra hp]
  · ext p
    by_cases hp : p ∈ Set.range r.offsetPlace
    · obtain ⟨a, rfl⟩ := hp
      rw [Finsupp.inf_apply, node_here hz, node_here hx, node_here hy,
        Pi.sup_apply, sub_sup]
    · simp [node_extra hp]

variable {s t : ℝ}

theorem spur_none (h : r.world.addr v = none) :
    r.spur D v s = 0 := by simp [spur, h]

theorem spur_some {a} (ha : r.world.addr v = some a) :
    r.spur D v s = Finsupp.single v.val.p (r.share D - s) := by simp [spur, ha]

theorem spur_off {p} (hp : p ≠ v.val.p) :
    r.spur D v s p = 0 := by
  unfold spur
  cases r.world.addr v <;> simp [hp]

theorem spur_anti (h : s ≤ t) :
    r.spur D v t ≤ r.spur D v s := by
  cases h0 : r.world.addr v with
  | none => rw [spur_none h0, spur_none h0]
  | some a =>
    rw [spur_some h0, spur_some h0]
    intro p
    simp only [Finsupp.single_apply]
    split
    · exact sub_le_sub_left h _
    · exact le_rfl

theorem node_spur (hx : 0 ≤ width x) (hs : s = r.world.hub v x) :
    r.node D x v.val.p = r.spur D v s v.val.p := by
  cases h : r.world.addr v with
  | none =>
    have hp : v.val.p ∉ Set.range r.offsetPlace := by
      rintro ⟨a, ha⟩
      rw [(r.addr_iff_offsetPlace v a).mpr ha.symm] at h
      contradiction
    rw [node_extra hp, spur_none h]
    rfl
  | some a =>
    rw [spur_some h, Finsupp.single_eq_same, (r.addr_iff_offsetPlace ..).mp h, node_here hx,
      hs, World.hub, h]
    rfl

theorem spur_le_node (hx : 0 ≤ width x) (hs : r.world.hub v x ≤ s)
    (hn : 0 ≤ r.node D x) :
    r.spur D v s ≤ r.node D x := by
  refine (spur_anti hs).trans ?_
  intro p
  by_cases hp : p = v.val.p
  · subst p; exact (node_spur hx rfl).ge
  · rw [spur_off hp]
    exact hn p

theorem node_sub {a} (ha : r.world.addr v = some a)
    (hx : 0 ≤ width x) (hy : 0 ≤ width y)
    (h : ∀ i, i ≠ a → x i = y i) :
    r.node D y - r.node D x = Finsupp.single v.val.p (x a - y a) := by
  rw [(r.addr_iff_offsetPlace ..).mp ha]
  ext p
  rw [Finsupp.sub_apply, Finsupp.single_apply]
  by_cases hp : p ∈ Set.range r.offsetPlace
  · obtain ⟨b, rfl⟩ := hp
    simp only [node_here hy, node_here hx, r.offsetPlace_inj.eq_iff]
    split
    · rename_i he
      rw [he]
      ring
    · rename_i he
      rw [h b (Ne.symm he), sub_self]
  · rw [node_extra hp, node_extra hp, sub_self, ite_eq_right (fun e => hp ⟨a,e⟩)]

theorem share_pos (r : Request K P) : 0 < (Fintype.card r.A : ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

theorem share_growth (r : Request K P) : Tendsto r.share atTop atTop :=
  tendsto_id.atTop_div_const r.share_pos

theorem spur_nonneg (v : r.V) (s : ℝ) : ∀ᶠ D in atTop, 0 ≤ r.spur D v s := by
  filter_upwards [r.share_growth.eventually (eventually_ge_atTop s)] with D h
  cases h0 : r.world.addr v with
  | none => rw [spur_none h0]
  | some a =>
    rw [spur_some h0]
    intro p
    rw [Finsupp.single_apply]
    split
    · exact sub_nonneg.mpr h
    · exact le_rfl

theorem node_nonneg (x : r.A → ℝ) : ∀ᶠ D in atTop, 0 ≤ r.node D x := by
  have : ∀ᶠ D in atTop, ∀ a, r.clipped x a ≤ r.share D :=
    eventually_all.mpr fun _ => r.share_growth.eventually (eventually_ge_atTop _)
  filter_upwards [this] with D h
  intro p
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hp : p ∈ Set.range r.offsetPlace
  · obtain ⟨a, rfl⟩ := hp
    exact (node_at a).symm ▸ (sub_nonneg.mpr (h a))
  · exact (node_extra hp).ge

/-- If the place has an address, then after removing that share
the remaining width still tends to infinity. -/
theorem share_rest {a} (ha : r.world.addr v = some a) :
    Tendsto (fun D => D - r.share D) atTop atTop := by
  have hc : 1 < (Fintype.card r.A : ℝ) := by
    change r.addr _ = some a at ha
    unfold addr at ha
    split at ha
    · rename_i he
      have hn : Nonempty r.coords := ⟨⟨_,he⟩⟩
      rw [← Nat.cast_one (R := ℝ), Nat.cast_lt, Fintype.card_option]
      exact Nat.succ_lt_succ Fintype.card_pos
    · contradiction
  have hk : 0 < 1 - (Fintype.card r.A : ℝ)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ hc)
  simpa [mul_sub, share, div_eq_mul_inv] using tendsto_id.atTop_mul_const hk

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request
