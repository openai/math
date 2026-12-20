/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.StartTrail
public import OAI.NumberTheory.RankCircuits.Mac.Ignition
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

/-- `f` cooler (colder clocks) than `g` by at least `a`, componentwise.
No internality needed. -/
inductive Cooler (a : ℝˢ) : Fuel → Fuel → Prop where
| one {r t t'} : t+a ≤ t' → Cooler a (.one r t) (.one r t')
| pair {r t t' s u u'} : t+a ≤ t' → u+a ≤ u' →
    Cooler a (.pair r t s u) (.pair r t' s u')

@[internal] def deep (f : Fuel) : Fuel :=
  ★[c:=clockCap](f.map id (fun _ _ => -c))

@[simp] theorem deep_one (r t) : deep (.one r t) = .one r (-clockCap) := by
  standardize; rfl

@[simp] theorem deep_pair (r t s u) :
    deep (.pair r t s u) = .pair r (-clockCap) s (-clockCap) := by
  standardize; rfl

variable {f g : Fuel} {a : ℝˢ}

@[simp] theorem deep_shift (f u) : deep (f.shift u) = deep f := by
  cases f using Fuel.cases <;> simp

theorem deep_ok (b : f.OK) : (deep f).OK := by
  have m : |-clockCap| ≤ clockCap := by trop
  cases f using Fuel.cases <;> simp only [Fuel.ok_one,Fuel.ok_pair,deep_one,deep_pair] at *
  · exact m
  exact ⟨b.1,m,m⟩

@[simp] theorem deep_fresh (p : Permit) (f) : p.Fresh (deep f) ↔ p.Fresh f := by
  cases f using Fuel.cases <;> simp

@[simp] theorem deep_base (E f) : (deep f).base E = f.base E := by
  cases f using Fuel.cases <;> simp [Fuel.base]


theorem deep_cooler (b : Warm f) {u} (h : |u| ≤ offsetMax) :
    Cooler W (deep f) (f.shift u) := by
  cases f using Fuel.cases
  · rw [Warm,band_one _ _ _ (by trop)] at b
    rw [deep_one,Fuel.shift_one]; exact .one (by trop)
  rw [Warm,band_pair _ _ _ _ _ (by trop)] at b
  rw [deep_pair,Fuel.shift_pair]; exact .pair (by trop) (by trop)

theorem cold_tiny {x : ℝˢ} (p : U ≤ x) : cold x ≺ₐ[ρ W] 1 := by
  have inv : hexp (-x) = (hexp x)⁻¹ := by standardize; exact Real.exp_neg _
  unfold cold
  xrtrop [bigExp (x:=x) (by trop) (by trop)]

theorem cold_short {x : ℝˢ} (p : 0 ≤ x) (q : x ≤ 1) : cold (-x) ≤ 1 + 2*ρ x := by
  have k : 0 ≤ hexp x ∧ hexp x ≤ 1 + 2*x := by
    standardize with p q
    xtrop [Real.exp_pos x, Real.abs_exp_sub_one_le (show |x| ≤ 1 by cash)]
  rw [cold,neg_neg]
  xrtrop

namespace Cooler

variable (h : Cooler a f g)
include h

theorem freeze : deep f = deep g := by cases h <;> simp

theorem base (E) : f.base E = g.base E := by cases h <;> simp [Fuel.base]

theorem shift (u) : Cooler a (f.shift u) (g.shift u) := by
  cases h <;> simp only [Fuel.shift_one,Fuel.shift_pair] <;> constructor <;> cash

variable {A : Arena topS} {E : EC.Env} {V : A.Obj} (D : Instrument E V)


theorem pen : D.penalty f = D.penalty g := by cases h <;> simp [D.penalty_one,D.penalty_pair]


theorem rate (ha : -1 ≤ a) (gok : g.OK) (X)
    (tim : ∀ r t, f.Has r t → D.Timed r t X) :
    D.rate g X ≤ cold a * D.rate f X + ρ (1 / Q 600000) := by
  have single (r) {s t : ℝˢ} (d : s+a ≤ t) (c : |t| ≤ clockCap) (has : f.Has r s) :
      D.dense (j E r t) X ≤ cold a * D.dense (j E r s) X + ρ (1 / Q 600000)/2 := by
    have z : 0 < hexp (s-t) ∧ hexp (s-t) ≤ hexp (-a) ∧ hexp (-a) ≤ 3 := by
      standardize with d ha
      exact ⟨Real.exp_pos _,Real.exp_le_exp.mpr (by cash),
        (Real.exp_le_exp.mpr (show -a ≤ 1 by cash)).trans
          (Real.exp_one_lt_d9.le.trans (by norm_num))⟩
    xrtrop [(tim r s has).heat c (by trop)] unfold [cold]
  cases h with
  | one d =>
    simp only [Fuel.ok_one,D.rate_one] at *
    apply (single _ d gok (by simp)).trans; xrtrop
  | @pair r _ _ s _ _ d e =>
    simp only [Fuel.ok_pair,D.rate_pair,Loss.add_apply,mul_add] at *
    cash [single r d gok.2.1 (by simp),single s e gok.2.2 (by simp)]

end Cooler
end OAI.NumberTheory.RankCircuits.Dynamo
