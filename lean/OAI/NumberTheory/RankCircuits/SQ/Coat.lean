/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Geometry
public import OAI.NumberTheory.RankCircuits.Square.STA.Paint

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

variable {z : Station}

namespace Fixture
variable (a : Fixture z)

/-- Default swatch at raw station, for comparisons across SQ setups.
Use ratio at the three distinguished primes. -/
def base : Swatch where
  atP p := if p = a.p₀ ∨ p = a.p₁ ∨ p = a.p₂ then .ratio
    else if p ≠ z.q ∧ z.k.Ram p then .sep else .canon

theorem base_at (p) : a.base p =
    if p = a.p₀ ∨ p = a.p₁ ∨ p = a.p₂ then Mode.ratio
    else if p ≠ z.q ∧ z.k.Ram p then Mode.sep else Mode.canon := rfl

theorem base₀ : a.base a.p₀ = .ratio := by simp [a.base_at]
theorem base₁ : a.base a.p₁ = .ratio := by simp [a.base_at]
theorem base₂ : a.base a.p₂ = .ratio := by simp [a.base_at]

theorem base_q : a.base z.q = .canon := by
  simp [a.base_at,a.ne₀.symm,a.ne₁.symm,a.ne₂.symm]

theorem base_big {p : HPrime} (hp : ¬ p.num ≼ 1) : a.base p = .canon := by
  have n (q : HPrime) (h : q.num ≼ 1) : p ≠ q := by rintro rfl; exact hp h
  have nr : ¬ z.k.Ram p := fun h => hp (a.ram p h)
  simp [a.base_at,n _ a.num₀,n _ a.num₁,n _ a.num₂,nr]

theorem worn_base : z.Worn a.base := by
  intro p _
  rw [a.base_at]
  split
  · exact z.valid_ratio
  split
  · exact z.valid_sep
  · exact z.valid_canon


theorem under_base (s) : z.Under s .canon a.base := by
  intro p hp
  rw [a.base_at]
  split
  · exact ((z.under_sep s).trans (z.under_ratio s)) p hp
  split
  · exact z.under_sep s p hp
  · exact z.under_refl s .canon p hp

end Fixture

namespace Setup
variable (k : Setup z)

/-- Readiness of a swatch for the correction rules. -/
structure Ready (M : Swatch) : Prop where
  worn : z.Worn M
  canon {p : HPrime} : k.Remote p → M p = .canon

theorem ready_canon : k.Ready .canon := ⟨z.worn_canon, fun _ => rfl⟩

theorem ready_base : k.Ready k.base :=
  ⟨k.worn_base, fun h => k.base_big h.not_small⟩

theorem Ready.twist {k : Setup z} {M : Swatch} (h : k.Ready M)
    {p : HPrime} (hp : ¬ k.Remote p) {e} (he : z.d.Mod (z.load e)) :
    k.Ready (M.twist p e) := by
  refine ⟨h.worn.twist p he,?_⟩
  intro q hq
  have ne : q ≠ p := by rintro rfl; exact hp hq
  rw [Swatch.twist_at, ite_eq_right ne, h.canon hq]

theorem near₀ : ¬ k.Remote k.p₀ := fun h => h.not_small k.num₀
theorem near₁ : ¬ k.Remote k.p₁ := fun h => h.not_small k.num₁
theorem near₂ : ¬ k.Remote k.p₂ := fun h => h.not_small k.num₂

/-- Additional expansion at the first distinguished prime. -/
def pad (e : ℕˢ) := k.base.twist k.p₀ (- (e : ℤˢ))

def offset := z.step k.p₀ k.W.v

/-- Default swatch for the corrected bundle. -/
def coat : Swatch := k.pad k.offset

theorem coat_off {p : HPrime} (hp : p ≠ k.p₀) : k.coat p = k.base p := by
  rw [coat,pad,Swatch.twist_at,ite_eq_right hp]

theorem coat₀ : k.coat k.p₀ = Mode.ratio.twist (-(k.offset : ℤˢ)) := by
  rw [coat,pad,Swatch.twist_at_self,k.base₀]

theorem coat₁ : k.coat k.p₁ = .ratio := (k.coat_off k.ne₀₁.symm).trans k.base₁
theorem coat₂ : k.coat k.p₂ = .ratio := (k.coat_off k.ne₀₂.symm).trans k.base₂
theorem coat_q : k.coat z.q = .canon := (k.coat_off k.ne₀.symm).trans k.base_q

theorem coat_big {p : HPrime} (hp : ¬ p.num ≼ 1) : k.coat p = .canon :=
  (k.coat_off (by rintro rfl; exact hp k.num₀)).trans (k.base_big hp)

@[trop_trigger Params.fare] theorem fare_offset :
    z.fare k.p₀ k.offset =ₐ[z.G.v] k.W.v :=
  z.step_approx k.has₀ (by trop)

theorem ready_pad (e : ℕˢ) (he : z.d.Mod (z.fare k.p₀ e)) : k.Ready (k.pad e) :=
  k.ready_base.twist k.near₀ (by unfold Params.load; rw [hintCast_neg]; trop)

theorem ready_coat : k.Ready k.coat := k.ready_pad _ (by trop)


theorem base_under_pad (s e) : z.Under s k.base (k.pad e) := by
  intro p _
  rw [pad,Swatch.twist_at]
  split
  · simpa only [← Mode.twist_add, neg_add_cancel, Mode.twist_zero] using
      z.sub_twist s p ((k.base p).twist (-(e : ℤˢ))) e
  · exact z.sub_refl ..

theorem under_coat (s) : z.Under s .canon k.coat :=
  (k.under_base s).trans (k.base_under_pad s k.offset)

end Setup

end OAI.NumberTheory.RankCircuits.SQ
