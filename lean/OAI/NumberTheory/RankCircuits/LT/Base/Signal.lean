module
public import OAI.NumberTheory.RankCircuits.LT.Base.Dispatch

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
variable {p : Nat.Primes}

structure Good (K : Type) [Field K] [NumberField K] (p : Nat.Primes) : Prop where
  large : Module.finrank ℚ K < p.val
  fixed : ∀ g ∈ inertia p, ∀ a : Emb K, loc p g • a = a

abbrev B.diagU (r : Row) : Kˣ →* (B K r)ˣ := Units.map (B.diag r).toMonoidHom
abbrev B.mapU (r : Row) (f : K →+* L) : (B K r)ˣ →* (B L r)ˣ :=
  Units.map (B.map r f).toMonoidHom

abbrev Ade.diagU : Kˣ →* (Ade K)ˣ := Units.map Ade.diag.toMonoidHom
abbrev Ade.getU (r : Row) : (Ade K)ˣ →* (B K r)ˣ := Units.map (Ade.get r).toMonoidHom
abbrev Ade.postU (r : Row) : (B K r)ˣ →* (Ade K)ˣ := Units.map (Ade.post r)
abbrev Ade.mapU (f : K →+* L) : (Ade K)ˣ →* (Ade L)ˣ := Units.map (Ade.map f).toMonoidHom

abbrev Place.readU (v : Place K) := Units.map v.read.toMonoidHom
abbrev Place.postU (v : Place K) := Units.map v.post

namespace Spot

abbrev diagU (v : Spot K r) := Units.map v.diag.toMonoidHom
abbrev readU (v : Spot K r) := Units.map v.read.toMonoidHom
abbrev postU (v : Spot K r) := Units.map v.post
abbrev mapU {v : Spot K r} {w : Spot L r} (f : K →+* L) (h : w.under f = v) :=
  Units.map (map f h).toMonoidHom

@[expose] def mass (v : Spot K r) (x : v.F) : ℝ := ‖x‖ ^ v.deg

variable (v : Spot K (some p))

@[expose] def size : ℕ := p.val ^ v.deg

def pi : v.Fˣ := Units.mk0 p.val (Nat.cast_ne_zero.mpr p.prop.ne_zero)

@[simp] lemma coe_pi : (v.pi : v.F) = p.val := by rfl

@[expose] def P : (Ade K)ˣ := v.place.postU v.pi

end Spot

@[expose] def B.mass (x : B K r) : ℝ :=
  ∏ a : Emb K, ‖x a‖

@[expose] def Ade.mass (x : (Ade K)ˣ) : ℝ :=
  ∏ᶠ r : Row, (x.val r).mass

@[expose] def Ade.dial (K : Type) [Field K] [NumberField K] (t : ℝ) : (Ade K)ˣ :=
  Ade.postU none (Units.map (algebraMap ℝ (B K none)).toMonoidHom
    (Units.mk0 (Real.exp t) (Real.exp_ne_zero _)))

/-- Flight is always cyclic of prime degree. -/
structure Flight (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] where
  d : ℕ
  prime : d.Prime
  i : F →+* E
  σ : E ≃+* E
  order : orderOf σ = d
  fixed : ∀ x, σ x = x ↔ ∃ y, i y = x

namespace Flight

variable (t : Flight K L)
abbrev job : L →+* L := t.σ.toRingHom

/-- There is a moved spot above. In this case they will be permuted freely. -/
@[expose] def Split (v : Spot K r) : Prop :=
  ∃ w : Spot L r, w.under t.i = v ∧ w.under t.job ≠ w

@[expose] def stretch (v : Spot K r) : ℕ := if t.Split v then 1 else t.d

end Flight
