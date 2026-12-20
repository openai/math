module

public import OAI.NumberTheory.ShaFiniteness.ActData
public import OAI.NumberTheory.ShaFiniteness.Jets.ArchKit
public import OAI.NumberTheory.ShaFiniteness.Layout

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC NSA Pas

namespace Op

variable {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]

/-- Gates controlled by the spectator value. The choice of gate should
only take standard finitely many values if the action on the register
is needed. -/
@[internal] def control (g : S ⟶ᵢ fixed G) : Op S K G :=
  ★ᵢ[S](Matrix.diagonal (fun i => MonoidAlgebra.single (g i) 1))

end Op

namespace Jets

abbrev HCoord (d : ℕ) (j : ℕˢ) := fixed (Grid d) ×ᵢ HFin j

variable {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]

open Classical in
scoped instance : DecidableEq Pt := inferInstance

@[internal] def twist (d : ℕ) [NeZero d] (j : ℕˢ) (g : Grid d → Gate) :
    Op (HCoord d j) K Gate :=
  Op.control ★(fun c => g c.1)

/-- At spectator grid index `q`, shift by the marker-dependent
coefficient times that same point `q`. -/
def gates (B : Arena E u K) {M : Type} (l : Layout u M) {d : ℕ} (hd : d ∣ u.D)
    (β : M → ℤ) (q : Grid d) : Gate :=
  l.shift (fun m => β m • B.iso.symm (Grid.inc hd q))

namespace ArchKit

variable {B : Arena E u K} (J : ArchKit B)

@[internal] def torOp (d : ℕ) (j : ℕˢ) (t : u.Γ) :
    Op (HCoord d j) K Gate :=
  Op.ofMatrix ★(J.tor d j t)

@[internal] def formalOp (d : ℕ) (j k : ℕˢ) :
    Op (HCoord d j ×ᵢ HFin k) K Gate :=
  Op.ofMatrix ★(J.formal d j k)

/-- Torsion translation test on a port. -/
@[internal] def torTest (d : ℕ) [NeZero d] (j : ℕˢ) (t : u.Γ) (g : Grid d → Gate) :
    Op (HCoord d j) K Gate :=
  twist d j g⁻¹ * J.torOp d j t * twist d j g

/-- Formal test on a port paired with a probe port. -/
@[internal] def formalTest (d : ℕ) [NeZero d] (j k : ℕˢ) (g : Grid d → Gate) :
    Op (HCoord d j ×ᵢ HFin k) K Gate :=
  Op.inflate hpFst (twist d j g⁻¹) * J.formalOp d j k * Op.inflate hpFst (twist d j g)

end ArchKit
end Jets

open Growth

lemma SmallPort.of_std (A : Type) {n : ℕˢ} (hn : 1 ≺ (n : ℝˢ))
    (h : ∃ l : ℕ, Nat.card A = 2^l) : SmallPort (fixed A) n := by
  constructor
  · standardize; exact h
  · refine ⟨1, ?_⟩
    have hle : (std (Nat.card A : ℝ) : ℝˢ) ≤ n := by trop
    standardize with hle
    rw [pow_one]
    exact_mod_cast hle

lemma SmallPort.grid {d : ℕ} [NeZero d] {n : ℕˢ} (hn : 1 ≺ (n : ℝˢ))
    (h : ∃ l : ℕ, d = 2^l) : SmallPort (fixed (Grid d)) n := by
  obtain ⟨l, rfl⟩ := h
  refine of_std _ hn ⟨l*2, ?_⟩
  rw [Nat.card_eq_fintype_card, Grid.card, pow_mul]

namespace Param

variable (u : Param)

lemma dF_dvd : u.dF ∣ u.D := by
  rw [dF_dyadic, D_dyadic, Nat.mul_comm u.t]
  exact pow_dvd_pow _ (Nat.mul_le_mul_right _ (by decide))

lemma lvl_dvd (i : u.Index) : u.lvl i ∣ u.D := by
  cases i
  · exact u.dF_dvd
  · exact dvd_refl _

lemma lvl_dyadic (i : u.Index) : ∃ l : ℕ, u.lvl i = 2^l := by
  cases i
  · exact ⟨_, u.dF_dyadic⟩
  · exact ⟨_, u.D_dyadic⟩

end Param
end OAI.NumberTheory.ShaFiniteness
