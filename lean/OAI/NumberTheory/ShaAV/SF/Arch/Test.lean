module

public import OAI.NumberTheory.ShaFiniteness.Arch.Test
public import OAI.NumberTheory.ShaAV.SF.Jets.ArchKit
public import OAI.NumberTheory.ShaAV.SF.Layout

/-!
# Operators for the archimedean tests

After `ShaFiniteness.Arch.Test`. We work with cleared matrices as in `ArchKitV`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Pas

namespace Jets

abbrev HPadV (dim : ℕ) (j : ℕˢ) := HFin (j ^ (dim+1)) ×ᵢ HFin j

abbrev HCoordV (u : ParamV) (d : ℕ) (j : ℕˢ) :=
  fixed (u.Grid d) ×ᵢ HPadV u.dim j

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]

open Classical in
scoped instance (dim : ℕ) : DecidableEq (Xtor dim) := inferInstance

@[internal] def twistV (u : ParamV) (d : ℕ) [NeZero d] (j : ℕˢ) (g : u.Grid d → Gate) :
    Op (HCoordV u d j) K Gate :=
  Op.control ★(fun c => g c.1)

/-- At spectator grid index `q`, shift by the marker-dependent
coefficient times that same point `q`. -/
def gatesV (B : ArenaV u K) {M : Type} (l : LayoutV u M) {d : ℕ} (hd : d ∣ u.D)
    (β : M → ℤ) (q : u.Grid d) : Gate :=
  l.shift (fun m => β m • B.iso.symm (GridV.inc hd q))

namespace ArchKitV

variable {B : ArenaV u K} (J : ArchKitV B)

@[internal] def torOp (d : ℕ) (j : ℕˢ) (t : u.Γ) :
    Op (HCoordV u d j) K Gate :=
  Op.ofMatrix ★(J.tor d j t)

@[internal] def formalOp (d : ℕ) (j k : ℕˢ) (axis : Fin u.dim) :
    Op (HCoordV u d j ×ᵢ HFin k) K Gate :=
  Op.ofMatrix ★(J.formal d j k axis)

/-- Torsion translation test on a port. -/
@[internal] def torTest (d : ℕ) [NeZero d] (j : ℕˢ) (t : u.Γ) (g : u.Grid d → Gate) :
    Op (HCoordV u d j) K Gate :=
  twistV u d j g⁻¹ * J.torOp d j t * twistV u d j g

/-- Formal test on a port paired with a probe port. -/
@[internal] def formalTest (d : ℕ) [NeZero d] (j k : ℕˢ) (axis : Fin u.dim) (g : u.Grid d → Gate) :
    Op (HCoordV u d j ×ᵢ HFin k) K Gate :=
  Op.inflate hpFst (twistV u d j g⁻¹) * J.formalOp d j k axis * Op.inflate hpFst (twistV u d j g)

end ArchKitV
end Jets

open Growth

lemma SmallPort.gridV (u : ParamV) {d : ℕ} [NeZero d] {n : ℕˢ} (hn : 1 ≺ (n : ℝˢ))
    (h : ∃ l : ℕ, d = 2^l) : SmallPort (fixed (u.Grid d)) n := by
  obtain ⟨l, rfl⟩ := h
  refine of_std _ hn ⟨l*(2*u.dim), ?_⟩
  rw [Nat.card_eq_fintype_card, GridV.card, ← pow_mul]

lemma Sized.smallPadV {n j : ℕˢ} {x : ℝ} (h : Sized n j x) (dim : ℕ) :
    SmallPort (Jets.HPadV dim j) n := by
  refine SmallPort.prod ?_ h.small
  constructor <;> rw [hcard_hFin]
  · have hdy := h.dyadic
    standardize with hdy
    obtain ⟨k, hk⟩ := hdy
    exact ⟨k * (dim+1), by rw [hk, pow_mul]⟩
  · refine ⟨2 * (dim+1), ?_⟩
    have hle := h.le_sq
    standardize with hle
    rw [pow_mul]
    gcongr

scoped instance {j : ℕˢ} (d : ℕ) [h : Nonempty (HFin j)] :
    Nonempty (HFin (j ^ d)) := by
  standardize with h
  have hj := Fin.pos_iff_nonempty.mpr h
  exact Fin.pos_iff_nonempty.mp (pow_pos hj d)

lemma ParamV.lvl_dyadic (u : ParamV) (i : u.Index) : ∃ l : ℕ, u.lvl i = 2^l := by
  cases i
  · exact ⟨_, u.dF_dyadic⟩
  · exact ⟨_, u.D_dyadic⟩

end OAI.NumberTheory.ShaFiniteness
