module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Surface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Emb
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Change

/-!
# Free embeddings

Free means new pin values can be prescribed while fixing old anchors.
Equivalent to independence of the new query columns off the old anchors.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F G : N} {A : Shape}

namespace Arc
variable (D)

/-- Restrict observed pins. -/
theorem restrict (i : m.Emb n) {κ : Type} (y : M.Rect κ n.A.pos) :
    (y * D.L.queries n.pins) * M.entry i.p =
      y * M.entry i.a * D.L.queries m.pins := by
  rw [Matrix.mul_assoc, M.mul_entry, D.L.queries_hop, ← Matrix.mul_assoc]

theorem free_iff (i : m.Emb n) :
    D.Free i ↔ ∀ {κ : Type} (q : M.Rect κ n.pins.pos), q * M.entry i.p = 0 →
      ∃ y : M.Rect κ n.A.pos, y * M.entry i.a = 0 ∧ y * D.L.queries n.pins = q := by
  constructor
  · intro h κ q hq
    exact h 0 q (by rw [hq, Matrix.zero_mul])
  intro h κ x q hq
  let y := x * (M.entry i.a)ᴴ
  have hy : y * M.entry i.a = x := by
    rw [show y = _ from rfl, Matrix.mul_assoc, M.entry_isometry i.a.injective, M.mul_eye]
  obtain ⟨z, hz, hz'⟩ := h (q - y * D.L.queries n.pins) (by
    rw [Matrix.sub_mul, hq, D.restrict, hy, sub_self])
  exact ⟨z + y, by rw [Matrix.add_mul, hz, hy, zero_add],
    by rw [Matrix.add_mul, hz', sub_add_cancel]⟩

theorem free_of_surj (i : m.Emb n) (h : Function.Surjective i.p) : D.Free i := by
  rw [D.free_iff]
  intro κ q hq
  refine ⟨0, Matrix.zero_mul .., ?_⟩
  rw [Matrix.zero_mul]
  rw [M.mul_entry] at hq
  refine Matrix.ext fun k p => ?_
  obtain ⟨s, rfl⟩ := h p
  exact congrArg (fun t => t k s) hq.symm

theorem free_iso (u : m.Iso n) : D.Free u.emb :=
  D.free_of_surj _ u.p.equiv.surjective

theorem free_grow (f : m.A.pos ↪ A.pos) : D.Free (.grow m f) :=
  D.free_of_surj (.grow m f) fun p => ⟨p, rfl⟩

theorem free_panel (i : (Panel D.P A).Emb n) :
    D.Free i ↔ M.Independent i.a (D.L.queries n.pins) := by
  rw [D.free_iff]
  constructor
  · intro h
    obtain ⟨y, hy, hz⟩ := h (M.eye _) (Matrix.ext fun _ p => Empty.elim p)
    exact ⟨y, hz, hy⟩
  · rintro ⟨y, hz, hy⟩ κ q -
    exact ⟨q * y, by rw [Matrix.mul_assoc, hy, Matrix.mul_zero],
      by rw [Matrix.mul_assoc, hz, M.mul_eye]⟩

variable {D}

theorem Free.trans {i : m.Emb n} {j : n.Emb d}
    (hi : D.Free i) (hj : D.Free j) : D.Free (i.trans j) := by
  intro κ x q hq
  obtain ⟨y, hy, hy'⟩ := hi x (q * M.entry j.p)
    (by rw [Matrix.mul_assoc, M.entry_mul_entry]; exact hq)
  obtain ⟨z, hz, hz'⟩ := hj y q hy'.symm
  refine ⟨z, ?_, hz'⟩
  rw [← hy, ← hz, Matrix.mul_assoc, M.entry_mul_entry]
  rfl

theorem Free.left {i : m.Emb n} {j : n.Emb d} (h : D.Free (i.trans j)) : D.Free i := by
  intro κ x q hq
  let r := q * (M.entry j.p)ᴴ
  have hr : r * M.entry j.p = q := by
    unfold r
    rw [Matrix.mul_assoc, M.entry_isometry j.p.injective, M.mul_eye]
  obtain ⟨z, hz, hz'⟩ := h x r (by
    rw [← hq, ← hr, Matrix.mul_assoc r (M.entry j.p), M.entry_mul_entry]
    rfl)
  refine ⟨z * M.entry j.a, ?_, by rw [← D.restrict, hz', hr]⟩
  rw [Matrix.mul_assoc, M.entry_mul_entry]; exact hz

variable (D)

theorem free_add (i : m.Emb n) (c : Loom D.P m.A) : D.Free (i.add c) ↔ D.Free i := by
  let b := shiftL i.a c
  let r := Machine.Emb.take n b
  let j := i.add c
  rw [D.free_iff, D.free_iff]
  constructor
  · intro h κ q hq
    rw [M.mul_entry] at hq
    obtain ⟨y, hy, hz⟩ := h (fromCols q 0) (by
      rw [M.mul_entry]
      refine Matrix.ext fun k p => ?_
      cases p with
      | inl p => exact congrArg (fun z => z k p) hq
      | inr => rfl)
    refine ⟨y, hy, ?_⟩
    have t := D.restrict r y
    rw [hz, M.mul_entry y] at t
    rw [M.mul_entry] at t
    exact t.symm
  · intro h κ q hq
    rw [M.mul_entry] at hq
    obtain ⟨y, hy, hz⟩ := h (q * M.entry r.p) (by
      rw [M.mul_entry, M.mul_entry]
      exact Matrix.ext fun k p => congrArg (fun z => z k (.inl p)) hq)
    refine ⟨y, hy, Matrix.ext fun k p => ?_⟩
    cases p with
    | inl p =>
      have t := D.restrict r y
      rw [M.mul_entry y, M.mul_entry] at t
      rw [M.mul_entry] at hz
      exact congrArg (fun z => z k p) (t.trans hz)
    | inr p =>
      have t := D.restrict j y
      rw [hy, Matrix.zero_mul, M.mul_entry] at t
      exact congrArg (fun z => z k (.inr p)) (t.trans hq.symm)

theorem free_fill (i : (Panel D.P m.A).Emb n) :
    D.Free (.fill m i) ↔ D.Free i := by
  let u := Machine.Emb.flashIso m
  rw [← D.free_add i m.pins]
  constructor
  · intro h
    have eq : u.symm.emb.trans (.fill m i) = i.add m.pins :=
      congrArg (fun e => e.emb.trans (i.add m.pins)) (Machine.Iso.symm_trans u)
    exact eq ▸ (D.free_iso u.symm).trans h
  · intro h
    exact (D.free_iso u).trans h

end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
