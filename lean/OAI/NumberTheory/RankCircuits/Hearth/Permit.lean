module
public import OAI.NumberTheory.RankCircuits.Hearth.Tag

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Hearth
open NSA Igneous

structure Raw.Permit (k : Rack) where
  rows : k.Row → Prop
  retire : ℕ

@[internal] def PermitObj : Obj := ★[k:=rack](Raw.Permit k)
abbrev Permit := PermitObj.El

namespace Permit

@[internal] def mk (s : IPred Row) (k : ℕˢ) : Permit := ★(⟨s,k⟩)
@[internal] def rows (p : Permit) : IPred Row := ★(p.rows)
@[internal] def retire (p : Permit) : ℕˢ := ★(p.retire)

@[simp] theorem rows_mk (s k) : (mk s k).rows = s := by standardize; rfl
@[simp] theorem retire_mk (s k) : (mk s k).retire = k := by standardize; rfl

@[internal] def all (k : ℕˢ) : Permit := mk (★(fun _ => True)) k

@[simp] theorem rows_all (r k) : r ∈ (all k).rows := by standardize; trivial
@[simp] theorem retire_all (k) : (all k).retire = k := retire_mk ..

instance : LE Permit :=
  ⟨fun p q => (∀ r, r ∈ p.rows → r ∈ q.rows) ∧ p.retire ≤ q.retire⟩

instance : Preorder Permit where
  le_refl _ := ⟨fun _ => id,le_rfl⟩
  le_trans _ _ _ h g := ⟨fun r m => g.1 r (h.1 r m),h.2.trans g.2⟩

theorem le_all (p : Permit) {k : ℕˢ} (h : p.retire ≤ k) : p ≤ all k :=
  ⟨fun _ _ => rows_all .., by rwa [retire_all]⟩

@[internal] def Allows (p : Permit) (d : Tag) : Prop :=
  d.OK ∧ (∀ r, d.Uses r → r ∈ p.rows) ∧
    (∀ j, d.Strikes j → j ∉ pool p.retire)

@[internal] def Fresh (p : Permit) (f : Fuel) : Prop :=
  ∀ r, f.Uses r → r ∉ p.rows

@[simp] theorem allows_idle (p : Permit) : p.Allows .idle := by simp [Allows]
@[simp] theorem allows_burn (p : Permit) (f c) :
    p.Allows (.burn f c) ↔
      f.OK ∧ BurnOK c ∧ (∀ r, f.Uses r → r ∈ p.rows) := by simp [Allows,and_assoc]
@[simp] theorem allows_pulse (p : Permit) (r t j) :
    p.Allows (.pulse r t j) ↔
      |t| ≤ clockCap ∧ r ∈ p.rows ∧ j ∉ pool p.retire := by simp [Allows]

@[simp] theorem fresh_one (p : Permit) (r t) :
    p.Fresh (.one r t) ↔ r ∉ p.rows := by simp [Fresh]
@[simp] theorem fresh_pair (p : Permit) (r t s u) :
    p.Fresh (.pair r t s u) ↔ r ∉ p.rows ∧ s ∉ p.rows := by
  simp [Fresh,or_imp,forall_and]
@[simp] theorem fresh_shift (p : Permit) (f : Fuel) (a) :
    p.Fresh (f.shift a) ↔ p.Fresh f := by simp [Fresh]

variable {p q : Permit} {d : Tag} {r : Row} {j : Marker}

theorem Allows.ok (h : p.Allows d) : d.OK := h.1
theorem Allows.rows (h : p.Allows d) (m : d.Uses r) : r ∈ p.rows := h.2.1 _ m
theorem Allows.retired (h : p.Allows d) (m : d.Strikes j) : j ∉ pool p.retire := h.2.2 _ m

theorem Allows.mono (h : p.Allows d) (e : p ≤ q) : q.Allows d :=
  ⟨h.ok,fun r m => e.1 r (h.rows m),fun _ m a => h.retired m (pool_anti e.2 a)⟩

end Permit
end OAI.NumberTheory.RankCircuits.Hearth
