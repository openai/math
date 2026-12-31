module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Trial
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Shot

/-!
# Requests to be transferred

Packaging of all the inputs to a lens Jensen transfer. We need to
produce one shot (sample simulation) independently of all the
scale parameters of a Gaussian construction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open ArithmeticGeometry.Langlands.Adic

variable {p : ℕ} [Fact p.Prime]

/-- A request slate. -/
structure Slate (G : Type) (Key : Drift p → Type*) where
  d : Drift p
  q : d.Trial
  w : PosReal
  v : PosReal
  N : ℝ
  ms : Finset (Marker G)
  keys : Finset (Key d)
  clear : Clear q G
  ratio : w.val = q.denom * v.val
  high : 1 ≤ N
  mobile : ∀ m ∈ ms, Mobile q w v N m

namespace Slate

variable {G : Type} {Key : Drift p → Type*} (r : Slate G Key)

theorem height_pos : 0 < r.N := lt_of_lt_of_le zero_lt_one r.high

theorem width : r.v.val = r.q.η * r.w.val := by
  rw [r.ratio, Drift.Trial.η, inv_mul_cancel_left₀ (Nat.cast_pos.mpr r.q.denom_pos).ne']

theorem eta : r.v.val / r.w.val = r.q.η :=
  (div_eq_iff r.w.property.ne').mpr r.width

theorem le : r.v.val ≤ r.w := by
  rw [r.width]
  exact mul_le_of_le_one_left r.w.property.le r.q.eta_mem.2

variable (ρ : Gp p → G) (s : Shot r.q)

def captured : Prop := s.Has (ρ ∘ r.q.gt)

def src [Mul G] (m : Marker G) (i : s.B) : Marker G :=
  m.shift (offT r.q) (ρ (r.q.gt (s.x i)))

def tgt [Mul G] (m : Marker G) : Marker G :=
  m.shift (offC r.q) (ρ r.q.gc)

end Slate

def Shot.samples {d : Drift p} {q : d.Trial} (s : Shot q) : Samples q :=
  ⟨s.B, s.x⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
