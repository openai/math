module

public import OAI.NumberTheory.ShaFiniteness.Assembly.Identity
public import OAI.NumberTheory.ShaFiniteness.Terminal.Switch

/-!
# Detection and the contradiction

Use readiness, i.e., simultaneous availability of the witnesses
in the *same* model used in the collision.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : Param} {n k : ℕ}
variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

namespace Code
variable {s : Site w B} (c : Code u k) (T : TensorModel s)
  {bill : ℚ → (B → ℝ) → ℝ} {q : V → Fin u.d → u.Γ}

theorem gain_bound (approx : T.Approx bill)
    (ready : Ready s q bill) (b : Batch u n k) (dim : Dimensions n k)
    {e} (he : IsEdge e) :
    1e64 ≤ (c.schedule s b.l).gain (T.phi (testR s q b.l e)) := by
  obtain ⟨tree,close,many⟩ := approx (testR s q b.l e) 1 one_pos
  have hb := fun v => b.balanced (q v) e
  have sw := (c.schedule s b.l).switching _ _
    (invariant_leaf s hb c.τ) (orthogonal_leaf hb T) (invariant_phi hb T c.τ)
    tree close many (show 0 < target by norm_num [target]) (ready _ _ dim _ _ _ he hb)
  have sqrt_n : √(n : ℝ) = 1e50 :=
    (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr (by rw [dim.blocks]; norm_num)
  rw [sqrt_n, dim.blocks, dim.digits, target, tail] at sw
  linarith only [sw]

end Code


variable [EdgeCollision] {s : Site w B} {T : TensorModel s}
  {bill : ℚ → (B → ℝ) → ℝ} {q : V → Fin u.d → u.Γ}

theorem detection (approx : T.Approx bill) (ready : Ready s q bill)
    (p : Packet u) {e} (he : IsEdge e) :
    1 / (1e50 * u.P) ≤ T.digit q p e := by
  obtain ⟨n,k,dim,⟨c⟩⟩ := exists_dimensions_code u
  obtain ⟨b⟩ := Batch.exists_batch u n k
  have g := c.gain_bound T approx ready b dim he
  have low : 1e64 ≤ (multiplier u * (√u.g)⁻¹ * (n * k)) * T.digit q p e := by
    rw [mul_assoc, ← c.identity T q e b p]
    exact g
  rw [multiplier, dim.blocks, dim.digits] at low
  exact le_of_mul_le_mul_left ((le_trans (by money) low)) (by money)

theorem contradiction (approx : T.Approx bill) (ready : Ready s q bill) : False := by
  let p := Classical.ofNonempty (α := Packet u)
  obtain ⟨e,he,small⟩ := EdgeCollision.collision T q p
  have large := detection approx ready p he
  have gap : 1 / u.P ^ 4 < 1 / (1e50 * u.P) := by money
  exact gap.not_ge (large.trans ((le_abs_self _).trans small))

end Assembly
end OAI.NumberTheory.ShaFiniteness
