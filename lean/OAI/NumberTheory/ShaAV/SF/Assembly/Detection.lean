module

public import OAI.NumberTheory.ShaAV.SF.Assembly.Identity
public import OAI.NumberTheory.ShaAV.SF.Terminal.Tail

/- Modified from ShaFiniteness.Assembly.Detection; see also credits in ShaFiniteness. -/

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

variable {u : ParamV} {n k : ℕ}
variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

namespace CodeV
variable {s : Site w B} (c : CodeV u k) (T : TensorModel s)
  {bill : ℚ → (B → ℝ) → ℝ} {q : V → Fin u.d → u.Γ}

theorem gain_bound (approx : T.Approx bill)
    (ready : ReadyV s q bill) (b : BatchV u n k) (dim : DimensionsV u n k)
    {e} (he : IsEdgeV e) :
    (u.Y : ℝ) ^ 30 ≤ (c.schedule s b.l).gain (T.phi (testRV s q b.l e)) := by
  obtain ⟨tree,close,many⟩ := approx (testRV s q b.l e) 1 one_pos
  have hb := fun v => b.balanced (q v) e
  have sw := (c.schedule s b.l).switching_of_tail (c.moving_tail s b.l) _ _
    (invariant_leafV s hb c.τ) (orthogonal_leafV hb T) (invariant_phiV hb T c.τ)
    tree close many (show 0 < targetV u by money) (ready _ _ dim _ _ _ he hb)
  have gap : (u.Y : ℝ) ^ 30 + n * k * (6 * tailV u) + 3 * √n ≤ 0.8 * targetV u := by
    money only [dim.blocks, dim.digits]
  linarith only [gap, sw]

end CodeV

variable [EdgeCollisionV] {s : Site w B} {T : TensorModel s}
  {bill : ℚ → (B → ℝ) → ℝ} {q : V → Fin u.d → u.Γ}

theorem detectionV (approx : T.Approx bill) (ready : ReadyV s q bill)
    (p : PacketV u) {e} (he : IsEdgeV e) :
    1 / ((u.Y : ℝ) ^ 20 * u.P) ≤ T.digitV q p e := by
  obtain ⟨n,k,dim,⟨c⟩⟩ := exists_dimensions_codeV u
  obtain ⟨b⟩ := BatchV.exists_batch u n k
  have g := c.gain_bound T approx ready b dim he
  have low : (u.Y : ℝ) ^ 30 ≤
      (multiplierV u * normerV u * (n * k)) * T.digitV q p e := by
    rw [mul_assoc, ← c.identity T q e b p]
    exact g
  rw [dim.blocks, dim.digits] at low
  exact le_of_mul_le_mul_left ((le_trans (by money) low)) (by money)

/-- Upper and lower tests are incompatible on this very site. -/
theorem contradictionV (approx : T.Approx bill) (ready : ReadyV s q bill) : False := by
  let p := Classical.ofNonempty (α := PacketV u)
  obtain ⟨e,he,small⟩ := EdgeCollisionV.collision T q p
  have large := detectionV approx ready p he
  have gap : 1 / u.P ^ 4 < 1 / ((u.Y : ℝ) ^ 20 * u.P) := by money
  exact gap.not_ge (large.trans ((le_abs_self _).trans small))

end Assembly
end OAI.NumberTheory.ShaFiniteness
