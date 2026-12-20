/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.LensCross

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
set_option synthInstance.maxSize 4096


/-- Low depth. -/
@[internal, trop_unfold] def hitDepth (s t : Slot) (p : HPrime) : ℝˢ :=
  (t.t + s.t) * p.log / t.a

/-- Low lower depth (need not be positive). -/
@[internal, trop_unfold] def hitDepth' (s t : Slot) (p : HPrime) : ℝˢ :=
  (t.t - s.t) * p.log / t.b

/-- High cost. -/
@[internal, trop_unfold] def hitCost (s t : Slot) (p : HPrime) (k : ℕˢ) : ℝˢ :=
  (s.t + t.t / (p.num ^ k)) * p.log

/-- High lower cost (need not be positive). -/
@[internal, trop_unfold] def hitCost' (s t : Slot) (p : HPrime) (k : ℕˢ) : ℝˢ :=
  (s.t - t.t / (p.num ^ k)) * p.log

theorem one_le_num_pow (p : HPrime) (k : ℕˢ) : 1 ≤ p.num ^ k := by
  have h : 1 ≤ p.num := by cash [p.num_two_le]
  standardize with h; exact one_le_pow₀ h

theorem hitDepth_pos (s t : Slot) (p : HPrime) : 0 < hitDepth s t p := by trop

theorem hitCost_pos (s t : Slot) (p : HPrime) (k : ℕˢ) : 0 < hitCost s t p k := by
  trop [one_le_num_pow p k]

namespace Params.Pairing
variable {z : Station} {s t : Slot} {p : HPrime} {k : ℕˢ} (h : z.Pairing s t p k)
include h
variable {g : Scale}

/-- Upper normalisation of low Lipschitz cost by lens length per low mass. -/
theorem depth_dim :
    hitDepth s t p * s.mu ≤ (1+s.t/t.t) * (t.b/t.a) * hitDim s t p := by
  have b : (1+s.t/t.t) * (t.b/t.a) * (s.t * (t.mu/t.b) * p.log) = hitDepth s t p * s.mu := by
    rw [hitDepth,Slot.mu,Slot.mu,h.align.ell]
    field_simp [t.t_pos.ne',t.b_pos.ne']
  rw [← b,hitDim]
  gcongr <;> first | exact t.nu_bounds.1 | trop

theorem depth_ratio (rd : HitReads s t g) :
    g.Mod (hitDepth s t p / hitDim s t p) := by
  trop [h.depth_dim,t.b_le]

theorem facets :
    z.Live s ∧ z.Live t ∧ z.Has p ∧
    t.a = (p.num ^ k) * s.a ∧ t.b = (p.num ^ k) * s.b ∧
    s.ell = t.ell ∧ 1 ≤ p.num ^ k :=
  ⟨h.low,h.high,h.has,h.left,h.right,h.align.ell,one_le_num_pow ..⟩

theorem depth_mod : z.d.Mod (hitDepth s t p) := by trop [h.facets]

theorem cost_mod : z.d.Mod (hitCost s t p k) := by trop [h.facets]


theorem res_depth_ratio (gd : g ≤ z.d) (rd : HitReads s t g) :
    g.Mod ((z.G.res (hitDepth s t p)).val / hitDim s t p) := by
  rtrop [h.depth_mod,h.depth_ratio rd,h.dim_inv_mod gd rd]

theorem high_depth {H : Slot} (r : t.RadSub H) {θ : ℝˢ} (m : θ ≤ H.t * p.log) :
    (hitCost s t p k + θ) / H.a ≤ 4 * hitDepth s t p := by
  have b : t.t / (p.num ^ k) ≤ t.t :=
    div_le_self t.t_pos.le h.facets.2.2.2.2.2.2
  have a : t.a ≤ 2*H.a :=
    t.lt.le.trans (r.cell.2.2.trans H.b_le)
  rw [← r.t] at m
  cash only [a,b,m,t.t_pos,s.t_pos,p.log_pos,H.a_pos,t.a_pos,
    (2*((t.t+s.t)*p.log))/H.a] unfold [hitCost,hitDepth]

end Params.Pairing
end OAI.NumberTheory.RankCircuits.Square
