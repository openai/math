module
public import OAI.NumberTheory.RankCircuits.Dynamo.Thick

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

def Tight (M x : 𝕜) := M-x ≺ M

theorem drift_small {i} (h : i < rounds) : rn (len (i+1)) * drift ≺ 1 := by
  have s : rn (len i) * drift ≼ 1 := by rtrop [drift_bounds]
  have p : 0 < rn (len i) := by rtrop
  trop [shrink h,p_est]

theorem Across.rev {a b c x y} (h : Across a b c x y) : Across b a c y x := by
  intro D u l r
  rw [add_comm (rn b), ← abs_neg u]
  exact h _ _ (by cash) (by cash)

theorem Across.tight {a b c x y} (h : Across a b c x y)
    {i} (fast : rn (len i) * drift ≺ 1)
    (short : a+b ≤ len i) (far : len i ≤ 8*b)
    {M} (l : x ≤ M) (r : y ≤ M)
    (peak : Tight M c) : Tight M x := by
  have n : 0 ≤ rn a ∧ 0 < rn b ∧ rn a + rn b ≤ rn (len i) ∧
      rn (len i) ≤ 8 * rn b := by xrtrop +cash only [short,far]
  let u := (M-x) / rn (len i)
  have pos : 0 ≤ u := by unfold u; cash
  have gap : M-x = u * rn (len i) := by unfold u; cash
  have z := h (M - u*rn b) u (by cash -zeta) (by cash -zeta)
  unfold Tight at *
  trop

namespace Voice
variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)

def spread (e : Template) (i : ℕˢ) (t : ℝˢ) (j r : ℕˢ) :=
  (v.guess e (len i) j t).d (v.guess e (len i) r t)

@[legal] theorem legal_spread : Legal v.spread := by unfold spread; legal

@[trop_trigger spread, cash_rule rhs] theorem spread_nonneg (e i t j r) :
    0 ≤ v.spread e i t j r := Pt.d_nonneg ..

theorem spread_comm (e i t j r) : v.spread e i t j r = v.spread e i t r j := Pt.d_comm ..

/-- Local situation with tiny residual and bounded defects. -/
structure Quiet (e : Template) (i : ℕˢ) (t : ℝˢ) (M : 𝕜) : Prop where
  room : Room e
  fast : rn (len i) * drift ≺ 1
  pos : 0 < M
  cap {s j} : |s-t| ≤ 8*T → j ≤ len i → v.defect e (len i) j s ≤ M
  err {s} : |s-t| ≤ 2*T → v.error i e s ≺ M

namespace Quiet

variable {v} {e : Template} {i : ℕˢ} {t s : ℝˢ} {M : 𝕜}
  (h : v.Quiet e i t M) {j r : ℕˢ}
include h

theorem across (d : |s-t| ≤ 2*T) (a : j ≤ r) (b : r ≤ len i) :
    v.spread e i s j r ≤ M ∧
    (Tight M (v.spread e i s j r) →
      (len i ≤ 8*(len i-r) → Tight M (v.defect e (len i) (r-j) (s+j*tick))) ∧
      (len i ≤ 8*j → Tight M (v.defect e (len i) (j+(len i-r))
        (s-((len i-r:ℕˢ):ℝˢ)*tick)))) := by
  have n := v.ordered h.room.short (len_bounds i) s a b
  have short : j+(len i-r) ≤ len i := by xrtrop +cash
  have c := tick_bound (show j ≤ spanMax by xrtrop +cash)
  have f := tick_bound (show len i-r ≤ spanMax by xrtrop +cash)
  have left := h.cap (show |s+j*tick-t| ≤ 8*T by trop)
    (show r-j ≤ len i by xrtrop +cash)
  have right := h.cap (s:=s-((len i-r:ℕˢ):ℝˢ)*tick) (by trop) short
  exact ⟨n.cap left right, fun peak =>
    ⟨fun k => n.tight h.fast short k left right peak,
     fun k => n.rev.tight h.fast ((add_comm ..).trans_le short) k right left peak⟩⟩

theorem spread_le (d : |s-t| ≤ 2*T) (a : j ≤ len i) (b : r ≤ len i) :
    v.spread e i s j r ≤ M := by
  rcases le_total j r with k|k
  · exact (h.across d k b).1
  rw [spread_comm]
  exact (h.across d k a).1

/-- Saturating at one offset forces predictions to return to the curve
along a thick set of offsets at that site, distant from the saturating prediction. -/
theorem thick (d : |s-t| ≤ 2*T) (a : j ≤ len i)
    (peak : Tight M (v.defect e (len i) j s)) :
    Thick i (M^2) (fun r => Tight M (v.spread e i s j r) ∧
      v.defect e (len i) r s ≺ M) := by
  obtain ⟨F,l,w⟩ := primitive
    (f:=fun r => M^2 - v.spread e i s j r ^ 2 +
      v.defect e (len i) r s ^ 2 / 2)
    (by legal) (n:=len i) (by rtrop)
  have step r (b : r < len i) : F r ≤ F (r+1) := by
    xtrop [w r b,h.spread_le d a b.le]
  refine ⟨F,⟨l,step,?_⟩,?_⟩
  · have g := v.mean_gap i h.room s (v.guess e (len i) j s) (M^2) F l (by
      intro r b
      rw [w r b,Pt.d_comm,← spread]
      cash)
    have tri := (v.knot e s).d_triangle (v.mean i e s) (v.guess e (len i) j s)
    have err := h.err d
    unfold error at err
    unfold Tight defect at peak
    have nonneg := l.ascend (by rtrop) step
    have p : 0 < rn (len i) := by rtrop
    xtrop [h.pos]
  intro r b small
  unfold Tight
  xtrop [w r b,h.spread_le d a b.le,h.pos]

end Quiet
end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
