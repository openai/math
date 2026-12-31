module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Mount.Ramp

/-!
# Pair of ramps with aligned width rulers

The saddle prescribes the aperture overhead. This ensures a split-axis
reserve criterion: live unary labels still fit at any smaller positive
aperture once a common reserve is added. We allow the actual aperture to
be swaying; liveness needs only its limit.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open Supply Wall PIT Lab Filter Topology


variable {R : Roster} {S : Shape R} {F G J : Face}

/-- Peak geometry axes and overhead coefficient, compatible with specified
unary counters and horizontal widths hx, hy. -/
structure Saddle (m : Mount S F) (X : Counter S G) (Y : Counter S J) where
  left : X.Map m.Q
  right : Y.Map m.Q

namespace Mount

variable (m : Mount S F)

/-- The target label for static payout, in terms of a **passive**
face, its width direction h, and the satellite width by₀ (on either side). -/
def target {G : Face} (h : G → ℚ) (by₀ a b : ℚ) : m.Q.ι → ℚ :=
  m.tag ((G.extendTo F ((b - by₀) • h), a), 0)

variable {T : Type} {U : UFrame T}

def climb (a : Sway U) : m.Yaw U := ⟨a,0⟩

lemma label_climb (x) (a : Sway U) :
    (m.head U).label x (m.climb a) =
      m.Q.hor (m.nominal (F.pack x, Sway.limitHom _ a)) :=
  rfl

lemma label_target (h : G → ℚ) (by₀ b : ℚ) (a : Sway U) :
    (m.head U).label ((b - by₀) • G.extend h) (m.climb a) =
      m.target h by₀ (Sway.limitHom _ a) b := by
  rw [← map_smul]
  rfl

variable {m}

lemma Good.robust_room (g : m.Good) {w : Wing F → ℝ} (hw : m.Room w) :
    m.Robust (m.Q.hor w) := by
  have h : ∀ᶠ ε : ℝ in 𝓝 0, ∀ i, ε * m.room i ≤ w i := by
    refine eventually_all.mpr fun i => ?_
    rcases (g.room_nonneg i).eq_or_lt with e|e
    · have e' : m.room i = 0 := e.symm
      simpa [e'] using hw.1 i
    · exact (((tendsto_id : Tendsto (fun x : ℝ => x) (𝓝 0) (𝓝 0)).mul_const _).eventually
        (ge_mem_nhds (by simpa using hw.2 i e)))
  obtain ⟨ε, he, e⟩ := (eventually_mem_nhdsWithin (a:=0) (s:=Set.Ioi (0:ℝ)) |>.and
    (h.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨ε,he, ?_⟩
  rw [← map_sub]
  exact g.healthy.hor_silver (sub_nonneg.mpr e)

lemma Good.robust_hor (g : m.Good) {w : Wing F → ℝ} (hw : ∀ i, 0 < w i) :
    m.Robust (m.Q.hor w) := g.robust_room (room_strict hw)

lemma Good.live_climb (g : m.Good) {x} (hx : F.supports x)
    {a : Sway U} (ha : 0 < Sway.limitHom _ a)
    (h : ∀ i : F, Sway.limitHom _ a * m.overhead i < x i) :
    (m.head U).live x (m.climb a) := by
  rw [live_def,label_climb,← m.Q.hor_qr]
  refine ⟨hx,g.robust_hor fun i => Rat.cast_pos.mpr ?_⟩
  cases i with
  | inl i => exact sub_pos.mpr (by simpa [Face.pack_apply] using h i)
  | inr _ => exact ha

lemma Good.live_climb_sparse (g : m.Good) {x} (hx : F.supports x)
    {a : Sway U} (ha : 0 < Sway.limitHom _ a)
    (nn : ∀ i : F, Sway.limitHom _ a * m.overhead i ≤ x i)
    (h : ∀ i : F, 0 < m.overhead i → Sway.limitHom _ a * m.overhead i < x i) :
    (m.head U).live x (m.climb a) := by
  rw [live_def,label_climb,← m.Q.hor_qr]
  refine ⟨hx,g.robust_room ⟨fun i => Rat.cast_nonneg.mpr ?_, fun i p => Rat.cast_pos.mpr ?_⟩⟩
  · cases i with
    | inl i => exact sub_nonneg.mpr (by simpa [Face.pack_apply] using nn i)
    | inr _ => exact ha.le
  · cases i with
    | inl i =>
      have p' : 0 < m.overhead i := (Rat.cast_pos (K:=ℝ)).mp p
      exact sub_pos.mpr (by simpa [Face.pack_apply] using h i p')
    | inr _ => exact ha

end Mount

namespace Saddle

variable {m : Mount S F} {X : Counter S G} {Y : Counter S J}

structure Good (s : Saddle m X Y) (hx : G → ℚ) (hy : J → ℚ) (C : ℚ) : Prop where
  left : m.IsRamp s.left
  right : m.IsRamp s.right
  pos_x : ∀ i, 0 < hx i
  pos_y : ∀ i, 0 < hy i
  pos : 0 < C
  cover : ∀ i ∈ F, i ∈ G ∨ i ∈ J
  overhead : m.overhead = C • (G.extendTo F hx + J.extendTo F hy)
  aligned : m.Q.L (qr (m.inlet G hx)) = m.Q.L (qr (m.inlet J hy))

def flip (s : Saddle m X Y) : Saddle m Y X where
  left := s.right
  right := s.left

variable {s : Saddle m X Y} {hx : G → ℚ} {hy : J → ℚ} {C : ℚ}
variable {T : Type} {U : UFrame T}

namespace Good

variable (g : s.Good hx hy C)
include g

lemma flip : s.flip.Good hy hx C where
  left := g.right
  right := g.left
  pos_x := g.pos_y
  pos_y := g.pos_x
  pos := g.pos
  cover i hi := (g.cover i hi).symm
  overhead := by rw [add_comm]; exact g.overhead
  aligned := g.aligned.symm

lemma mount : m.Good := g.left.mount

lemma unit_pos (i : F) : 0 < G.extend hx i + J.extend hy i := by
  rcases g.cover _ i.property with h|h
  · exact add_pos_of_pos_of_nonneg
      (by rw [Face.extend_apply,dite_eq_left h]; exact g.pos_x _)
      (Face.extend_nonneg (fun i => (g.pos_y i).le) _)
  · exact add_pos_of_nonneg_of_pos
      (Face.extend_nonneg (fun i => (g.pos_x i).le) _)
      (by rw [Face.extend_apply,dite_eq_left h]; exact g.pos_y _)

/-- Peak aperture overhead only needs the reserve payment r to exceed C
times the (positive) limiting aperture. -/
lemma live {a : Sway U} {r : ℚ}
    (ha : 0 < Sway.limitHom _ a) (hr : Sway.limitHom _ a * C < r)
    {x y d e}
    (px : X.ledger.live (x - r • G.extend hx) d)
    (py : Y.ledger.live (y - r • J.extend hy) e) :
    (m.head U).live (x + y)
      (m.climb a + m.convert s.left U d + m.convert s.right U e) := by
  rw [show x+y = r • (G.extend hx + J.extend hy)
    + (x - r • G.extend hx) + (y - r • J.extend hy) by rw [smul_add]; abel]
  refine g.right.live_add _ (g.left.live_add _ (g.mount.live_climb ?_ ha ?_) px) py
  · intro i hi
    rw [Pi.smul_apply, Pi.add_apply,
      G.supports_extend hx i (fun h => hi (g.left.sub h)),
      J.supports_extend hy i (fun h => hi (g.right.sub h)), add_zero, smul_zero]
  · intro i
    rw [g.overhead, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hr (g.unit_pos i)

/-- Charge active unary (left) plus arbitrary passive slot width. -/
lemma unary {a : Sway U} {r : ℚ}
    (ha : 0 < Sway.limitHom _ a) (hr : Sway.limitHom _ a * C < r)
    {x y d}
    (px : X.ledger.live (x - r • G.extend hx) d)
    (support : J.supports y) (py : r • J.extend hy ≤ y) :
    (m.head U).live (x + y) (m.climb a + m.convert s.left U d) := by
  rw [show x+y = r • G.extend hx + y + (x - r • G.extend hx) by abel]
  refine g.left.live_add _ (g.mount.live_climb ?_ ha ?_) px
  · intro i hi
    rw [Pi.add_apply, Pi.smul_apply,
      G.supports_extend hx i (fun h => hi (g.left.sub h)),
      support i (fun h => hi (g.right.sub h)), add_zero, smul_zero]
  · intro i
    calc
      _ < r * (G.extend hx i + J.extend hy i) := by
        rw [g.overhead, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
        exact mul_lt_mul_of_pos_right hr (g.unit_pos i)
      _ ≤ _ := by
        rw [mul_add]; exact add_le_add le_rfl (py i)

lemma reserve {a : Sway U} {b : ℚ}
    (ha : 0 < Sway.limitHom _ a) (h : Sway.limitHom _ a ≤ b) :
    Sway.limitHom _ a * C < (C + 1) * b := by
  rw [mul_comm]
  exact (mul_lt_mul_of_pos_right (lt_add_one _) ha).trans_le
    (mul_le_mul_of_nonneg_left h (add_nonneg g.pos.le zero_le_one))

end Good
end Saddle
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
