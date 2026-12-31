module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Pattern
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Formula
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util

/-!
# Counter depth relations for two clips
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment

open Wall AG

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]

variable (Q : Counter S σ) (P : Pattern S.Panel)
  (u : S.Panel → σ → ℝ)

def partialLine : (Q.ι → ℝ) →ₗ[ℝ] Q.desk.Poly where
  toFun := Q.desk.deriv
  map_add' x y := by simp [Desk.deriv]
  map_smul' r x := by simp [Desk.deriv]

lemma partialLine_apply (x) : partialLine Q x = Q.desk.deriv x := rfl

def xx := fun i => Q.desk.deriv (Q.hor (u i))

def ww (w) := Q.desk.deriv (Q.hor w)

def minus : Q.E →+ Q.desk.Poly where
  toFun v := -partialLine Q (Q.desk.v v)
  map_zero' := by simp [Q.v_apply]
  map_add' := by intros; simp [Q.v_apply, add_comm]

def Aligned : Prop :=
  ∀ i, Q.L (u i) = Q.M.hrz (Regalia.kronecker i)

structure Knot (n : ℕ) (a d : Q.E) : Prop where
  outer : ∃ v, a + v = n • Q.desk.top ∧
    Q.desk.ZeroOn [a, v] (Q.npoly P.A u a)
  inner : ∃ v, d + v = a ∧ Q.desk.ZeroOn [v] (Q.npoly P.B u d)
  high (ls : List S.Panel) : ls.length = P.m + 1 →
    Q.desk.ZeroOn [d] (ls.map (xx Q u)).prod

def Canopy (w : σ → ℝ) (e : ℕ) : Prop :=
  ∃ q : Plane S.Panel, Upright (e + 1) q ∧
    Q.desk.ZeroOn [Q.desk.top] (readout (xx Q u) (ww Q w) q)

lemma canopy_zero : Canopy Q u 0 0 := by
  refine ⟨ver, ⟨homogeneous_ver, by simp⟩, ?_⟩
  simp [ww, ← partialLine_apply]
  exact .zero _

lemma north_minus (a : Q.E) :
    readout (xx Q u) (minus Q a) P.north = Q.npoly P.A u a := by
  unfold xx
  simp [minus, partialLine_apply, Counter.npoly]

lemma east_minus (d : Q.E) :
    readout (xx Q u) (minus Q d) P.east = Q.npoly P.B u d := by
  unfold xx
  simp [minus, partialLine_apply, Counter.npoly]

variable {Q P u}
variable {n : ℕ} {a d : Q.E}

lemma Knot.push (h : Knot Q P u n a d)
    {τ : Type} [Finite τ] {Q' : Counter S τ} {u' : S.Panel → τ → ℝ}
    (f : Q.desk.Hom Q'.desk)
    (ht : f.depth Q.desk.top = Q'.desk.top)
    (hu : ∀ i, f.route.vec (Q.hor (u i)) = Q'.hor (u' i)) :
    Knot Q' P u' n (f.depth a) (f.depth d) := by
  have poly (p : Regalia S.Panel) (e) :
      f.poly (Q.npoly p u e) = Q'.npoly p u' (f.depth e) := by
    rw [Counter.npoly, ← AlgHom.coe_toRingHom, Regalia.map_normal, Counter.npoly]
    simp [Function.comp_def, hu, f.v]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨v, eq, eq'⟩ := h.outer
    exact ⟨f.depth v, by rw [← map_add, eq, map_nsmul, ht], by rw [← poly]; exact f.zeroOn eq'⟩
  · obtain ⟨v, eq, eq'⟩ := h.inner
    exact ⟨f.depth v, by rw [← map_add, eq], by rw [← poly]; exact f.zeroOn eq'⟩
  · intro ls len
    unfold xx
    simpa [map_list_prod, List.map_map, Function.comp_def, xx, hu] using f.zeroOn (h.high ls len)

/-- Insert the fee-unit minus direction on the bare color. -/
lemma Knot.raw (h : Knot Q P u n a d) :
    Q.desk.ZeroOn [a] (minus Q a * Q.npoly P.A u a) := by
  obtain ⟨v, eq, hv⟩ := h.outer
  have line : Q.desk.ZeroOn [a] (Q.desk.deriv (Q.desk.v Q.desk.top)) := by
    refine .line ?_
    intro _ _ _ b _ _
    change EPicR.pull b (Q.H _) = 0
    rw [Q.H_top, map_zero]
  have term : Q.desk.ZeroOn [a] (Q.desk.deriv (Q.desk.v v) * Q.npoly P.A u a) :=
    .factor (hv.larger (by simp))
  have e : minus Q a = -(minus Q v) + n • minus Q Q.desk.top := by
    rw [← map_nsmul, ← eq, map_add, add_comm (minus Q a), neg_add_cancel_left]
  rw [e, add_mul]
  refine .add ?_ ?_
  · simpa [minus, partialLine_apply]
  · rw [mul_comm]
    exact .mul ((Q.desk.nullIdeal _).toAddSubmonoid.nsmul_mem line.neg n) _

lemma Knot.gap (h : Knot Q P u n a d) :
    Q.desk.ZeroOn [] ((minus Q d - minus Q a) * Q.npoly P.B u d) := by
  obtain ⟨v, rfl, hv⟩ := h.inner
  rw [map_add, sub_add_cancel_left]
  simp only [minus, AddMonoidHom.coe_mk, ZeroHom.coe_mk, neg_neg]
  exact .factor hv

variable (Q u) (a : Q.E)

def heading (x : Width S.Panel) : Q.ι → ℝ :=
  ∑ i, x.1 i • Q.hor (u i) - x.2 • Q.desk.v a

lemma readout_heading (x : Width S.Panel) :
    readout (xx Q u) (minus Q a) (line x) = partialLine Q (heading Q u a x) := by
  simp [line_apply, heading, minus, sub_eq_add_neg, ← partialLine_apply, xx]

lemma H_heading (align : Aligned Q u) (x : Width S.Panel) :
    Q.H (heading Q u a x) = Q.M.hrz x.1 - x.2 • Q.M.cl (Q.costs.eCost a) := by
  have e : ∑ i, x.1 i • Regalia.kronecker i = x.1 := by
    classical
    ext
    simp [Regalia.kronecker]
  rw [heading, map_sub, map_smul, Q.H_v, ← congrArg Q.M.hrz e]
  simp [align _]

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment
