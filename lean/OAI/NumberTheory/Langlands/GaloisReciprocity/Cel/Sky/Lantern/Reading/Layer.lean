module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Lantern.UniformDepth

/-! Finite reading hypotheses from a Reading and a calibrated Rig. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup ArithmeticIntersections.Packet Elementary

namespace Lantern

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {S : RankPP Mat} {d : ℝ} {l : Label K C} {W : Wire K ℤ S d} {t : ℤ} {V : ℝ → S.Window}
  {e A : Amp} {I : Finset ℤ} {J : Links C} {F : Palette l} {s : Segment e}


namespace Reading
variable (r : Reading W t V J F A I s)

lemma layer {h k H} (hh : 0 ≤ h) (hk : 0 ≤ k) (sum : h+k=H) (x y o) :
    rk (r.sp H x ⊓ r.frame H o ⊓ r.sp H y) ≤
      rk (r.sp h x ⊓ r.frame h o ⊓ r.sp h y) + rk (r.sp k x ⊓ r.frame k o ⊓ r.sp k y) := by
  obtain ⟨l,f,g⟩ := r.lower hh (show h ≤ H by linarith)
  obtain ⟨u,f',g'⟩ := r.upper hh hk sum
  let z := r.sp H x ⊓ r.frame H o ⊓ r.sp H y
  let b := r.low H h
  have lo : rk (z ⊓ b) = rk (r.sp h x ⊓ r.frame h o ⊓ r.sp h y) := by
    have i := l.rk (l.meet (l.meet (f x) (g o)) (f y))
    rw [inf_inf_inf_comm (r.sp H x), inf_idem, inf_inf_inf_comm, inf_idem, add_zero] at i
    exact i
  have hi : rk (z ⊔ b) ≤ rk (r.sp k x ⊓ r.frame k o ⊓ r.sp k y) + rk b := by
    rw [← u.rk (u.meet (u.meet (f' x) (g' o)) (f' y))]
    exact rk_mono (le_inf (le_inf (sup_le_sup (inf_le_left.trans inf_le_left) le_rfl)
      (sup_le_sup (inf_le_left.trans inf_le_right) le_rfl)) (sup_le_sup inf_le_right le_rfl))
  linarith [rk_sup_add_rk_inf z b]

abbrev project (r : Reading W t V J F A I s) (u : Script A I F.Part → S.pred Mat.one) :
    Projection A I F.Part where
  room := r.room
  s H x := r.sp H (u x)
  frame := r.frame
  low := r.low

lemma project_ok (ap : Aperture W t V e A I) (vs : ∀ H, 0 ≤ H → (V H).scale = H)
    (q : Rig A I F.Part)
    (α : ∀ i j, q.α i j = contact e i j s.a)
    (β : ∀ i j, q.R * q.α i j = contact e i j s.b)
    (γ : ∀ i j, q.γ i j = charge s i j)
    {c : ℝ} (hc : 0 ≤ c)
    (maxc : ∀ i j : I, (A.val + A.val) * contact e i j s.b ≤ c)
    (long : I.card * (I.card * c) ≤ q.long)
    (u : Script A I F.Part → S.pred Mat.one)
    (mono : Monotone u) (size : ∀ x, d * S.len (u x) = q.mass x)
    (scalar : ∀ x, u (white x) = panel W t s x)
    (part : ∀ i b h, u (dot i b h) = W.X t (s.arc i) (F.patch b) (age h)) :
    ReadsArc q (r.project u) := by
  have rank {H} (h : 0 ≤ H) (x) : rk (r.sp H (u x)) = H * q.mass x := by
    have i := r.size h (u x) (u x)
    rw [overlap, inf_idem, inf_idem, (V H).len, vs H h] at i
    rw [i, ← size]; ring
  have m : r.Volumes := by
    constructor
    · intro H h x y l
      unfold slot
      rw [← scalar, ← scalar]
      exact r.mono h (mono (fun i _ => l i))
    · intro H h x y
      simp only [slot, ← scalar, rank h, Rig.mass, white, Pi.sup_apply, Pi.inf_apply,
        ← mul_add, ← Finset.sum_add_distrib]
      apply congrArg (fun (a : ℝ) => H * (q.w * a))
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rcases le_total (x i) (y i) with p | p
      · rw [sup_eq_right.mpr p, inf_eq_left.mpr p, add_comm]
      rw [sup_eq_left.mpr p, inf_eq_right.mpr p]
  have dec : (fun a b : ↥I => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq ↥I) := Subsingleton.elim _ _
  constructor <;> simp only [Projection.f, project]
  · intro H h
    exact (r.mono h).comp mono
  · exact rank
  · intro H h x y
    rw [scalar, scalar, scalar, show q.γ = _ from funext₂ γ]
    exact r.excess_exact m ap hc maxc x y (long.trans h)
  · intro H h i j ne x y sx sy
    rw [scalar, scalar, scalar, Rig.bottom, Rig.ceiling]
    have hp := q.long_pos.le.trans h
    have pos := q.pos i j
    have hi : q.α i j ≤ q.R * q.α i j := le_mul_of_one_le_left pos.le q.one_le
    have bot : q.bottom i j x y ≤ H :=
      max_le (((sub_le_self _ (mul_nonneg (dif_bounds ..).1 (pos.le.trans hi))).trans
        (mul_le_mul ((dif_bounds ..).2.trans (le_add_of_nonneg_left A.pos.le))
          hi pos.le (add_nonneg A.pos.le A.pos.le))).trans ((q.deep i j).trans h)) hp
    have top : q.ceiling i j x y ≤ H :=
      (mul_le_mul_of_nonneg_right (add_le_add (dif_bounds ..).2 (dif_bounds ..).2) (pos.le.trans hi)).trans
        ((q.deep i j).trans h)
    have p := r.pair hp i j ne x y sx sy
    dsimp only at p
    unfold Rig.bottom at bot
    unfold Rig.ceiling at top
    rw [← β, ← α, min_eq_right bot, min_eq_right top] at p
    exact p
  · intro H h
    rw [dec]
    exact r.direct h
  · intro H h x
    rw [scalar, dec]
    exact r.split h x
  · intro H h o i a
    rw [scalar, part]
    exact r.part h o i a
  · intro H d hd dh x
    obtain ⟨g,f,-⟩ := r.lower hd dh
    simpa using g.rk (f (u x))
  · intro H d hd dh o x
    obtain ⟨g,f,p⟩ := r.lower hd dh
    have i := g.rk (g.meet (f (u (white x))) (p o))
    rw [inf_inf_inf_comm, inf_idem, add_zero] at i
    exact i
  · exact fun h k o x y => r.layer h k rfl _ _ o

end Reading
end Lantern
end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
