module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Track

/-!
# Pathway via primitive domination

Extend passive segments and test primitive teeth (meet of base with
shifted segment endpoint), with shift affine in depth data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

variable {G : Type*} [Fintype G]
variable {X : Type*} [Lattice X] [Ranked X] [BT X]
         {Y : Type*} [Lattice Y] [Ranked Y] [BT Y]
         {Z : Type*} [Lattice Z] [Ranked Z] [BT Z]

namespace Sample

structure Extension [MetricSpace Y] (p : Y) (L : ℝ) (s : Sample G X Y)
    (t : ℝ) (y : Y) : Prop where
  nonneg : 0 ≤ s.depths
  pos : 0 < L*s.span
  le : L*s.span ≤ t
  shorten : interp p y ((L*s.span)/t) = s.y

def axle (P : BT.Product X Y Z) (p : Y) (s : Sample G X Y) (t : ℝ) (y : Y) (v : ℝ) :=
  P.mul s.x (p ⊓ shift y (-(t*v)))

end Sample

/-- One-sample primitive transmission. Used with Jensen/max principle. -/
def Turn [MetricSpace Y] (P : BT.Product X Y Z) (p : Y) (L : ℝ)
    (src : Set (Sample G X Y)) (s : Sample G X Y) : Prop :=
  ∃ t y, s.Extension p L t y ∧
    ∀ v (z : Z) (a : ℝ) (d : G → ℝ),
      (∀ s' ∈ src, ∀ y', s'.Extension p L t y' →
        s'.axle P p t y' v ≤ shift z (a + ∑ j, s'.depths j * d j)) →
      s.axle P p t y v ≤ shift z (a + ∑ j, s.depths j * d j)

open BT

private lemma mul_apt (P : BT.Product X Y Z) [Charted Y] [Charted Z]
    (x : X) (p y : Y) (f : Ramp) :
    P.mul x (apt p y f) = apt (P.mul x p) (P.mul x y) f := by
  apply le_antisymm
  · refine (isGLB_apt ..).2 ?_
    rintro _ ⟨s,rfl⟩
    dsimp only
    rw [← P.mul_shift, ← P.mul_shift, ← P.mul_sup]
    exact P.mul_mono le_rfl ((isGLB_apt ..).1 (Set.mem_range_self s))
  · refine (isLUB_apt ..).2 ?_
    rintro _ ⟨s,rfl⟩
    dsimp only
    rw [← P.mul_shift, ← P.mul_shift, ← P.mul_inf]
    exact P.mul_mono le_rfl ((isLUB_apt ..).1 (Set.mem_range_self s))

variable [MetricSpace Y] [BTMetric Y] [Flat Y] [Charted Z]
    {P : BT.Product X Y Z} {p : Y} {L A : ℝ} {b : G → ℝ → ℝ}
    {s : Sample G X Y}

lemma Sample.Extension.light_iff {t y} (h : Extension p L s t y)
    (hb : Funds L A b) (z : Z) (a d : ℝ) :
    s.light P p L b ≤ shift z (a + d*s.span) ↔
      ∀ v, s.axle P p t y v ≤ shift z (a + ∑ j, s.depths j * (d - b j v)) := by
  rw [light, ← h.shorten,
    pulse_interp _ _ h.pos h.le (hb.receipt_speed h.nonneg), pulse,
    mul_apt, ← pulse,
    pulse_le_iff _ _ (h.pos.trans_le h.le) ((hb.receipt_speed h.nonneg).mono h.le)]
  refine forall_congr' fun v => ?_
  rw [axle,P.mul_inf,P.mul_shift,shift_le_iff,shift_shift,receipt,mul_comm d]
  simp only [mul_sub,Finset.sum_sub_distrib, ← Finset.sum_mul, span]
  rw [sub_eq_add_neg,add_assoc]

lemma pathway_of_turn {src dst : Set (Sample G X Y)}
    (h : ∀ s ∈ dst, Turn P p L src s) :
    Pathway P p L A src dst := by
  intro b hb z a d hz s hs
  obtain ⟨t,y,hy,hprop⟩ := h s hs
  refine (hy.light_iff hb ..).mpr fun v => hprop v _ _ (fun j => d - b j v) ?_
  intro s' hs' y' hy'
  exact (hy'.light_iff hb ..).mp (hz s' hs') v

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
