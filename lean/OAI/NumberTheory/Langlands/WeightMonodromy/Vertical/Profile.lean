module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Upper
public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Layer
import OAI.NumberTheory.Langlands.BandBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.RayBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Masks
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Expense

/-!
# Surveys from meshes

Turn a mesh into a survey when masks are a sheet simultaneously at active places.
Supply shifts by segment translation, anchors from the error term in the Upper bound.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vertical

open Restr Incidence

variable {C : Ac} [Abel C] [Measured C] {V A G : Type} [Fintype V] [Fintype A]
  {D : Diagram C V A G} {W : World V A G}
  {L ι κ : Type} [Fintype ι] [Fintype κ]

structure Profile (s : Desk D W) (lab : G → L) (Q : Meshed L ι) : Prop where
  good : Q.Good
  uniform : UniformLabels lab
  fine : Q.Fine W.span
  sheet {v} : 0 < s.d v → W.Sheet v (mask lab Q)

namespace Profile

variable [Finite G] [Finite L] {s : Desk D W} {lab : G → L}
  {Q : Meshed L ι} (p : Profile s lab Q)

include p

omit [Finite G] in
theorem highOrd_nonneg : 0 ≤ Q.highOrd (width s.x) :=
  div_nonneg s.width p.good.toGood.horiz_pos.le

omit [Finite L] in
theorem mass_mask (w : ℝ) (z : Q.Vert) :
    mass w (mask lab Q z) = Q.breadth w z :=
  p.uniform.mass_mask p.good _ _

omit [Finite L] [Finite G] in
theorem left (z : Q.Vert) : (mask lab Q z).left = (Q.seg z).lo :=
  p.uniform.left_mask p.good _

omit [Finite L] [Finite G] in
theorem short (z : Q.Vert) : W.Short (mask lab Q z) :=
  (p.uniform.span_mask p.good z).le.trans (p.fine.seg_span z)

def survey : Survey s Q.Vert where
  w := Q.highOrd (width s.x)
  hw := p.highOrd_nonneg
  mask := mask lab Q
  short := p.short
  sheet := p.sheet
  total := by
    refine (Finset.sum_congr rfl fun z _ => p.mass_mask _ z).trans ?_
    rw [p.good.sum_breadth]
    exact p.good.toGood.highOrd_mul_horiz _

theorem vertex_eq (z : Q.Vert) :
    ((p.survey.split.map Prod.snd).block z) =
      vertex D W s.x s.a lab (Q.highOrd (width s.x)) Q s.d z :=
  p.survey.block_snd z

theorem le_vertex {t} (ht : s.d ≤ t) {H} (hx : width s.x = H) (z : Q.Vert) :
    (p.survey.split.map Prod.snd).block z ≤ vertex D W s.x s.a lab (Q.highOrd H) Q t z := by
  subst H
  rw [p.vertex_eq]
  exact s.valid.row_mono s.width p.highOrd_nonneg le_rfl le_rfl (p.short z) ht

theorem len_block {t : Scale} (hx : width s.x = t.H) (ha : W.degree s.a = t.d)
    (z : Q.Vert) :
    (len C).sb ((p.survey.split.map Prod.snd).block z) = Q.highMass t.vol z := by
  rw [p.survey.len_block_snd, p.good.highMass_eq]
  change W.degree s.a * mass (Q.highOrd (width s.x)) (mask lab Q z) = _
  rw [hx, ha, p.mass_mask]

theorem anchor {t : Scale} (ht : t.Valid) (hu : Upper D W lab t.R)
    (hx : width s.x = t.H) (ha : W.degree s.a = t.d)
    (h : t.High Q.toSide) (hq : Q.Quality t.R (1/16)) :
    p.survey.Anchor (t.R^52 * (Q.highOrd t.H)^2 * Real.exp Q.I.hi) := by
  intro b hb hb' I
  have hf : Affordable W t.R s.d := by
    refine ⟨s.nonneg, ?_⟩
    rw [s.dot, ha]
    exact ht.d_max.trans (Real.exp_le_exp.mpr (by linarith only [ht.large]))
  change (len C).sb (I.sup (vertex D W s.x b lab (Q.highOrd (width s.x)) Q s.d)) ≤
    W.degree b * (∑ z ∈ I, mass (Q.highOrd (width s.x)) (mask lab Q z)) + _
  rw [hx, Finset.sum_congr rfl fun z _ => p.mass_mask _ z]
  rw [ha] at hb'
  exact hu.high ht hx hb hb' hf h hq I

theorem slides (c : Cut s) {R : Meshed L κ} (p' : Profile s lab R)
    (σ : V → Q.Vert → R.Vert) {δ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (he : Q.horiz = R.horiz)
    (hs : ∀ v, 0 < s.d v → 0 ≤ W.L v ∧
      ∃ b : ℕ, 0 < b ∧ ∀ z,
        R.seg (σ v z) = (Q.seg z).shift (-(b * W.L v)) ∧
        ∀ g, lab ((W.frob v ^ b) g) = R.label (σ v z) ↔ lab g = Q.label z)
    (ht : ∀ v, 0 < s.d v →
      c.step * s.d v ≤ δ * Q.highOrd (width s.x) * (Real.exp R.I.lo * W.L v)) :
    c.Slides p.survey p'.survey σ δ where
  nonneg := hδ
  small := hδ'
  same := congrArg (width s.x / ·) he
  pair {v} hv z := by
    obtain ⟨b, hb, he⟩ := (hs v hv).2
    refine ⟨b, hb, ?_⟩
    change mask lab R _ = (mask lab Q _).shift _ _
    ext
    rw [Band.mem_shift, mem_mask, mem_mask, (he z).1, Seg.mem_shift, ← (he z).2,
      Equiv.apply_symm_apply]
  thin {v} hv z := (ht v hv).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ((p'.good.seg_le (σ v z)).1.trans (p'.left _).symm.le)) (hs v hv).1)
    (mul_nonneg hδ p.highOrd_nonneg))

end Profile

end OAI.NumberTheory.Langlands.WeightMonodromy.Vertical
