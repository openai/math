module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Screen

/-!
# Setup: scene limits of the paid incidence experiment

Take the scene limit separately for each layer.
Its endpoints rectangle probabilities are computed exactly by the
layer increment of paid information on a low marker cell. Flatness
forces approximate independence by optimization.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open ArithmeticIntersections
open scoped Ac ComplexConjugate

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {s : Signal}
  [LengthComplete R.G]
  {A : Type} [PartialOrder A] [BoundedOrder A] {r : Ruler A}
  {w : Paint r Trial} {q : Probe L} {t : SlotTape R L Trial} {I : A → t.base.Cut}
  {e : Echoes} {B : Box L}

namespace Studied

open Probability.Langlands

variable (g : Studied w t q P s I)
include g

private theorem limit_rect (hb : B.mass < t.width)
    {y : Probe.Index → Paint r (Outcome e.k)}
    (ey : ∀ᶠ i in q.flt, Screen w t q P s I e B i (y i))
    (l : Layer A) {τ}
    (lim : LawLimit (fun i => (y i).law l) q.flt τ)
    (c : Cloudlet e.δ s.μ (w.law l) τ)
    {u v : Set Trial} (hu : MeasurableSet u) (hv : MeasurableSet v) :
    τ.real (endpoints ⁻¹' (u ×ˢ v)) =
      r.slope (fun x => t.info q u (I x ⊓ (t.mark B).cell v) / B.mass) l := by
  have f x : Tendsto (fun i => ((y i).mass x).real (endpoints ⁻¹' (u ×ˢ v))) q.flt
      (𝓝 (t.info q u (I x ⊓ (t.mark B).cell v) / B.mass)) :=
    ((g.informed.sampleInc_limit (g.coat.optic x) hb hu hv).div
      (g.probe.mass_batch g.horizon B) B.mass_pos.ne').congr'
        (ey.mono fun _ z => (z.rect x hu hv).symm)
  exact tendsto_nhds_unique (c.rect_fixed (ey.mono fun _ z => z.cloud l) lim hu hv)
    ((((f l.hi).sub (f l.lo)).div_const (r.width l)).congr fun i =>
      ((y i).real l (endsCt.measurable (hu.prod hv))).symm)


private theorem flat
    {u : Set Trial} (hu : MeasurableSet u) {η} {l : Layer A}
    (h : r.Flat (fun x => (w.mass x).real u) η l)
    (J : t.base.Cut) :
    let m := (w.law l).real u
    let n := Delta.net (t.info q u) m
    n (I l.hi ⊓ J) - n (I l.lo ⊓ J) ≤ r.width l * η := by
  intro m n
  have gain := g.informed.gain u
  let i := I l.lo
  let j := I l.hi
  have ij : i ≤ j := g.coat.mono l.lt.le
  obtain ⟨x,hx,hopt⟩ := g.optimal l hu m
  calc
    n (j ⊓ J) - n (i ⊓ J) ≤ n (i ⊔ j ⊓ J) - n i := by
      suffices n i + n (j ⊓ J) ≤ n (i ⊔ j ⊓ J) + n (i ⊓ J) by linarith only [this]
      simpa only [← inf_assoc,inf_eq_left.mpr ij] using gain.net_supermod m i (j ⊓ J)
    _ ≤ n (I x) - n i := by
      rw [hopt]
      exact sub_le_sub_right (gain.net_le_opt ⟨le_sup_left,sup_le ij inf_le_left⟩ m) _
    _ ≤ _ := by
      unfold n i Delta.net
      rw [g.coat.rk_eq,g.coat.rk_eq,g.unit, ← g.mass _ hu, ← g.mass _ hu]
      unfold m
      rw [w.real l hu]
      linarith only [h x hx]


private theorem flat_bound (hb : B.mass < t.width)
    {u v : Set Trial} (hu : MeasurableSet u) (hv : MeasurableSet v)
    {ε} {l : Layer A} (h : r.Flat (fun x => (w.mass x).real u) (B.mass * ε) l) :
    r.slope (fun x => t.info q u (I x ⊓ (t.mark B).cell v) / B.mass) l ≤
      (w.law l).real u * (w.law l).real v + ε := by
  have k := g.flat hu h ((t.mark B).cell v)
  dsimp only [Delta.net] at k
  rw [g.coat.cell _ hb hv,g.coat.cell _ hb hv] at k
  rw [w.real l hv]
  unfold Ruler.slope
  have b := B.mass_pos
  have d := r.width_pos l
  field_simp
  linarith only [k]

omit g in
private theorem select {ι X : Type*} {f : Filter ι} [f.NeBot]
    {p : ι → X → Prop} (h : ∀ᶠ i in f, ∃ x, p i x) :
    ∃ y : ι → X, ∀ᶠ i in f, p i (y i) := by
  obtain ⟨_,x,_⟩ := h.exists
  have : Nonempty X := ⟨x⟩
  obtain ⟨S,hS,t⟩ := eventually_iff_exists_mem.mp h
  choose! y hy using t
  exact ⟨y, eventually_iff_exists_mem.mpr ⟨S,hS,hy⟩⟩


theorem scenes [Arith.Excess R] [Arith.IsDense R]
    (sv : s.Valid) (sp : s.FiniteSpectrum) (hb : B.mass < t.width) :
    HasScenes s w := by
  obtain ⟨e,ev⟩ := Echoes.available sv sp
  obtain ⟨y,ey⟩ := select (g.screen sv ev hb)
  obtain ⟨a,_,ct,et⟩ := responses_limit sv g.probe g.horizon B
  have one l : ∃ τ, LawLimit (fun i => (y i).law l) q.flt τ ∧
      Cloudlet e.δ s.μ (w.law l) τ :=
    Cloudlet.limit ct (isTightMeasureSet_singleton (μ := w.law l)) (by
      filter_upwards [et,ey] with i p z
      exact ⟨p,rfl,z.cloud l⟩) a (LawLimit.const (w.law l))
  choose τ lim c using one
  refine ⟨_,τ,g.unitSeconds.int,⟨_,e.pos,fun l => (c l).scene⟩,?_,?_⟩
  · intro ε hp
    filter_upwards [g.calibrated.accurate ε hp] with n h
    exact Paint.budget_limit y lim (isOpen_bad ..) (ey.mono fun _ z => z.accurate n ε h)
  · intro u v hu hv ε hp
    refine ⟨_, mul_pos B.mass_pos hp,fun l h => ?_⟩
    rw [g.limit_rect hb ey l (lim l) (c l) hu hv]
    exact g.flat_bound hb hu hv h

end Studied

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector
