module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Green
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Bridge

/-!
# Covariance bridges at panels

Given free states and a common strict upper bound Z of their
displayed covariances, we make a third free state at Z; it
amalgamates separately with each of the two into free states likewise
at Z. This is the matrix lemma applied after arranging joint
independence by enlarging anchor sets.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F G : N} {A : Shape}

variable {B s : Shape}

lemma unite (f : A.pos ↪ B.pos) (g : A.pos ↪ s.pos) :
    ∃ R : Shape, ∃ p : B.pos ↪ R.pos, ∃ q : s.pos ↪ R.pos,
      f.trans p = g.trans q ∧ ∀ a b, p a = q b → ∃ i, g i = b := by
  obtain ⟨X, σ, rfl⟩ := shapeSplit g
  let k : (A.pair X).pos ↪ (B.pair X).pos :=
    ⟨Sum.map f id, Sum.map_injective.mpr ⟨f.injective, Function.injective_id⟩⟩
  refine ⟨_, fstA B X, σ.symm.toEmbedding.trans k, Function.Embedding.ext (fun i => ?_), ?_⟩
  · exact congrArg k (σ.symm_apply_apply (.inl i)).symm
  · intro a b h
    obtain ⟨j, rfl⟩ := σ.surjective b
    change _ = k (σ.symm (σ j)) at h
    rw [σ.symm_apply_apply] at h
    cases j with
    | inl i => exact ⟨i, rfl⟩
    | inr => cases h

namespace Arc
variable (D)

lemma spread_queries (q : M.Rect A.pos s.pos) :
    ∃ l : s.pos → Plug D.P A, D.L.AllSpread ⟨s,l⟩ ∧ D.L.queries ⟨s,l⟩ = q := by
  choose l hl using fun i => D.meter.realize (q.submatrix id (fun _ => i)) (tUnit N)
    (by rw [len_tUnit]; exact zero_lt_one)
  refine ⟨l, fun i => (hl i).1, Matrix.ext fun a i => ?_⟩
  exact congrArg (fun x => x a ()) (hl i).2.1

lemma at_panel (i : (Panel D.P A).Emb m) (X) :
    D.At i X ↔ D.L.AllSpread m.pins ∧ M.Realizes i.a (D.L.queries m.pins) X := by
  constructor
  · intro h
    exact ⟨h.green.spread, h.green.pd, (D.free_panel i).mp h.free, h.cov⟩
  · rintro ⟨g, h⟩
    exact ⟨⟨g, h.base⟩, (D.free_panel i).mpr h.independent, h.display⟩

lemma panel_exists {X : M.Sq A.pos} (hx : M.PD (X - M.eye _)) :
    ∃ m, ∃ i : (Panel D.P A).Emb m, D.At i X := by
  obtain ⟨q, h⟩ := ModeAlg.exists_realization hx
  obtain ⟨l, hl, rfl⟩ := D.spread_queries (A := A.pair A) q
  exact ⟨⟨_, ⟨A,l⟩⟩, .ofPanel _ (fstA A A), (D.at_panel ..).mpr ⟨hl, h⟩⟩

/-- Two states embed into one at Z. -/
def Span (i : (Panel D.P A).Emb m) (j : (Panel D.P A).Emb n) (Z : M.Sq A.pos) : Prop :=
  ∃ d, ∃ p : m.Emb d, ∃ q : n.Emb d, i.trans p = j.trans q ∧ D.At (i.trans p) Z

private lemma span_of (i : (Panel D.P A).Emb m) (j : (Panel D.P A).Emb n)
    (p : m.A.pos ↪ B.pos) (r : B.pos ↪ n.A.pos) (f : A.pos ↪ B.pos)
    (e : i.a.trans p = f) (e' : f.trans r = j.a)
    (sm : D.L.AllSpread m.pins) (sn : D.L.AllSpread n.pins) {Z}
    (h : M.Realizes (r ∘ f)
      (fromCols (M.entry r * (M.entry p * D.L.queries m.pins)) (D.L.queries n.pins)) Z) :
    D.Span i j Z := by
  subst f
  let s := p.trans r
  refine ⟨(m.grow s).take n.pins, ⟨s, .inl ..⟩, ⟨.refl _, .inr ..⟩,
    Machine.Emb.panel_ext e', (D.at_panel ..).mpr ⟨?_, ?_⟩⟩
  · rintro (k|k)
    · exact sm k
    · exact sn k
  · rw [D.L.queries_take]
    rw [← Matrix.mul_assoc, M.entry_mul_entry] at h
    change M.Realizes _ (fromCols (D.L.queries (shiftL ..)) _) _
    rw [D.L.queries_shiftL]
    exact h

private lemma lift_realizes (i : (Panel D.P A).Emb m) {X} (hi : D.At i X)
    (p : m.A.pos ↪ B.pos) :
    M.Realizes (i.a.trans p) (M.entry p * D.L.queries m.pins) X := by
  obtain ⟨-, b, w, hx⟩ := (D.at_panel i X).mp hi
  exact ⟨b.isometry (M.entry_isometry p.injective), w.anchors p.injective,
    (congrArg (·.submatrix i.a i.a) (b.fullCov_entry p.injective)).trans hx⟩

theorem bridge {i : (Panel D.P A).Emb m} {j : (Panel D.P A).Emb n}
    {X Y Z} (hi : D.At i X) (hj : D.At j Y) (hx : M.PD (Z-X)) (hy : M.PD (Z-Y)) :
    ∃ d, ∃ k : (Panel D.P A).Emb d, D.At k Z ∧ D.Span i k Z ∧ D.Span j k Z := by
  obtain ⟨B, p, q, e, h⟩ := unite i.a j.a
  have u := lift_realizes D i hi p
  have v := lift_realizes D j hj q
  rw [← e] at v
  have joint := ((D.free_panel _).mp hi.free).amalgamate ((D.free_panel _).mp hj.free)
    p.injective q.injective h
  obtain ⟨b, hb, hu, hv⟩ := ModeAlg.exists_bridge (i.a.trans p).injective joint u.base v.base
    (by rw [u.display]; exact hx) (by rw [v.display]; exact hy)
  obtain ⟨l, hl, rfl⟩ := D.spread_queries (A := B.pair A) b
  let f := i.a.trans p
  let r := fstA B A
  exact ⟨⟨_, ⟨A,l⟩⟩, .ofPanel _ (f.trans r), (D.at_panel ..).mpr ⟨hl, hb⟩,
    span_of D i _ p r f rfl rfl hi.green.spread hl hu,
    span_of D j _ q r f e.symm rfl hj.green.spread hl hv⟩

lemma raise {i : (Panel D.P A).Emb m} {X Y} (hi : D.At i X) (h : M.PD (Y-X)) :
    ∃ d, ∃ p : m.Emb d, D.At (i.trans p) Y := by
  obtain ⟨_, _, -, ⟨d, p, _, -, g⟩, -⟩ := D.bridge hi hi h h
  exact ⟨d, p, g⟩

lemma exists_at {X} (hx : D.Legal m X) : ∃ n, ∃ i : m.Emb n, D.At i X := by
  obtain ⟨_, i, hi⟩ := D.panel_exists hx.margin.undo_gt_eye
  exact ⟨_, .fill m i, (hx.at_fill i).mpr hi⟩

lemma strict {X Y} (hx : D.Legal m X) (hy : D.Legal m Y) (h : M.PD (Y-X)) :
    ∃ n d, ∃ i : m.Emb n, ∃ e : n.Emb d, D.At i X ∧ D.At (i.trans e) Y := by
  obtain ⟨_, i, hi⟩ := D.panel_exists hx.margin.undo_gt_eye
  obtain ⟨_, p, hp⟩ := D.raise hi ((hx.margin.pd.undo_strict_iff hy.margin.pd _).mpr h)
  refine ⟨_, _, .fill m i, p.add _, (hx.at_fill _).mpr hi, ?_⟩
  rw [Machine.Emb.fill_trans]
  exact (hy.at_fill _).mpr hp

end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
