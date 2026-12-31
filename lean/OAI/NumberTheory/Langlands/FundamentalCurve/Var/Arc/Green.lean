module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Arc.Free

/-!
# Covariance and positivity under structural operations
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F G : N} {A : Shape}

namespace Arc

variable (D)

lemma green_hop (i : m.Emb n) (h : D.Green n) : D.Green m := by
  refine ⟨fun k => ?_, D.L.base_hop i h.pd⟩
  have t := h.spread (i.p k)
  rw [Meter.tags, i.p.lab] at t
  exact t

lemma green_take (c : Loom D.P m.A) :
    D.Green (m.take c) ↔ D.Green m ∧ D.L.AllSpread c ∧
      M.PD (M.resp (D.L.cov m) (D.L.queries c)) := by
  constructor
  · intro h
    have t := h.pd
    rw [D.L.queries_take] at t
    exact ⟨D.green_hop (.take ..) h, fun k => h.spread (.inr k), t.next⟩
  · rintro ⟨hm, hc, hr⟩
    refine ⟨?_, ?_⟩
    · rintro (k|k)
      · exact hm.spread k
      · exact hc k
    · rw [D.L.queries_take, M.basePD_fromCols]
      exact ⟨hm.pd, hr⟩

lemma green_panel (A : Shape) : D.Green (Panel D.P A) := by
  refine ⟨fun k => Empty.elim k, ?_⟩
  erw [D.L.queries_one]
  exact M.basePD_zero

lemma green_pair (hm : D.Green m) (hn : D.Green n) : D.Green (m.pair n) := by
  refine ⟨?_, D.L.base_pair.mpr ⟨hm.pd, hn.pd⟩⟩
  rintro (k|k)
  · exact hm.spread k
  · exact hn.spread k

lemma cov_pd (i : m.Emb n) (h : D.Green n) : M.PD (D.cov i) :=
  h.pd.cov.submatrix i.a.injective

lemma cov_iso (i : m.Emb n) (u : n.Iso d) :
    D.cov (i.trans u.emb) = D.cov i :=
  congrArg (·.submatrix i.a i.a) (D.L.fullCov_iso u)

lemma cov_take {c : Loom D.P m.A} (h : D.Green (m.take c)) :
    D.L.cov (m.take c) = M.install (D.L.cov m) (D.L.queries c) := by
  have hp := h.pd
  rw [D.L.queries_take] at hp
  rw [Meter.cov, D.L.queries_take]
  exact hp.fullCov_fromCols

lemma resp_shift (i : m.Emb n) (c : Loom D.P m.A) :
    M.resp (D.L.cov n) (D.L.queries (shiftL i.a c)) =
      M.resp (D.cov i) (D.L.queries c) := by
  rw [cov, M.resp_submatrix, D.L.queries_shiftL]

lemma green_add (i : m.Emb n) (c : Loom D.P m.A) :
    D.Green (n.take (shiftL i.a c)) ↔ D.Green n ∧ D.L.AllSpread c ∧
      M.PD (M.resp (D.cov i) (D.L.queries c)) := by
  rw [D.green_take, D.resp_shift]
  rfl

lemma cov_add (i : m.Emb n) (c : Loom D.P m.A) (h : D.Green (n.take (shiftL i.a c))) :
    D.cov (i.add c) = M.install (D.cov i) (D.L.queries c) := by
  rw [cov, cov, M.install_submatrix, D.cov_take h, D.L.queries_shiftL]

lemma cov_trans (i : m.Emb n) (j : n.Emb d) :
    D.cov (i.trans j) = (D.cov j).submatrix i.a i.a := rfl

variable {D}

lemma At.restrict {i : m.Emb n} {j : n.Emb d} {Y}
    (h : D.At j Y) (hi : D.Free i) : D.At (i.trans j) (Y.submatrix i.a i.a) :=
  ⟨h.green, hi.trans h.free, by rw [D.cov_trans, h.cov]⟩

lemma At.add {i : m.Emb n} {X} (h : D.At i X) {c : Loom D.P m.A}
    (hc : D.L.AllSpread c) (hr : M.PD (M.resp X (D.L.queries c))) :
    D.At (i.add c) (M.install X (D.L.queries c)) := by
  rw [← h.cov] at hr ⊢
  have g := (D.green_add i c).mpr ⟨h.green, hc, hr⟩
  exact ⟨g, (D.free_add i c).mpr h.free, D.cov_add i c g⟩

variable (D)

lemma at_iso (i : m.Emb n) (u : n.Iso d) (X) : D.At (i.trans u.emb) X ↔ D.At i X :=
  ⟨fun h => ⟨D.green_hop u.emb h.green, h.free.left, (D.cov_iso i u).symm.trans h.cov⟩,
   fun h => ⟨D.green_hop u.symm.emb h.green, h.free.trans (D.free_iso _),
     (D.cov_iso i u).trans h.cov⟩⟩

lemma legal_panel (X : M.Sq A.pos) : D.Legal (Panel D.P A) X ↔ M.PD (X - M.eye _) := by
  constructor
  · exact fun h => h.margin.gt_eye
  · intro h
    refine ⟨(D.green_panel A).spread, ?_⟩
    erw [D.L.queries_one]
    exact M.margin_zero.mpr h

variable {D}

lemma Legal.at_fill {X} (h : D.Legal m X) (i : (Panel D.P m.A).Emb n) :
    D.At (.fill m i) X ↔ D.At i (M.undo X (D.L.queries m.pins)) := by
  constructor
  · intro ha
    obtain ⟨gn, _, r⟩ := (D.green_add i m.pins).mp ha.green
    refine ⟨gn, (D.free_fill i).mp ha.free, ?_⟩
    rw [show X = _ from ha.cov.symm.trans (D.cov_add i m.pins ha.green)]
    exact ((D.cov_pd i gn).undo_install r).symm
  · intro ha
    have t := ha.add h.spread (h.margin.pd.resp_undo _)
    erw [h.margin.pd.install_undo] at t
    exact ⟨t.green, (D.free_fill i).mpr ha.free, t.cov⟩

lemma Legal.add {X} (h : D.Legal m X) {c : Loom D.P m.A}
    (hc : D.L.AllSpread c) (hr : M.PD (M.resp X (D.L.queries c))) :
    D.Legal (m.take c) (M.install X (D.L.queries c)) := by
  constructor
  · rintro (k|k)
    · exact h.spread k
    · exact hc k
  · rw [D.L.queries_take]
    exact h.margin.install hr

lemma Legal.green {X} (h : D.Legal m X) : D.Green m :=
  ⟨h.spread, h.margin.base⟩

lemma Legal.restrict (i : m.Emb n) {Y} (h : D.Legal n Y) :
    D.Legal m (Y.submatrix i.a i.a) := by
  induction i using Machine.Emb.induction with
  | iso u =>
    have g := D.green_hop u.emb h.green
    refine ⟨g.spread, g.pd, ?_⟩
    rw [← D.L.fullCov_iso u]
    exact h.margin.diff.submatrix u.a.injective
  | panel m A =>
    let i := Machine.Emb.left m (Panel D.P A)
    have g := D.green_hop i h.green
    refine ⟨g.spread, g.pd, ?_⟩
    have eq : (D.L.cov (m.pair (Panel D.P A))).submatrix i.a i.a = _ :=
      (congrArg (·.submatrix i.a i.a)
        (D.L.fullCov_pair g.pd (D.green_panel A).pd)).trans (M.attach_inl_inl ..)
    rw [← eq]
    exact h.margin.diff.submatrix i.a.injective
  | leaf m x =>
    have t := h.margin
    rw [D.L.queries_take] at t
    exact ⟨fun k => h.spread (.inl k), t.left⟩
  | transitive i j hi hj => exact hi (hj h)

lemma Legal.mono {X Y} (h : D.Legal m X) (hy : M.PSD (Y - X)) : D.Legal m Y :=
  ⟨h.spread, h.margin.mono hy⟩

end Arc
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
