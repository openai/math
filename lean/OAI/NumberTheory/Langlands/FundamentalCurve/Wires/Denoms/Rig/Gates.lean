module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Rig.Division
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Workshop
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Seeds
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.ProfileRules

/-!
# Gates on charts

Singleseed placements; basic graph ideal operations and gate chains.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms

open _root_.CategoryTheory Shadow Context Function Scores Game
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {D : W.Denoms} (r : D.Rig) {c : Context G.Z}
  {a b U : Pattern G.Z}

namespace Rig

variable {p : Setoid (Fin 2)} {F : Pattern G.Z}

variable {X : W.C}

/-- A row of the given wire. -/
structure Slot (X : W.C) where
  i : r.P.I
  pos : 0 < W.size X
  eq : r.P.wire i = ⟨X, pos⟩

namespace Slot

variable {r}

abbrev word (t : r.Slot X) : r.P.Word := r.P.single ⟨X, t.pos⟩ t.i t.eq

abbrev move (t : r.Slot X) (q : r.P.Move) : r.Slot X :=
  ⟨q t.i, t.pos, (q.label _).trans t.eq⟩

abbrev put (t : r.Slot X) : Mor X X → r.m.R :=
  r.F.put t.word

theorem move_put (t : r.Slot X) (q : r.P.Move) (a) :
    r.m.move q (t.put a) = (t.move q).put a :=
  r.good.move t.word q a

theorem mem (t : r.Slot X) (a) : t.put a ∈ r.m.onWord {t.i} := by
  simpa only [word, Pool.Word.rows_single] using r.good.mem t.word a

theorem disjoint {Y} (t : r.Slot X) (u : r.Slot Y) (h : u.i ≠ t.i) :
    Disjoint t.word.rows u.word.rows := by simp [word, Ne.symm h]

end Slot

/-- Put an operator as seed on a fresh row of its wire. -/
theorem seed (h : 0 < W.size X) (a : c.Pose → Mor X X)
    (q : r.P.Move) (J : Finset r.P.I) :
    ∃ t : r.Slot X, q t.i ∉ J ∧
      (r.g.stage c).Accepted (fun x => t.put (a x)) := by
  classical
  obtain ⟨i, hi, _⟩ := r.P.fresh_finset ∅ ⟨X, h⟩
  let t : r.Slot X := ⟨i, h, hi⟩
  let S : Seeds (fun _ : c.Pose => r.m) t.i :=
    Seeds.single (fun x y => t.put (a x) = y)
      (by rintro x _ rfl; exact t.mem _)
      (by rintro _ _ _ rfl rfl; exact Commute.refl _)
  obtain ⟨p, k, _, e⟩ := (r.g.stage c).move_seeds S _
    (Pool.finite_small (J.preimage q q.injective.injOn))
  refine ⟨t.move p, fun hx => k (Finset.mem_preimage.mpr hx), {p t.i},
    fun x => Stage.accept_of_seed ?_⟩
  simpa only [Finset.map_singleton, Place.emb_apply, t.move_put] using e x _ _ ⟨rfl, rfl⟩

theorem denom_put {d : G.Z → G.Z → Mor X X} (h : D.Has U d) (t : r.Slot X) :
    r.g.Denom U (fun x y => t.put (d x y)) :=
  .inr ⟨_, le_rfl, t.word, d, h, fun _ _ => rfl⟩

variable [W.Laws] [D.Laws] [G.LambdaRules] [A.Top]

theorem op_strict (f : (r.pairStage p).Chart) (x y) :
    r.s.Strict (r.g.op₂ f x y) :=
  r.operators.strict f _

theorem soft_mul {f g : (r.pairStage p).Chart}
    (hf : G.Soft r.s.nu a (r.g.op₂ f))
    (hg : G.Soft r.s.nu b (r.g.op₂ g)) :
    G.Soft r.s.nu (a + b) (r.g.op₂ (f * g)) := by
  obtain ⟨_, e, t⟩ := hf
  obtain ⟨_, d, u⟩ := hg
  refine ⟨_, e.add d, fun x y => ?_⟩
  unfold op₂; rw [map_mul]
  exact r.s.mul.testsAt (r.op_strict f x y).rat (r.op_strict g x y).rat (t x y) (u x y)

theorem soft_zero (f : (r.pairStage p).Chart) :
    G.Soft r.s.nu 0 (r.g.op₂ f) :=
  ⟨_, Pattern.zero_envelope, fun x y => (r.op_strict f x y).testsAt⟩

theorem mem {f : (r.pairStage p).Chart} :
    f ∈ r.g.graphIdeal p a ↔ G.Soft r.s.nu a (r.g.op₂ f) := by
  refine ⟨fun h => ?_, r.g.mem_graphIdeal⟩
  induction h using Submodule.span_induction with
  | mem x h => exact h
  | zero =>
    obtain ⟨_, e⟩ := a.exists_envelope
    exact ⟨_, e, fun _ _ => by unfold op₂; rw [map_zero]; exact r.s.testsAt_zero ..⟩
  | add x y _ _ hx hy =>
    obtain ⟨_, e, t⟩ := hx
    obtain ⟨_, d, u⟩ := hy
    obtain ⟨_, k, l, m⟩ := e.inter d
    refine ⟨_, k, fun i j => ?_⟩
    unfold op₂; rw [map_add]
    exact testsAt_add (r.op_strict x i j).rat (r.op_strict y i j).rat
      (t.mono l.le.2 _ _) (u.mono m.le.2 _ _)
  | smul x y _ h => simpa using r.soft_mul (r.soft_zero x) h

theorem zero (p) : r.g.graphIdeal p 0 = ⊤ :=
  top_unique (fun f _ => r.mem.mpr (r.soft_zero f))

theorem envelope {f} (hf : f ∈ r.g.graphIdeal p a) :
    ∃ F, a.Envelope F ∧ f ∈ r.g.graphIdeal p F :=
  let ⟨_, e, t⟩ := r.mem.mp hf
  let ⟨_, d, k⟩ := e.exists_between
  ⟨_, d, r.mem.mpr ⟨_, k, t⟩⟩

open scoped NNReal

theorem smul {f} {s : ℝ≥0} (hf : f ∈ r.g.graphIdeal p (s • a)) :
    ∃ u : ℝ≥0, s < u ∧ f ∈ r.g.graphIdeal p (u • a) :=
  let ⟨_, e, t⟩ := r.mem.mp hf
  let ⟨_, h, k⟩ := e.exists_gt_smul
  ⟨_, h, r.mem.mpr ⟨_, k, t⟩⟩

theorem dvd [W.AmpPack] {d : (r.pairStage p).Chart}
    (h : r.g.Gate F U d) (f) (hf : f ∈ r.g.graphIdeal p U) : d ∣ f :=
  let ⟨_, e, _⟩ := r.division_chart h.denom (r.mem.mp hf)
  ⟨_, e.symm⟩

theorem place_gate (p) (g : D.Gate F U)
    (q : r.P.Move) (J : Finset r.P.I) :
    ∃ (t : r.Slot g.X) (d : (r.pairStage p).Chart), q t.i ∉ J ∧
      r.g.op₂ d = (fun x y => t.put (g.op x y)) ∧
      G.Tests r.s.nu F (r.g.op₂ d) := by
  obtain ⟨t, h, a⟩ := r.seed (c := two G.Z p) g.pos (fun x => g.op (x 0) (x 1)) q J
  have b : D.Binary p g.op := g.has.binary p
  obtain ⟨d, e⟩ := ((r.back_put t.word b).seen a).chart
  have k : r.g.op₂ d = _ := funext (fun x => funext (fun y =>
    show r.g.op₂ d x y = t.put (g.op x y) from e ![x, y]))
  refine ⟨t, d, h, k, ?_⟩
  rw [k]
  exact ((r.embed t.word).tests (f := g.op) (fun x y => b.rat ![x, y])).mpr g.tests

variable [D.Workshop] [Pattern.CylRules G.K]

theorem exists_gate (p) (hf : F.IsCutoff) (e : F.Envelope U) :
    ∃ d : (r.pairStage p).Chart, r.g.Gate F U d := by
  by_cases z : F = 0
  · subst F
    exact ⟨1, hf, e, (r.soft_zero 1).tests, .inl (funext (fun _ => funext (fun _ => map_one _)))⟩
  obtain ⟨_, p₁, k, l⟩ := e.profile_between
  obtain ⟨_, p₂, a, b⟩ := l.profile_between
  obtain ⟨g⟩ := Workshop.gate (D := D) p₁ a.margin p₂ ((k.trans a).ne_zero z)
  obtain ⟨t, d, _, eq, h⟩ := r.place_gate p g 1 ∅
  refine ⟨d, hf, e, h.mono k.le.2, ?_⟩
  rw [eq]
  exact r.denom_mono (r.denom_put g.has t) b.le

theorem chain (p a) : Nonempty (r.g.Chain p a) := by
  obtain ⟨F, h⟩ := a.exists_tightens
  choose d hd using fun n : ℕ => r.exists_gate p (h.envelope (2 * n + 1)).cutoff
    ⟨(h.envelope (2 * n)).cutoff, h.step _⟩
  refine ⟨⟨d, _, _, hd, fun n => (h.envelope _).margin, fun n => h.margin (by omega), ?_⟩⟩
  exact (h.subseq (s := fun n => 2 * n) (by intro _ _ _; dsimp; omega)).cofinal

theorem add [W.AmpPack] (p a b) :
    r.g.graphIdeal p (a + b) = r.g.graphIdeal p a * r.g.graphIdeal p b := by
  refine le_antisymm ?_ (Ideal.mul_le.mpr (fun _ hf _ hg =>
    r.mem.mpr (r.soft_mul (r.mem.mp hf) (r.mem.mp hg))))
  intro f hf
  obtain ⟨F, e, t⟩ := r.mem.mp hf
  obtain ⟨U, V, u, v, w⟩ := e.split_add
  obtain ⟨_, d, k⟩ := u.exists_between
  obtain ⟨g, h⟩ := r.exists_gate p d.cutoff k
  have m : U ≤ U + V := le_add_of_nonneg_right V.zero_le
  obtain ⟨q, hq, j⟩ := r.division_chart h.denom (f := f) ⟨_, w.of_le m, t⟩
  rw [← hq]
  refine Ideal.mul_mem_mul (r.mem.mpr ⟨_, d, h.tests⟩) (r.mem.mpr ⟨_, v, fun x y => ?_⟩)
  exact r.pays_test h.denom (r.op_strict f _ _).rat (t.mono w.le.2 x y)
    (fun hx => (t _ _).zero ((U.nonneg _).trans_lt ((w.of_le m).margin _ hx))) (j x y)

end Rig
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
