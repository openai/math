module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison.ExpressionReflection
import OAI.NumberTheory.Transcendence.Schanuel.CAT.LimitGeometry

/-!
# Extending distance comparison to admissible states

Dyadic pairing synchronizes finitely many admissible states and extends the comparison from polynomial expressions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison

open OAI.NumberTheory.Transcendence.Schanuel Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.Calibration Presentation Circuit Pairing

variable {p : Plan} {f : SelectedScales p} {P : OperatorAdmissibility f}
variable {X : Rack} {A : Type 1} {good : A → Prop}
  {D : PairedOperator f X → A → PairedOperator f X → A → f.I → ℝ}

private def Match (faithful : Prop) (ε d d' : ℝ) : Prop :=
  d' ≤ d + ε ∧ (faithful → d ≤ d' + ε)

/-- Partial interpretation sufficient for reflecting a finite list: distance comparison
is required if both operands belong to the list (but with *arbitrary* allowed
commands), to a specified tolerance. Equivariance holds throughout. -/
private structure Patch (P : OperatorAdmissibility f) (X : Rack) (A : Type 1) (good : A → Prop)
    (D : PairedOperator f X → A → PairedOperator f X → A → f.I → ℝ)
    (s : Finset A) (ε : ℝ) where
  Y : Type 1
  [metric : MetricSpace Y]
  [cat : CAT.Space Y]
  pt : PairedOperator f X → A → Y
  cmp {g h x y} : P.arc.ok g → P.arc.ok h → good x → good y → x ∈ s → y ∈ s →
    ∀ᶠ i in f.V, Match (P.same.ok g ∧ P.same.ok h) ε (D g x h y i) (dist (pt g x) (pt h y))
  equiv {g h g' h' x y} :
    P.arc.ok g → P.arc.ok h → P.arc.ok g' → P.arc.ok h' →
    (g⁻¹ * h).EventuallyEqLocal (g'⁻¹ * h') →
    dist (pt g x) (pt h y) = dist (pt g' x) (pt h' y)

attribute [local instance] Patch.metric Patch.cat

private lemma of_patch {o : A} (ho : good o)
    (bdd : ∀ g x, P.arc.ok g → good x → ∃ B, ∀ᶠ i in f.V, D g x 1 o i ≤ B)
    (patch : ∀ s ε, 0 < ε → Nonempty (Patch P X A good D s ε)) :
    Nonempty (Reflection.{1} P X A good D) := by
  classical
  let I := Finset A × ℕ
  let U := Ultrafilter.of (atTop (α := I))
  let r (i : I) : ℝ := 1 / (i.2 + 1 : ℝ)
  let R (i : I) := (patch i.1 (r i) (by unfold r; positivity)).some
  let go g x i := (R i).pt g x
  have big (s : Finset A) {ε : ℝ} (he : 0 < ε) :
      ∀ᶠ i in U, s ⊆ i.1 ∧ r i ≤ ε := by
    obtain ⟨n,hn⟩ := eventually_atTop.mp (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (ge_mem_nhds he))
    exact Ultrafilter.of_le _ ((eventually_ge_atTop (s,n)).mono fun _ hi => ⟨hi.1,hn _ hi.2⟩)
  have limits (g x) : ∃ y : CAT.UL U (go 1 o),
      P.arc.ok g → good x → CAT.UL.Lim (go g x) y := by
    by_cases h : P.arc.ok g ∧ good x
    · obtain ⟨B,hB⟩ := bdd g x h.1 h.2
      have near : CAT.UL.Near U (go g x) (go 1 o) := by
        refine ⟨B+1, (big {x,o} zero_lt_one).mono fun i hi => ?_⟩
        obtain ⟨_,b,c⟩ := (hB.and ((R i).cmp h.1 P.arc.one h.2 ho
          (hi.1 (by simp)) (hi.1 (by simp)))).exists
        exact c.1.trans (add_le_add b hi.2)
      exact ⟨_, fun _ _ => near.lim_pt⟩
    · exact ⟨CAT.UL.base _ _, fun hg hx => False.elim (h ⟨hg,hx⟩)⟩
  choose pt lim using limits
  have cmp {g h x y} (hg : P.arc.ok g) (hh : P.arc.ok h) (hx : good x) (hy : good y)
      {ε : ℝ} (he : 0 < ε) :
      ∀ᶠ i in f.V, Match (P.same.ok g ∧ P.same.ok h) ε
        (D g x h y i) (dist (pt g x) (pt h y)) := by
    obtain ⟨j, ⟨s,b⟩,c⟩ := ((big {x,y} (half_pos he)).and
      (((lim _ _ hg hx).dist (lim _ _ hh hy)).eventually
        (Metric.closedBall_mem_nhds _ (half_pos he)))).exists
    apply ((R j).cmp hg hh hx hy (s (by simp)) (s (by simp))).mono
    intro i h
    rw [Real.dist_eq, abs_le] at c
    unfold go at c
    exact ⟨by linarith only [h.1,c.1,b], fun k => by linarith only [h.2 k,c.2,b]⟩
  exact ⟨{
    Y := CAT.UL U (go 1 o)
    pt := pt
    contract := fun hg hh hx hy _ he => (cmp hg hh hx hy he).mono fun _ hi => hi.1
    detect := fun hg hh hx hy => Metric.tendsto_nhds.mpr fun ε he =>
      (cmp (P.incl hg) (P.incl hh) hx hy (half_pos he)).mono fun _ hi => by
        rw [Real.dist_eq, abs_lt]; constructor
        · linarith only [hi.1,he]
        · linarith only [hi.2 ⟨hg,hh⟩,he]
    equivariant := fun hg hh hk hl hx hy e =>
      tendsto_nhds_unique ((lim _ _ hg hx).dist (lim _ _ hh hy))
        (((lim _ _ hk hx).dist (lim _ _ hl hy)).congr fun i => ((R i).equiv hg hh hk hl e).symm)
  }⟩

variable {w : Waist p} {E : StateFamily f}

/-- Finite synchronization of cold pads. -/
private lemma pads {C : PairClass f w E} (sz : p.Sized X) {δ : ℝ} (hd : 0 < δ)
    (s : Finset (Family f E X)) :
    ∃ Y : Rack, p.Sized Y ∧ ∀ x ∈ s, C.Pairs X x → C.Thick δ (x.pack (.cold f E Y)) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨X,sz,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨Y,hy,t⟩ := ih
    by_cases h : C.Pairs X x
    · obtain ⟨Z,hz⟩ := h δ hd
      refine ⟨Y.prod Z, hy.prod hz.sized.snd, fun y m p => ?_⟩
      rw [← Family.pack_cold]
      rcases Finset.mem_insert.mp m with rfl|m
      · exact (hz.pad hy).assoc.tailSwap
      · exact ((t y m p).pad hz.sized.snd).assoc
    · refine ⟨Y,hy, fun y m p => ?_⟩
      rcases Finset.mem_insert.mp m with rfl|m
      · exact False.elim (h p)
      · exact t _ m p

variable [Sound] [HasCellAction] [Stabilize.{1,1}] [Disk.HasSystem] [HasInterchange]
variable {s : p.P} {θ : f.I → Phases} (e : Seats f E) (hf : f.Focus)

attribute [local irreducible] Term.interp

private lemma patch (proc : ExpressionDistanceComparison P w s θ) (sz : p.Sized X)
    (l : Finset (Family f E X)) (ε : ℝ) (he : 0 < ε) :
    Nonempty (Patch P X (Family f E X) ((exprPairs e w hf).Pairs X) (scene s θ) l ε) := by
  classical
  let δ := ε/3
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨Y,sy,t⟩ := pads (C := exprPairs e w hf) sz (half_pos hd) l
  have sources (x) : ∃ u : Expr f w (X.prod Y),
      x ∈ l → (exprPairs e w hf).Pairs X x → Shadow e u δ (x.pack (.cold f E Y)) := by
    by_cases h : x ∈ l ∧ (exprPairs e w hf).Pairs X x
    · obtain ⟨u,k⟩ := (t x h.1 h.2).shadow hd
      exact ⟨u, fun _ _ => k⟩
    · exact ⟨.base .., fun a b => False.elim (h ⟨a,b⟩)⟩
  choose u near using sources
  obtain ⟨R⟩ := proc _ (sz.prod sy)
  let pad (g : PairedOperator f X) := g.par (1 : PairedOperator f Y)
  have ok {g} (h : P.arc.ok g) : P.arc.ok (pad g) := P.arc.par h P.arc.one
  have cheap {g} (h : P.same.ok g) : P.same.ok (pad g) := P.same.par h P.same.one
  refine ⟨{
    Y := R.Y
    pt := fun g x => R.pt (pad g) (u x)
    equiv := fun hg hh hk hl h => R.equivariant
      (ok hg) (ok hh) (ok hk) (ok hl) trivial trivial (by
        simp only [pad, PairedOperator.inv_par, PairedOperator.par_mul_par]
        exact h.mono fun _ hi => hi.mono fun _ hb => by simp only [PairedOperator.loc_par,hb])
    cmp := ?_
  }⟩
  intro g h x y hg hh hx hy mx my
  let cap := expressionDistance s θ (pad g) (u x) (pad h) (u y)
  let d := dist (R.pt (pad g) (u x)) (R.pt (pad h) (u y))
  have r : ∀ᶠ i in f.V, Match (P.same.ok g ∧ P.same.ok h) δ (cap i) d := by
    have a : ∀ᶠ i in f.V, d ≤ cap i + δ := R.contract (ok hg) (ok hh) trivial trivial δ hd
    by_cases k : P.same.ok g ∧ P.same.ok h
    · have b : Tendsto cap f.V (𝓝 d) := R.detect (cheap k.1) (cheap k.2) trivial trivial
      exact (a.and (b.eventually (ge_mem_nhds (lt_add_of_pos_right _ hd)))).mono fun _ hi =>
        ⟨hi.1, fun _ => hi.2⟩
    · exact a.mono fun _ hi => ⟨hi, fun z => False.elim (k z)⟩
  filter_upwards [near _ mx hx, near _ my hy, r] with i a b k
  have c : dist (scene s θ g x h y i) (cap i) ≤ δ+δ := by
    have z := ((a s (θ i)).run ((pad g).arch i)).compare
      ((b s (θ i)).run ((pad h).arch i))
    rw [← Stable.pure_run, ← Stable.pure_run, Stable.dist_pure] at z
    simp only [pad, PairedOperator.arch_par, Family.pack] at z
    rw [run_par, run_par, dist_pack_right] at z
    exact z
  change Match _ ε _ d
  rw [Real.dist_eq, abs_le] at c
  have td : δ+δ+δ = ε := by unfold δ; ring
  exact ⟨by linarith only [k.1,c.1,td], fun j => by linarith only [k.2 j,c.2,td]⟩

include e
omit [HasInterchange] in
private lemma controlled : Controlled E := by
  intro X g hg
  obtain ⟨C,k⟩ := hg
  refine ⟨C, k.mono fun i hi s => ?_⟩
  exact (((e i s).on_cold _).run (g.arch i)).left_le ((e i s).on_cold _) |>.trans (by
    rw [add_zero, zero_add, ← Stable.pure_basePt, ← Stable.pure_run, Stable.dist_pure]
    apply ShiftedLattice.Strip.dist_le
    apply MatrixIso.strip_base
    · exact fun _ he => hi.mono fun b hb => hb.1.trans <| Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right he.le) (p.t_pos _ b).le)
    · exact fun _ he => hi.mono fun b hb => hb.2.trans <| Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right he.le) (p.t_pos _ b).le))

public lemma of_dyadic_pairs (b : (exprPairs e w hf).PairsDyadic) (proc : ExpressionDistanceComparison P w s θ) :
    DistanceComparison P ((exprPairs e w hf).closePairs b) s θ where
  controlled := controlled e
  foil Z sz := by
    let H := (exprPairs e w hf).closePairs b
    refine of_patch (H.cold sz) ?_ (patch e hf proc sz)
    intro g x hg hx
    obtain ⟨C,k⟩ := Controlled.bdd (H := H) (controlled e) hx (P.arc.bounded hg)
    exact ⟨C, k.mono fun i hi => by rw [scene, PairedOperator.arch_one, run_id]; exact hi s _⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.MetricComparison
