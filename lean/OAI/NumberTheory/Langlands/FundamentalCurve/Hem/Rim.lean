module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hem.Uniform

/-! Filling in normalized trial lengths at the rim. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hem

open ArithmeticIntersections Arith Watch Filter Topology
open scoped unitInterval

variable {R S : Arith} {A W : Type*} [TopologicalSpace W]
  {C : Ac.{0}} {V : C → Type} {J : Type} {X : C}

structure Rim (j : A → W) (q : A → Shot R S) (F : AF C R.B) (t : PPTrial V J X) where
  curve : W × (Inputs F V × (J → I)) → ℝ
  continuous : Continuous curve
  length (a y μ) : curve (j a, y, μ) = (q a).obs F t y μ
  edge (w) (P : PointFunctor R) (h : Aim (comap j (𝓝 w)) q P.point) (y) (hy : Rational F y)
      (μ) (s : Stops) (fit : s.Fits μ) :
    curve (w, y, μ) = s.total μ (pointPrice F t P y)

variable {j : A → W}

theorem rim [TopologicalSpace A] [RankQuotients.{0}] [ChamberGrade] [EvalRank]
    [RangeAPI] [TraceKit S] [∀ v : S.Place, v.canSpec.Good] [R.IsDense] [Finite J]
    (h : IsDenseInducing j) (q : A → Shot R S)
    (cover : ∀ w, (∃ a, j a = w) ∨ ∃ x, Aim (comap j (𝓝 w)) q x)
    (F : AF C R.B) (t : PPTrial V J X)
    (interior : ∀ y μ, Continuous fun a => (q a).obs F t y μ) :
    Nonempty (Rim j q F t) := by
  have inside (a y μ) : Tendsto (fun i => (q i).obs F t y μ)
      (comap j (𝓝 (j a))) (𝓝 ((q a).obs F t y μ)) := by
    rw [← h.toIsInducing.nhds_eq_comap]
    exact (interior y μ).tendsto a
  have := h.comap_nhds_neBot
  obtain ⟨f, c, g⟩ := extend_obs F t h q (by
    intro w y μ hy
    rcases cover w with ⟨a, rfl⟩ | ⟨x, hx⟩
    · exact ⟨_, inside a y μ⟩
    · obtain ⟨s, fit⟩ := Stops.exists_fit μ
      rw [← x.rep_point] at hx
      exact ⟨_, hx.limit F t y hy μ s fit⟩)
  exact ⟨⟨f, c, fun a y μ => tendsto_nhds_unique (g _ _ _) (inside a y μ),
    fun w _ k y hy μ s fit => tendsto_nhds_unique (g w y μ) (k.limit F t y hy μ s fit)⟩⟩

variable {q : A → Shot R S} {F : AF C R.B} {t : PPTrial V J X}
  (r : Rim j q F t) {w : W}

lemma Rim.binary_eq (P : PointFunctor R) (h : Aim (comap j (𝓝 w)) q P.point)
    (y) (hy : Rational F y) (c) :
    r.curve (w, y, binary c) = pointPrice F t P y c := by
  rw [r.edge w P h y hy _ _ (Stops.single_fits c), Stops.single_total]

lemma Rim.boundary [R.IsDense] {x : Point R} (h : Aim (comap j (𝓝 w)) q x)
    {z : W} (k : Aim (comap j (𝓝 z)) q x) (y μ) (s : Stops) (fit : s.Fits μ) :
    r.curve (w, y, μ) = s.total μ (fun c => r.curve (z, y, binary c)) := by
  rw [← x.rep_point] at h k
  have ct (w μ) : Continuous fun y => r.curve (w, y, μ) :=
    r.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have ct' : Continuous fun y => s.total μ (fun c => r.curve (z, y, binary c)) :=
    continuous_finsetSum _ fun _ _ => continuous_const.mul (ct _ _)
  refine closure_minimal ?_ (isClosed_eq (ct w μ) ct') (dense_rational F y)
  intro y hy
  exact (r.edge _ _ h y hy _ _ fit).trans <|
    congrArg (s.total μ) (funext fun _ => (r.binary_eq _ k y hy _).symm)

end OAI.NumberTheory.Langlands.FundamentalCurve.Hem
