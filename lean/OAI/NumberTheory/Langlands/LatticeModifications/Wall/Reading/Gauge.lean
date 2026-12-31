module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Parasol
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallRainy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WeightAtlas

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R} {D : Setting R}


namespace Reading

private lemma weightSum {n : ℕ} (π : D.Stone → Fin n) (hπ : IsLocallyConstant π)
    {ν : D.Trace} (h : D.Balanced ν) :
    ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = ν 1 ∧
      ∀ (f : Fin n → ℝ) (g : LocallyConstant D.Stone ℝ), (∀ d, g d = f (π d)) →
        ν g = ∑ i, w i * f i := by
  let b (i : Fin n) : LocallyConstant D.Stone ℝ :=
    ⟨fun d => if π d = i then 1 else 0,
      hπ.comp (fun j => if j = i then (1 : ℝ) else 0)⟩
  have E (f : Fin n → ℝ) (g : LocallyConstant D.Stone ℝ) (e : ∀ d, g d = f (π d)) :
      ν g = ∑ i, ν (b i) * f i := by
    have g_eq : g = ∑ i, f i • b i := by
      ext d
      change _ = LocallyConstant.evalₗ ℝ d (∑ i, f i • b i)
      rw [map_sum]
      simp [e, b]
    rw [g_eq, map_sum]
    exact Finset.sum_congr rfl fun i _ => (ν.map_smul _ _).trans (mul_comm _ _)
  refine ⟨_, ?_, ?_, E⟩
  · intro i
    apply h.nonneg
    intro d
    change 0 ≤ if π d = i then (1 : ℝ) else 0
    split <;> simp
  · simpa using (E (fun _ => 1) 1 (fun _ => rfl)).symm

lemma rainWeight (R : Roster) [ChartedAPI R.k] [MiniEtaleAPI R.k] [Gutters R] [WetAPI R]
    (hx : ∀ (S : Shape R) (n : ℕ), PerfectQP (S.atlas n)) :
    WeightAtlasAPI R := by
  let P : Prism R.k := ⟨R.k⟩
  constructor
  · intro S l x
    exact gutter_watch P x
  intro S D O r ν hr h
  obtain ⟨t, hs⟩ := r.scan.umbrella (hx _ _) (WetAPI.sp hr)
  obtain ⟨n, π, s, hπ, eq⟩ := rainLCCode t.lc
  obtain ⟨w, hw, hw1, E⟩ := weightSum π hπ h
  refine ⟨⟨t.U, t.q, Fin n, fun j => t.σ (s j), w, t.chart, hs,
    fun _ => t.over _, hw, hw1, ?_⟩⟩
  intro u i e f
  obtain ⟨g,-, eg⟩ := t.spec P u i e
  let v : LocallyConstant D.Stone ℝ :=
    ⟨fun d => f ((t.σ d).app u), t.lc.comp (fun j => f (j.app u))⟩
  have E' : ν v = ν (r.table i f) :=
    h.invariant _ _ g.unop fun d => congrArg f (eg d)
  rw [← E']
  exact E _ v fun d => congrArg (fun j => f (j.app u)) (eq d).symm

end Reading
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
