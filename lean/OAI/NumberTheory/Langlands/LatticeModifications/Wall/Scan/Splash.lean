module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Parasol

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R} {r : Reed S} {D : Setting R} {A : R.Alg}


namespace Scan

open Space Shape

variable (p : Scan D r)

/-- Points occupied by an observation. -/
def splash : Set r.Y.Pt :=
  {v | ∃ (P : Prism R.k) (i : Inspector S P.R) (d : D.Stone), point (p.pick i d) P.star = v}

lemma pick_splash [PerfectRing A R.p] (i : Inspector S A) (d : D.Stone) (a) :
    point (p.pick i d) a ∈ p.splash := by
  obtain ⟨P, φ, rfl⟩ := Prism.of_prime a
  exact ⟨P, i.map φ, d, by rw [← p.map, point_map]⟩

lemma splash_hit [Gutters R] (hr : r.Valid) (P : Prism R.k)
    (i : Inspector S P.R) (y : r.Y P.R) (e : rainfloor i.x = r.base.app y)
    (h : point y P.star ∈ p.splash) :
    ∃ d, p.pick i d = y := by
  obtain ⟨Q, j, d, e'⟩ := h
  obtain ⟨T, φ, ψ, E⟩ := Prism.common Q P _ _ e'
  rw [p.map] at E
  have b : (rainfloor (j.map φ).x : S.atlas r.level _) = rainfloor (i.map ψ).x := by
    rw [map_rainfloor e ψ, ← r.base.naturality, ← E]
    exact (p.base _ _).symm
  obtain ⟨g,-, hg⟩ := p.orbit hr.rainDiag T _ _ b
  exact ⟨g • d, Clear.reflects_beam hr.rainDiag ψ ((p.base _ _).trans e)
    (by rw [p.map, ← hg, E])⟩

lemma splash_open [ChartedAPI R.k] [MiniEtaleAPI R.k] [Gutters R]
    (hx : PerfectQP (S.atlas r.level)) (hr : r.Valid) :
    IsOpen p.splash := by
  obtain ⟨t, hs⟩ := p.umbrella hx hr
  have sub (d) : Set.range (ptMap (t.σ d)) ⊆ p.splash := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨P, x, rfl⟩ := Prism.of_point u
    obtain ⟨i, e⟩ := gutter_watch P (t.q.app x)
    obtain ⟨g,-, E⟩ := t.spec P x i e
    rw [ptMap_point, show (t.σ d).app x = _ from E d]
    exact p.pick_splash _ _ _
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨P, i, d, rfl⟩
  obtain ⟨u, e⟩ := hs (point (rainfloor i.x) P.star)
  obtain ⟨Q, x, rfl⟩ := Prism.of_point u
  rw [ptMap_point] at e
  obtain ⟨T, φ, ψ, E⟩ := Prism.common P Q _ _ e.symm
  obtain ⟨g,-, hg⟩ := (t.spec T (t.U.map ψ x) (i.map φ)
    ((map_rainfloor rfl _).trans (E.trans (t.q.naturality _ _).symm))).symm
  refine ⟨_, sub (g • d), ?_, point (t.U.map ψ x) T.star, ?_⟩
  · apply RainCharts.open_range t.chart.domain.charted
    refine MiniEtale.of_comp ?_ hr.rainMini hr.chart
    rw [t.over]
    exact .of_etale t.chart.etale
  · dsimp only at hg
    rw [ptMap_point, ← hg, ← p.map, point_map, P.star_eq (primeMap φ T.star)]

def SplashStable : Prop :=
  ∀ ⦃A : R.Alg⦄ (y : r.Y A) (a : S.Actor r.level A) (h : a.Fits 0),
    (∀ b, point y b ∈ p.splash) → ∀ b, point (r.act.act a y h) b ∈ p.splash

def CanLift (S : Shape R) : Prop :=
  ∀ ⦃l : ℕ∞⦄ ⦃A : R.Alg⦄ (a : S.Actor l A), a.Fits 0 →
    ∃ b : S.Actor ⊤ A, b.Fits 0 ∧ Actor.lower le_top b = a

lemma splash_stable [Gutters R] (hr : r.Valid) (lift : CanLift S) : p.SplashStable := by
  intro A y a h hy b
  obtain ⟨P, φ, rfl⟩ := Prism.of_prime b
  obtain ⟨c, hc, ec⟩ := lift (Actor.map φ a) (by simpa [S.map_input_zero] using h.map φ)
  obtain ⟨i, ei⟩ := gutter_watch P (r.base.app (r.Y.map φ y))
  obtain ⟨d, ed⟩ := p.splash_hit hr P i _ ei (by rw [point_map]; apply hy)
  have E : p.pick (hc.actInspector i) d = r.Y.map φ (r.act.act a y h) := by
    erw [← p.reframe, r.act.map_act]
    exact r.act.act_congr ec ed
  exact ⟨P, hc.actInspector i, d, by rw [E, point_map]⟩

end Scan
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
