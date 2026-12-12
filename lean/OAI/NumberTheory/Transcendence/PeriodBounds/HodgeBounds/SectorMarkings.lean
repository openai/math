module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SectorCoordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Stage

/-!
# Sector markings

Continuation of SectorChart, stage validity of the code (Puiseux laws separately).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
open MarkedSystems Puiseux
open Set Filter _root_.Topology

theorem sector_exists {r : ℝ} (hr : 0 < r) : ∃ z, ‖q z‖ < r := by
  rw [q_eq]
  obtain ⟨t, ht, ht'⟩ := exists_between hr
  exact ⟨Function.Periodic.invQParam 1 t, by
    rw [Function.Periodic.qParam_right_inv one_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
      Complex.norm_of_nonneg ht.le]
    exact ht'⟩

private lemma root_exists {A : Type} [CommRing A] (C : PuncturedLineData A)
    (x : A →+* ℂ) (p : Polynomial ℂ) :
    ∃ z y, (C.arc x p z).Reports y := by
  by_cases h : C.ArcOK x p
  · have ok : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ i ∈ C.holes, p.eval t ≠ x i := by
      apply (eventually_all_finite C.holes.finite_toSet).mpr
      intro i hi
      apply nhdsNE_le_cofinite
      rw [mem_cofinite]
      exact (Polynomial.finite_setOfPred_isRoot (sub_ne_zero.mpr (h i hi))).subset
        (by simp [Polynomial.IsRoot, sub_eq_zero, subset_def])
    obtain ⟨r, hr, h'⟩ := Metric.mem_nhdsWithin_iff.mp ok
    have hp : ∀ t : ℂ, t ≠ 0 → ‖t‖ < r → ∀ i ∈ C.holes, p.eval t ≠ x i :=
      fun _ hn ht => h' ⟨mem_ball_zero_iff.mpr ht, hn⟩
    obtain ⟨z,hz⟩ := sector_exists hr
    exact ⟨z, C.ptHom x (p.eval (q z))
        (fun i hi => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hp _ (q_ne _) hz i hi))),
      C.arc_reports hz hp (C.ptHom_base _ _ _) (C.ptHom_w ..)⟩
  · obtain ⟨r,hr⟩ := exists_gt ‖q 0‖
    have c : Tracks (r := r) (fun _ => x.comp C.retraction) (C.arc x p 0).float := by
      intro t i
      simp only [PuncturedLineData.arc, h, ↓reduceDIte, RingHom.comp_apply]
      exact LaurentSeries.HasSumAt.C _
    exact ⟨0, _, c.reports hr⟩

namespace Hour

variable [Digit] {V : Chapel} {I : Type}

theorem nonempty_grip (a : Hour V I) (j : V.J) (n : ℕ) :
    Nonempty (a.SectorChart j n) := by
  have h : ∃ z y, (a.start j z).Reports y := root_exists _ _ _
  obtain ⟨z,y,h⟩ := h
  obtain ⟨t⟩ := ((V.f j).levels n).nonempty y
  have he : t.toRingHom.comp (algebraMap _ _) = y := RingHom.ext t.commutes
  exact ⟨⟨z, t.toRingHom, by rwa [he]⟩⟩

variable {a : Hour V I} {m : Stage V} {i : I}

lemma setting_conjugate (p : a.Choice i) (j : V.J) (z z' : ℂ) :
    Conjugate (a.start j z) (a.setting j p.σ z') p.aut.toRingHom :=
  (V.f j).C.conjugate_arc _ _ _ (fun _ => rfl) (Polynomial.map_map ..)

namespace AdmissibleStage

theorem at_perch (ha : a.AdmissibleStage m) (p : a.Choice i) (j : V.J)
    (s z : ℂ) (hs : ‖s‖ < m.size) (hz : ‖q z‖ < m.r) :
    a.At p j s (q z) (a.perch p j s (q z)) :=
  a.at_perch (ha.exists_at _ _ _ _ hs hz (q_ne _))

lemma report (ha : a.AdmissibleStage m) (p : a.Choice i) (j : V.J)
    (z : ℂ) (hz : ‖q z‖ < m.r)
    (y : (V.f j).P.Y) (hy : a.At p j 0 (q z) y) (n : ℕ) :
    (a.setting j p.σ z).Reports
      (((a.stop p).fr j n y).comp (algebraMap _ _)) := by
  obtain ⟨g,D,h⟩ := ha.track p
  have h₀ : ‖(0:ℂ)‖ < m.size := by simpa using m.size_pos
  have ht := h.lands 0 h₀
  have hb : g (a.place p 0) = p.σ.comp a.b := by rw [ha.zero, h.start]
  have lies := (h.shown j).lies n y
  rw [MarkedLines.base, MarkedLines.z, hy] at lies
  specialize lies ht
  apply PuncturedLineData.arc_reports _ hz
  · intro t ht0 ht' i hi
    rw [← hb, (h.shown j).hole ⟨i,hi⟩ _ ht, Polynomial.eval_map]
    exact ((V.f j).puncturedLine _ _).mp
      (ha.clearance p j 0 t h₀ ht' (Metric.mem_ball_self (lt_min (by positivity) m.size_pos))) _
  · intro b
    rw [← hb]
    exact lies.base b
  · rw [Polynomial.eval_map]
    exact lies.val

end AdmissibleStage
end Hour
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
