module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Unary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Seeds

/-! # Calculations on a unary chart -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Unary

open scoped Cardinal

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Type} {P : Pool W}
variable {d : Model k P} {M : Type} {B : Stage (fun _ : M => d)}
variable {s : Scores A d.R} {pose : G.Z → M} (u : B.Unary s pose)
include u

theorem strict (x : B.Chart) : s.Strict (B.read (pose 1) x) := by
  obtain ⟨_, h⟩ := x.cover
  exact (u.bg_iff.mp (Obs.bg h)).1

theorem rat (x : B.Chart) : s.rat (B.read (pose 1) x) := (u.strict x).rat

theorem read_pose (x : B.Chart) (z : G.Z) :
    B.read (pose z) x = s.tr z (B.read (pose 1) x) := by
  obtain ⟨_, h⟩ := x.cover
  exact (u.bg_iff.mp (Obs.bg h)).2.2 z

theorem injective : Function.Injective (B.read (pose 1)) := by
  intro x y h
  apply Chart.ext
  intro a
  obtain ⟨z, rfl⟩ := u.pose_bijective.surjective a
  rw [u.read_pose x z, u.read_pose y z, h]

def family (x : d.R) (a : M) : d.R :=
  s.tr ((Equiv.ofBijective pose u.pose_bijective).symm a) x

theorem family_pose (x : d.R) (z : G.Z) : u.family x (pose z) = s.tr z x :=
  congrArg (s.tr · x) ((Equiv.ofBijective pose u.pose_bijective).symm_apply_apply z)

variable [s.Play d]

theorem family_one {x : d.R} (hx : s.rat x) : u.family x (pose 1) = x := by
  rw [u.family_pose, s.tr_one hx]

theorem family_bg {x : d.R} (hx : s.Strict x) {I} (h : x ∈ d.onWord I) :
    u.family x ∈ B.bg I := by
  rw [u.bg_iff, u.family_one hx.rat]
  exact ⟨hx, h, u.family_pose x⟩

/-- Divisibility by a generically invertible element, keeping the word. -/
theorem factor_word {x y : B.Chart} {I} (hx : x ∈ B.word I) (hy : y ∈ B.word I)
    (hi : IsUnit (B.read (pose 1) y)) {t : d.R}
    (e : B.read (pose 1) y * t = B.read (pose 1) x) (h : s.Strict t) :
    ∃ b ∈ B.word I, B.read (pose 1) b = t ∧ y*b = x := by
  have hm : t ∈ d.onWord I := by
    obtain ⟨g,hg⟩ := hi
    have hgi : ↑g ∈ d.onWord I := hg.symm ▸ Obs.supp hy _
    rw [← hg] at e
    rw [← g.inv_mul_cancel_left t, e]
    exact (d.onWord I).mul_mem (s.inv_mem hgi) (Obs.supp hx _)
  have obs : B.Obs I (u.family t) := by
    refine ⟨u.family_bg h hm, fun a => ?_⟩
    obtain ⟨z, rfl⟩ := u.pose_bijective.surjective a
    intro K w hw
    have cx : Commute (B.read (pose z) x) w := Obs.accept hx _ _ _ hw
    have cy : Commute (B.read (pose z) y) w := Obs.accept hy _ _ _ hw
    have ri : IsUnit (B.read (pose z) y) := by
      rw [u.read_pose y z, ← s.rank_eq_one, s.rank_tr z (u.rat y), s.rank_eq_one]
      exact hi
    have p : B.read (pose z) y * u.family t (pose z) = B.read (pose z) x := by
      rw [u.family_pose, u.read_pose y z, ← s.mul.tr z (u.rat y) h.rat, e]
      exact (u.read_pose x z).symm
    apply ri.mul_left_cancel
    rw [← mul_assoc, p, cx.eq, cy.left_comm, p]
  refine ⟨obs.chart, obs.chart_mem, u.family_one h.rat, u.injective ?_⟩
  rw [map_mul, obs.read_chart, u.family_one h.rat, e]

theorem dvd {x y : B.Chart} {g : d.Rˣ} (hy : B.read (pose 1) y = ↑g)
    (h : s.Strict (↑(g⁻¹) * B.read (pose 1) x)) : y ∣ x := by
  classical
  obtain ⟨I,hx⟩ := x.cover
  obtain ⟨J,hj⟩ := y.cover
  obtain ⟨b,_,_,e⟩ := u.factor_word (I := I ∪ J)
    (B.word_mono Finset.subset_union_left hx) (B.word_mono Finset.subset_union_right hj)
    ⟨g,hy.symm⟩ (by rw [hy]; simp) h
  exact ⟨b,e.symm⟩

/-- Invertibility if all tangent values are invertible. -/
theorem isUnit [Nonempty A.Pt] {y : B.Chart}
    (h : ∀ p, IsUnit (s.tan p (B.read (pose 1) y))) : IsUnit y := by
  obtain ⟨g,hg⟩ := s.isUnit_of_tan ((u.strict y).strictAt _) (h (Classical.arbitrary _))
  have t : s.Strict ↑g := hg.symm ▸ u.strict y
  rw [isUnit_iff_dvd_one]
  apply u.dvd hg.symm
  rw [map_one, mul_one]
  exact ⟨(s.unit _).rat t.rat,
    fun p => ((s.strictAt_inv_iff (t.strictAt p)).mpr (hg.symm ▸ h p)).ok⟩

private theorem fresh_gate {i : P.I} {g : d.Rˣ}
    (hm : ↑g ∈ d.onWord {i}) (hg : s.Strict ↑g)
    (X : Set P.I) (hX : #X < P.κ) :
    ∃ j ∉ X, ∃ x ∈ B.word {j}, ∃ g' : d.Rˣ,
      B.read (pose 1) x = ↑g' ∧
      (∀ p, s.depth p ↑g' = s.depth p ↑g) ∧
      ∀ p, s.depth p ↑(g'⁻¹) = s.depth p ↑(g⁻¹) := by
  obtain ⟨m,hj,h⟩ := fresh_observable (u.family_bg hg hm) X hX
  refine ⟨_,hj,h.chart,h.chart_mem,Units.map (d.move m).toMonoidHom g,?_,
    fun p => (s.pres_move m).depth p hg.rat,
    fun p => (s.pres_move m).depth p ((s.unit g).rat hg.rat)⟩
  exact congrArg (d.move m) (u.family_one hg.rat)

variable [s.Gates d]

theorem fresh_local_gate {F U : Set G.Pt} {l t : ℝ}
    (hF : IsCompact F) (hU : IsOpen U) (hFU : F ⊆ U) (hl : 0 < l) (hlt : l < t)
    (X : Set P.I) (hX : #X < P.κ) :
    ∃ j ∉ X, ∃ x ∈ B.word {j}, ∃ g : d.Rˣ,
      B.read (pose 1) x = ↑g ∧ s.LocalDepth F U l t g := by
  obtain ⟨i,g,hm,hg,H⟩ := s.localGate hF hU hFU hl hlt
  obtain ⟨j,hj,x,hx,g',e,d1,d2⟩ := u.fresh_gate hm hg X hX
  refine ⟨j,hj,x,hx,g',e,?_⟩
  simpa only [Scores.LocalDepth, d1, d2] using H

theorem fresh_profile_gate {S : Set G.Pt} {h : S → ℝ} {ε : ℝ}
    (hS : IsCompact S) (ho : IsOpen S) (hc : Continuous h)
    (hn : ∀ p, 0 ≤ h p) (he : 0 < ε)
    (X : Set P.I) (hX : #X < P.κ) :
    ∃ j ∉ X, ∃ x ∈ B.word {j}, ∃ g : d.Rˣ,
      B.read (pose 1) x = ↑g ∧ s.ProfileDepth h ε g := by
  obtain ⟨i,g,hm,hg,H⟩ := s.profileGate hS ho hc hn he
  obtain ⟨j,hj,x,hx,g',e,d1,d2⟩ := u.fresh_gate hm hg X hX
  refine ⟨j,hj,x,hx,g',e,?_⟩
  simpa only [Scores.ProfileDepth, d1, d2] using H

theorem local_gate {F U : Set G.Pt} {l t : ℝ}
    (hF : IsCompact F) (hU : IsOpen U) (hFU : F ⊆ U) (hl : 0 < l) (hlt : l < t) :
    ∃ x : B.Chart, ∃ g : d.Rˣ, B.read (pose 1) x = ↑g ∧ s.LocalDepth F U l t g := by
  obtain ⟨_,_,x,_,h⟩ := u.fresh_local_gate hF hU hFU hl hlt ∅ (by
    simpa using lt_of_le_of_lt zero_le P.large)
  exact ⟨x,h⟩

theorem profile_gate {S : Set G.Pt} {h : S → ℝ} {ε : ℝ}
    (hS : IsCompact S) (ho : IsOpen S) (hc : Continuous h)
    (hn : ∀ p, 0 ≤ h p) (he : 0 < ε) :
    ∃ x : B.Chart, ∃ g : d.Rˣ, B.read (pose 1) x = ↑g ∧ s.ProfileDepth h ε g := by
  obtain ⟨_,_,x,_,hx⟩ := u.fresh_profile_gate hS ho hc hn he ∅ (by
    simpa using lt_of_le_of_lt zero_le P.large)
  exact ⟨x,hx⟩
