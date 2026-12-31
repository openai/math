module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MatchAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Adapter
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Hom.StringLift
public import OAI.NumberTheory.Langlands.Theta
public import OAI.NumberTheory.Langlands.LatticeModifications.TagsColumns

/-!
# Integral representatives of meromorphic lattices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt

section

variable {p n : ℕ} {E K : Type} [Fact p.Prime] [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K] [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)

lemma Tag.total (t : Tag p K) :
    RowPivot.Total (t.theta.comp WB.of) := by
  have key {x y : Untilt t.primitive} (le : ‖x‖ ≤ ‖y‖) :
      ∃ a, x = t.theta (WB.of a) * y := by
    by_cases hy : y = 0
    · exact ⟨0,by simpa [hy] using le⟩
    obtain ⟨a,ha⟩ := (t.theta_range (x/y)).mpr (by
      rwa [norm_div,div_le_one (norm_pos_iff.mpr hy)])
    exact ⟨a,by rw [ha,div_mul_cancel₀ _ hy]⟩
  intro x y
  exact (le_total ..).imp key key

lemma Step.lift_match (s : Step n E) (t : Tag p K) (X : Coset n E A (Witt.Frame p K))
    {Y} (h : s.Modifies t.merZ (Coset.toMer X) Y) :
    ∃ Z, Coset.toMer Z = Y ∧ s.Modifies t.z X Z := by
  obtain ⟨x,rfl⟩ := Coset.mk_surjective X
  rw [Coset.toMer_mk] at h
  obtain ⟨a,-,rfl⟩ := Step.adapter _ _ t.total (fun b => (t.theta_eq_zero b).mp) rfl h
  refine ⟨_, ?_, (s.modifies_mk ..).mpr ⟨a,rfl⟩⟩
  rw [Coset.toMer_mk, map_mul,map_mul,s.map_diag,t.of_z]
  rw [← Gauge.map_comp_apply, ← Gauge.map_comp_apply]
  rw [show MF.of.comp (algebraMap A _) = (algebraMap _ _).comp WB.of from
    RingHom.ext MF.of_algebraMap]

lemma Coset.HasMatch.step {s : Step n E} {t : Tag p K} {X Y}
    (hx : HasMatch X) (h : s.Modifies t.merZ X Y) : HasMatch Y := by
  obtain ⟨X,rfl⟩ := hx
  obtain ⟨Z,hZ,-⟩ := s.lift_match t X h
  exact ⟨Z,hZ⟩

end

namespace Wall

lemma Dock.hasMatch {n} {E} {G : Ground} {F : FieldOver G} (d : Dock n E F.osc) (i) :
    (Coset.mk F.osc.WB (d.tail i)).HasMatch := by
  induction i using Fin.reverseInduction with
  | last => exact Coset.hasMatch_of_pole d.last
  | cast i ih =>
    have h : (d.step i).Modifies (F.osc.tag (d.tag i)).merZ
        (Coset.mk F.osc.WB (d.tail i.castSucc)) (Coset.mk F.osc.WB (d.tail i.succ)) :=
      ⟨_,rfl,(d.lat i).symm⟩
    exact ih.step h.rev

lemma Scene.MerTune.lift_match {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    {C : Scene S F} (u : C.MerTune F.osc)
    (h : ∀ i, (Coset.mk F.osc.WB (u.close i)).HasMatch) :
    ∃ x : C.Strings, ∀ i, (x i).map (C.toMer F.osc i) = (u i).string := by
  suffices ∀ i, ∃ x : (C.tags i).String, x.map (C.toMer F.osc i) = (u i).string by
    exact ⟨fun i => (this i).choose,fun i => (this i).choose_spec⟩
  intro i
  apply (C.toMer F.osc i).string_lift Coset.toMer_injective
  · intro j X Y
    exact ((S.profile i).step j).lift_match (C.overTag F.osc ⟨i,j⟩) X
  · obtain ⟨X,hX⟩ := h i
    exact ⟨X,hX.trans (u i).mk_close⟩

theorem matchAPI : MatchAPI where
  step := Step.lift_match
  dock := Dock.hasMatch
  site := Scene.MerTune.lift_match

end Wall
end OAI.NumberTheory.Langlands.LatticeModifications
