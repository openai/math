module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.RetagEdge
public import OAI.NumberTheory.Langlands.LatticeModifications.BeatLat
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Stroke
public import OAI.NumberTheory.Langlands.Witt.BracketTheory
public import Mathlib.RingTheory.Henselian

/-!
# Matching a nearby actual edge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

variable {t t' : Tag p K} {s : Step n E} {r d : ℝ}


lemma adapt_close {Y Y' : Coset n E A R} (h : s.Modifies t'.z Y Y')
    {x : Gauge n E R} (hd : 0 < d)
    (ht : ‖t.mer - t'.mer‖ ≤ Real.exp (-d))
    (h₁ : Coset.Close (Tags.depth p K d) (Coset.mk A x) Y)
    (h₂ : Coset.Close (Tags.depth p K d) (Coset.mk A (x * s.diag t.z)) Y') :
    ∃ y, Gauge.Congr (Tags.depth p K d) x y ∧ Coset.mk A y = Y ∧
      Coset.mk A (y * s.diag t'.z) = Y' := by
  obtain ⟨z,rfl,hz⟩ := h₁.frame
  have e : Gauge.Congr (Tags.depth p K d) (s.diag t.z) (s.diag t'.z) := by
    rw [Gauge.congr_depth_iff_mer,map_diag,map_diag,t.of_z,t'.of_z]
    exact agrees_diag s ht
  have jac : IsLocalHom (Ideal.Quotient.mk
      ((Tags.depth p K d).comap (algebraMap A R))) := by
    rw [Tags.comap_depth]
    exact isLocalHom_of_le_jacobson_bot _ (Witt.bracket_le_jacobson
      (div_pos hd (Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out)))))
  obtain ⟨a,ha,e⟩ := s.exists_adapt_close (t := t'.α) rfl jac h
    ((Coset.close_mk_of_congr (hz.mul e).symm).trans h₂)
  exact ⟨_,by simpa using hz.mul ((Gauge.congr_map _).mpr ha.symm),Coset.mk_mul_map ..,e⟩

lemma render_beat {X X' Y Y' : Coset n E A R}
    (hX : s.Modifies t.z X X') (hY : s.Modifies t'.z Y Y')
    {x : Gauge n E M} (hx : s.Renders t x X X') (hp : x.Pole r) (hr : 0 ≤ r)
    (ht : ‖t.mer - t'.mer‖ ≤ Real.exp (-d)) (hd : 2*r < d)
    (h₁ : Coset.Close (Tags.depth p K d) X Y)
    (h₂ : Coset.Close (Tags.depth p K d) X' Y') :
    ∃ y, s.Renders t' y Y Y' ∧ x.Beat y (d-2*r) := by
  obtain ⟨z,rfl,rfl⟩ := hX
  obtain ⟨a,ha⟩ := (renders_of s t z).changes hx
  have pa := (ha.adapts (Gauge.pole_mf_of _)).pole hp
  obtain ⟨b,-,hb⟩ := a.retag pa hr ht hd
  obtain ⟨w,hw,rfl,rfl⟩ := adapt_close hY (by linarith) ht h₁ h₂
  have he : Changes b (Gauge.map MF.of w) _ := rfl
  refine ⟨_,he.renders (renders_of ..),?_⟩
  rw [← ha.eqn]
  exact ((Gauge.beat_of_congr hw).mono (by linarith)).mul
    ((Gauge.beat_ofWB ..).mpr hb) (Gauge.pole_mf_of _) (by linarith) (by simp)

end OAI.NumberTheory.Langlands.LatticeModifications.Step
