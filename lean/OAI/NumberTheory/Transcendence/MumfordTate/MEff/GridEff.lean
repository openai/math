module

public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.ProbeSpec
public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.Geometry
public import OAI.NumberTheory.Transcendence.Geo.SA.EffPolynomial

/-! # Effective geometry and grid loops -/

public section

namespace OAI.NumberTheory.Transcendence.Effective

open Curves Curves.Kernel MumfordTate

@[effect] lemma can_base_data :
    Can (INPUT B : L.Base, getE B.line ∧ₑ getE B.a) := by
  eff_intro (B,h)
  eff_apply h

variable [ESABase]

@[effect] lemma esa.line_poles :
    Can (ALL (K : Type) [Field K] [ERep K],
      INPUT L : Line K, ALL f : K →+* ℂ,
      (INPUT k, esaC (f k)) ⟶ₑ
      esa (fun z => z ∈ L.poles f)) := by
  eff_intro' K (L,h) f
  eff_change getE L.d at h
  simp only [Line.mem_poles]
  esa_eff

@[effect] lemma esa.base_poles :
    Can (INPUT B : L.Base, esa (fun z => z ∈ B.poles)) := by
  unfold L.Base.poles
  esa_eff

@[effect] lemma esa.base_plane :
    Can (INPUT B : L.Base, esa (fun z => z ∈ B.plane)) := by
  unfold L.Base.plane
  esa_eff

@[effect] lemma esa.anchor :
    Can (INPUT B : L.Base, esaC B.anchor) := by
  unfold L.Base.anchor
  esa_eff

@[effect] lemma esa.jetGeometry :
    Can (INPUT B : L.Base, esa (L.JetGeometry B)) := by
  eff_intro B
  esa_via fun R => Geometry B.poles R ∧ 10 ≤ R * (B.a:ℝ) ∧ (B.a.den:ℝ) ≤ R
  · esa_eff
  · ext R
    exact ⟨fun ⟨h,i,j⟩ => ⟨h,i,j⟩, fun ⟨h,i,j⟩ => ⟨h,i,j⟩⟩

lemma find_jetGeometry :
    Can (INPUT B : L.Base, FIND R : ℕ, L.JetGeometry B R) := by
  eff_intro B
  eff_search
  · exact (tendsto_natCast_atTop_atTop.eventually (L.eventually_jetGeometry B)).exists
  · eff
  · esa_eff [esa.decide]

open Grid

@[effect] lemma esa.coord :
    Can (INPUT (B : L.Base) (R : ℕ) (c : Corner R), esaC (Grid.coord B c)) := by
  eff_intro B R c
  eff_destruct! c with [] [p]
  · simp only [Grid.coord]
    esa_eff
  · simp only [Grid.coord, off]
    esa_eff

@[effect] lemma can_eligible :
    Can (INPUT (B : L.Base) (R : ℕ), getE (Eligible B R)) := by
  eff_intro B R c
  eff_apply esa.decide
  unfold Eligible
  esa_eff

@[effect] lemma can_read :
    Can (INPUT (B : L.Base) (R : ℕ) (c : Letter B R), getE (Grid.read c)) := by
  eff_intro B R c
  unfold Grid.read
  eff_apply PathAlg.cls_cast
  eff_apply can_polygon _ _ _ (fun i => c.prop.2.2.2 i)
  · eff
  · unfold vertices
    esa_eff

@[effect] lemma can_walk :
    Can (INPUT (B : L.Base) (R : ℕ) (l : List (Letter B R)), getE (walk l)) := by
  unfold walk
  eff

@[effect] lemma enum_loop [CarrierClaim] :
    Can (INPUT B : L.Base, enumerate B.Loop) := by
  eff_intro B
  eff_obtain R hR := find_jetGeometry B
  · eff
  eff_enum walk (B := B) (R := R)
  · exact walk_surjective hR
  · eff
  · eff

end OAI.NumberTheory.Transcendence.Effective
