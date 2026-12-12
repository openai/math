module

public import OAI.NumberTheory.Transcendence.Geo.PD.Local
public import OAI.NumberTheory.Transcendence.Geo.PD.ProbeAPI
import OAI.NumberTheory.Transcendence.Geo.Point.Limits

/-! # Cutting by the universal probe -/

public section
open CategoryTheory

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}} {X D U : SFT S}
  {i : D ⟶ X} {j : U ⟶ X} {a : ℕ}

lemma exists_probe_of_cuts [IsClosedImmersion i.hom]
    {z : Fin a → X.X.Raw} (hc : i.hom.ker.CutsOn z Set.univ) :
    ∃ v : Fin a → Γ(X.X, ⊤),
      IsPullback i D.toBase (X.probeMk v) (probeZero S a) := by
  let v (m) : Γ(X.X, ⊤) := (hc.reg m).sectionOf (U := ⊤)
  have := mono_of_hom i
  refine ⟨v, .mk' ?_ ?_ ?_⟩
  · exact (comp_probeMk_eq_zero ..).mpr ((hc.le_ker_iff_appTop _).mp le_rfl)
  · exact fun _ _ _ w _ => (cancel_mono _).mp w
  · intro T f g w
    rw [hom_base g, comp_probeMk_eq_zero] at w
    obtain ⟨p, hp⟩ := Hom.exists_lift_closed (i := i) f ((hc.le_ker_iff_appTop _).mpr w)
    exact ⟨p, hp, Subsingleton.elim ..⟩

variable [IsLocallyNoetherian S]

/-- At any point of a smooth closed subscheme in a smooth ambient of relative
codimension a, locally in the ambient the closed immersion is the pullback of
the probe origin (product of projective lines). -/
lemma ThomPair.exists_local_probeMk (h : ThomPair i j a) (x : D.X) :
    ∃ W : X.X.Opens, i.hom x ∈ W ∧
      ∃ v, IsPullback (i.openSub _ W le_rfl) (toBase _)
        ((X.openSub W).probeMk v) (probeZero S a) := by
  obtain ⟨W, z, hx, hz⟩ := h.exists_eqns x
  have := h.closed
  have := (h.openSub W).closed
  have hw := hz.pullback (i.isPullback_openSub W)
  exact ⟨W, hx, exists_probe_of_cuts (hw.mono (fun y _ => y.property))⟩

lemma ThomPair.exists_local_probe (h : ThomPair i j a) (x : D.X) :
    ∃ W : X.X.Opens, i.hom x ∈ W ∧
      ∃ f, IsPullback (i.openSub _ W le_rfl) (toBase _) f (probeZero S a) := by
  obtain ⟨W, hx, _, sq⟩ := h.exists_local_probeMk x
  exact ⟨W, hx, _, sq⟩

end AlgebraicGeometry.SFT
