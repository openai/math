module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ClosingPaths
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.BettiTransport

/-!
# From representations at the anchor

Local systems by monodromy (the `ArithmeticSystem` model).
To also specify the pair of local systems (one Betti, one arithmetic)
using just fundamental groups at the anchor:
there is exactly one `ArithmeticSystem` with any given compatible pair of representations.

Just the usual closing-path construction. Cf. e.g. Deep.Lisse.Paths,
Curves.Paths.ProPath.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Site.FPath Matrix

local notation "Q" => Path.Homotopic.Quotient

namespace Hall

variable (H : Hall)

-- Abstract before rearranging; this avoids costly defeq.
private lemma close_trans {S : Site} {w x y z : S.pt}
    (r : S.FPath w x) (s : S.FPath w y) (t : S.FPath w z)
    (a : S.FPath x y) (b : S.FPath y z) :
    (r.trans (a.trans b)).trans t.symm =
      (s.trans b).trans t.symm * (r.trans a).trans s.symm := by
  simp only [mul_def, trans_assoc]
  rw [← trans_assoc s.symm, symm_trans, refl_trans]

public lemma moor_trans (s t u : H.Mark)
    (a : H.Route (H.loc s) (H.loc t)) (b : H.Route (H.loc t) (H.loc u)) :
    H.moor s u (a.trans b) = H.moor t u b * H.moor s t a :=
  close_trans (H.rope s) (H.rope t) (H.rope u) a b

public lemma moor_continuous (s t : H.Mark) : Continuous (H.moor s t) :=
  continuous_trans.comp
    ((continuous_trans.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)

attribute [local instance] etaleAnFacts

private lemma dock_loop (s t : H.Mark) (e : H.loc s = H.loc t) :
    ∃ γ, H.moor s t (H.dock e) = H.sail γ := by
  have ed {x y} (h : x = y) : ∃ δ, H.dock h = H.sail δ := by
    cases h; exact ⟨.refl _, by simp⟩
  obtain ⟨δ,h⟩ := ed e
  have inv {x y : H.Pt} (γ : Q x y) : (H.sail γ).symm = H.sail γ.symm :=
    (Arch.path_symm H.seat γ).symm
  simp only [moor, h, rope, inv, ← sail_trans]
  exact ⟨_,rfl⟩

end Hall

namespace ArithmeticSystem

variable {H : Hall} {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I] [Fintype I]

local notation "up" => GeneralLinearGroup.map (n := I) (algebraMap ℚ ℚ_[p])

-- same observation as ArithmeticSystem.inj
private lemma onGL : Function.Injective up :=
  Units.map_injective (Matrix.map_injective (algebraMap ℚ ℚ_[p]).injective)

public theorem onAnchor_injective :
    Function.Injective (fun X : ArithmeticSystem p H I => X.onAnchor) := by
  intro X Y h
  change X.onAnchor = Y.onAnchor at h
  have ht : X.tr = Y.tr := by
    funext s t r; rw [← onAnchor_moor, ← onAnchor_moor, h]
  refine ArithmeticSystem.ext ht ?_
  funext s t e
  apply onGL (p := p)
  rw [← tr_dock, ← tr_dock, ht]

/-- Any compatible pair of representation matrices at the anchor uniquely extends. -/
public theorem of_monodromy
    (ρ : H.Anchor →* GL I ℚ_[p])
    (β : Q (H.loc H.zero) (H.loc H.zero) → GL I ℚ)
    (hc : Continuous ρ) (h : ∀ γ, ρ (H.sail γ) = up (β γ)) :
    ∃! X : ArithmeticSystem p H I, X.onAnchor = ρ ∧ X.betti H.zero H.zero = β := by
  choose γ hγ using H.dock_loop
  let X : ArithmeticSystem p H I := {
    tr s t r := ρ (H.moor s t r)
    shift s t e := β (γ s t e)
    continuous_tr s t := hc.comp (H.moor_continuous _ _)
    tr_trans s t u a b := by rw [H.moor_trans, map_mul]
    tr_sail s t q := by rw [H.moor_sail, map_one]
    tr_dock s t e := by rw [hγ, h]
  }
  have f (r : H.Anchor) : X.tr H.zero H.zero r = ρ r :=
    congrArg ρ (H.moor_anchor r)
  have e : X.onAnchor = ρ := MonoidHom.ext f
  refine ⟨X, ⟨e, ?_⟩, fun Y hy => onAnchor_injective (hy.1.trans e.symm)⟩
  funext γ
  apply onGL (p := p)
  rw [X.map_betti, f, h]

variable (X : ArithmeticSystem p H I)

public theorem integral_iff_onAnchor :
    X.Integral ↔ ∀ r : H.Anchor, ∃ g : GL I ℤ_[p],
      GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]) g = X.onAnchor r := by
  refine ⟨fun h r => h _ _ r, fun h s t r => ?_⟩
  rw [← X.onAnchor_moor]
  exact h _

public theorem bettiIntegral_iff_anchor :
    X.BettiIntegral ↔ ∀ γ, ∃ g : GL I ℤ,
      GeneralLinearGroup.map (algebraMap ℤ ℚ) g = X.betti H.zero H.zero γ := by
  refine ⟨fun h => h.betti _ _, fun h s t e => ?_⟩
  obtain ⟨γ,hγ⟩ := H.dock_loop s t e
  have h' : X.shift s t e = X.betti _ _ γ := by
    apply onGL (p := p)
    rw [← X.tr_dock, ← X.onAnchor_moor, hγ, X.map_betti]
    rfl
  rw [h']
  exact h _

end ArithmeticSystem

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
