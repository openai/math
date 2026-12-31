module

public import OAI.NumberTheory.Langlands.OrientProof
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetLevels
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.AtStd
import OAI.NumberTheory.Langlands.LatticeModifications.TeichIso
import OAI.NumberTheory.Langlands.LatticeModifications.Teich.TeichOpen
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.SheafBasic

/-! # The standard digit chart computes the fiber over standard lattices -/

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
  [PerfectRing k p] (n : ℕ) (E : Type) [Finite E]

public theorem chartIso : ChartIso p k n E := by
  intro l
  rcases Nat.eq_zero_or_pos l with rfl | h
  · have : IsIso (toPt (teich p k n E 0)) := by
      refine ⟨teich.origin ..,?_,rfl⟩
      apply PerfectLocal.hom_ext p
      intro A _ x
      apply (PerfectEquiv.proj p _ A).1
      refine Subtype.ext (Prod.ext rfl (funext fun m => Fin.elim0 m.2.2.2))
    have : IsIso (ends p k n E ((0:ℕ):ℕ∞)) := (inferInstance : IsIso (ends p k n E 0))
    apply IsPullback.of_vert_isIso
    constructor
    apply prod.hom_ext <;> simp
  · have hl : 0 < (l:ℕ∞) := by exact_mod_cast h
    have e : teich.bead p k n E l = teich.emit p k n E l l ≫ jetPerf.arrow _ _ _ _ hl := by
      apply PerfectLocal.hom_ext p
      intro A _ x
      have : (teich.emit p k n E l l).app x = jetPerf.trunc l (teich.emitGauge x) := by
        apply jetPerf.raw.injective
        rw [jetPerf.raw_trunc, jetPerf.raw_def]
        rfl
      rw [Space.comp_app, this, jetPerf.arrow_trunc, teich.bead_app]
    rw [e]
    have h₀ : IsPullback (teich.emit p k n E l l) (toPt _) (toPt _) (𝟙 _) :=
      .of_horiz_isIso ⟨rfl⟩
    have := h₀.paste_horiz (jetPerf.arrow_square hl)
    rwa [Category.id_comp] at this

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
