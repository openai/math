module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dome.Detect
public import OAI.NumberTheory.Langlands.LatticeModifications.Acyclic
import OAI.NumberTheory.Langlands.LatticeModifications.AtlasAction
import OAI.NumberTheory.Langlands.LatticeModifications.ComposeLaws
import OAI.NumberTheory.Langlands.AG.GD.Action.Shunt

/-! # Detection on the standard fibre -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X Y : Space k}

variable [BM (Space k)] [Biv (Space k)] [JetAcyclic p k n E] [Dome p k n E]
  {l : ℕ}

lemma uAtlas.detect_std (hl : 0 < l)
    {j : X ⟶ uAtlas p k σ w l} (s : IsPullback j X.toPt (returnLeg.base ..) (latSpace.stdHom ..)) :
    Function.Injective (A.pull j) := by
  intro α β h
  let m := l + w.length + w.length
  have hm : 0 < m := by unfold m; omega
  let P := uAtlas.action p k σ (show Room w l m by simp [Room,m])
  apply Dome.detect (by exact_mod_cast hl) (𝟙 _) m
  intro R _ y i a b
  rw [Category.id_comp] at b
  have w : (i ≫ isoJet.reverse ..) ≫ (isoJet.gd p k n E m).src = y ≫ returnLeg.base .. := by
    change _ ≫ isoJet.src .. = _
    simpa using b
  have ey := P.shunt_over _ _ w
  change _ = _ ≫ isoJet.tgt .. at ey
  simp [a] at ey
  have hz := (JetAcyclic.acyclic (p := p) (k := k) (n := n) (E := E) hm).src
  rw [← P.pull_shunt _ _ w hz, ← P.pull_shunt _ _ w hz β, ← s.lift_fst _ _ ey,
    A.pull_comp, h, ← A.pull_comp]

end OAI.NumberTheory.Langlands.LatticeModifications
