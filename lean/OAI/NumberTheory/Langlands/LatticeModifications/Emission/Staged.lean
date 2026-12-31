module

public import OAI.NumberTheory.Langlands.LatticeModifications.EntryPoints

/-!
# Repetitions and inclusions as stated stage changes
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open CategoryTheory DG

open Lab

variable {ι κ ν : Type} {L : Lab ι} {M : Lab κ} {N : Lab ν} {m : Seal.Mode}

abbrev Staged (A : Scene L) (m : Seal.Mode) (B : Scene M) (p : Route ι κ)
    (e : Graph.Map A.seed B.seed) (r : ℝ) (f : (A.sec m).C ⟶ (B.sec m).C) :=
  A.Points m (B.sec m) p ((B.gen m).pre e) r f

namespace Staged

variable {A : Scene L} {B : Scene M} {C : Scene N}
variable {p : Route ι κ} {q : Route κ ν}
variable {e : Graph.Map A.seed B.seed} {d : Graph.Map B.seed C.seed}

lemma refl (A : Scene L) (m : Seal.Mode) :
    Staged A m A (.id _) (.id _) 1 (𝟙 _) :=
  Scene.Points.refl _ _

lemma trans {f g r s} (h : Staged A m B p e r f) (k : Staged B m C q d s g) :
    Staged A m C (q.comp p) (e.comp d) (r*s) (f ≫ g) :=
  (h.post k.toPassport).of_iso (Graph.Rep.isoPre k.gen.some e)

lemma unique [SealLaw] {e' f f' r s} (h : Staged A m B p e r f) (k : Staged A m B p e' s f')
    (eq : e = e')
    (a : A.Ready) (b : B.Ready)
    {x y} (ax : (A.sec m).P.Bench x) (by' : (B.sec m).P.Bench y)
    (ad : (B.sec m).P.Admits L p) :
    f = f' := by
  subst e'
  exact a.points_unique (b.seated m) ax by' ad h k

end Staged
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
