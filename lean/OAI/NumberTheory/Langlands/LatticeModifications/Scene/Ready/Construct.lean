module

public import OAI.NumberTheory.Langlands.LatticeModifications.WidenAnchored
public import OAI.NumberTheory.Langlands.LatticeModifications.Widen.LiftPin

/-!
# Width construction by joint displays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready

open CategoryTheory DG Widen Graph Bedplate

variable {ι : Type} {L : Lab ι} {m : Seal.Mode} {A : Scene L}
    {T : Bedplate L A.seed} [SealLaw]

lemma widens (a : A.Ready) (b : T.Complete m) (n : T.Narrow)
    {D : DGCat.{0}} [Stable D] {r s : ℝ} {p : (ι → ℂ) → Price D.triCat}
    (cp : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (p z))
    {f : T.C ⟶ D} {g : (A.sec m).C ⟶ D}
    (hf : ∀ ⦃z⦄, z ∈ L.tube → f.Shows (T.price z) (p z) s)
    (hg : ∀ ⦃z⦄, z ∈ L.tube → g.Shows ((A.sec m).P.price z) (p z) (r * s))
    {q : T.gen.post f.h ⟶ (A.gen m).post g.h} (k : TwinPin q) :
    (A.bedplate m).Widens T r := by
  have j : Jointly T.gen fun P => ∃ Q s, f.Shows P Q s := by
    intro i j
    obtain ⟨_, hz, _, hi, hj⟩ := n i j
    exact ⟨_, _, hi, hj, _, _, hf hz⟩
  obtain ⟨Y, _, h, ⟨e⟩⟩ := lift_pin j k
  have t : A.At m T.price Y r (A.go m T.price Y) :=
    (a.lift b cp hf ⟨⟨e.symm⟩, hg⟩).1
  obtain ⟨i⟩ := t.gen
  exact (a.anchored m).widens b (θ := A.go m T.price Y)
    ⟨n, t.shows, _, h.iso i.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ready
