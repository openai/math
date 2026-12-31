module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reckon
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Production
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context

/-! # Ordinary mass of the plate -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open Filter Supply PIT

open scoped Topology

variable {I D : Type} {M : Machine I} {s : Station I}

lemma gilt {w : I → Marker} {q : Sheet M.N D} (good : Marked s w q)
    {r} (mass : HasMass s w q.box r) :
    ∃ g : PIT.Stamping q.box, PIT.Stamping.Valid s g ∧
      Tendsto (PIT.Stamping.mass s g) s.U.f (𝓝 r) := by
  refine ⟨fun i _ => w i,
    good.badge.mono (fun i b j => ⟨b.1 j,b.2.1.1,b.2.2⟩), Tendsto.congr ?_ mass⟩
  intro i
  simp only [PIT.Stamping.mass, ← Finset.sum_mul]
  rfl

lemma gild [AddCommGroup D] {ι : Type} {W : Playbill M D ι} (setup : W.Setup)
    {w : W.seeds.Obj} {p} (one : W.test.rank p = 1)
    (hw : Tendsto (fun i => (M.bench i).rank ((W.grove.grain w.1).aux i)) W.edict.st.U.f (𝓝 1)) :
    ∃ g : PIT.Stamping (W.plate w p.val).box, PIT.Stamping.Valid W.edict.st g ∧
      Tendsto (PIT.Stamping.mass W.edict.st g) W.edict.st.U.f (𝓝 1) := by
  have ok := setup.context w
  have t : W.edict.loom.OK _ := p.ok
  have j := t.toParcel
  refine gilt (ok.marked_mul j (setup.use w p)) ?_
  have k := ok.hasMass.mul j

  have rk : rank M W.edict.st.U (W.context w).pre.box = 1 :=
    Tendsto.limUnder_eq <| hw.congr fun i => (Grain.weight_box _ i).symm
  change rank M W.edict.st.U p.val.box = 1 at one
  rw [rk, one, one_mul] at k
  exact k

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
