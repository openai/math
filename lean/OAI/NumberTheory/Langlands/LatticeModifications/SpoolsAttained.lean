module
public import OAI.NumberTheory.Langlands.LatticeModifications.Spools
public import OAI.NumberTheory.Langlands.UFrame.Foundation
public import OAI.NumberTheory.Langlands.Low.Riser
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.PullAttained

/-!
# Attainment allowing all spool wire spectators

In an actual airport, the projection has generic-fiber attainment.
Here's the analogue allowing even the spool wires as spectators, still
in the sense of `WireSys.Attained`. Both on any single window width
and on the generic fiber.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticGeometry.Langlands CategoryTheory.Langlands

open scoped Ac

private theorem of_pull {N K : Ac.{0}} [Tensor N] [Tensor K] (T : WireSys N)
    (j : TFun K N) (surj : Function.Surjective j.obj) (a : (T.pull j).Attained) :
    T.Attained where
  completeSpace X := by
    obtain ⟨X,rfl⟩ := surj X
    exact a.completeSpace X
  descend {X Y} h p := by
    obtain ⟨X,rfl⟩ := surj X
    obtain ⟨Y,rfl⟩ := surj Y
    let f := T.pullEmb j
    obtain ⟨q,rfl⟩ : ∃ q, f.pair X Y q = p :=
      ⟨T.map (j.mul X Y).hom p, T.map_inv_hom _ _⟩
    obtain ⟨x,hx⟩ := a.descend (by rw [WireSys.mass_pull]; exact h) q
    rw [← f.dist_pair, f.pair_cyl, WireSys.mass_pull] at hx
    rw [f.replicaDist_pair]
    exact ⟨_,hx⟩

open Low ArithmeticIntersections Arith

variable {N C : Ac.{0}} [Tensor N]
  [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)] {F : TFun N (FB C)}

private theorem pass {d} (hd : 0 < d)
    {K : Ac.{0}} [Tensor K] (j : TFun K N) (surj : Function.Surjective j.obj)
    (a : (port (j.seq F) hd).sys.Attained) : (port F hd).sys.Attained := by
  apply of_pull _ j surj
  let i : ((port F hd).sys.pull j).Emb (port (j.seq F) hd).sys :=
    ⟨.id _, by
      intro Y X p
      change ((port F hd).pull j).cyl Y p = (port (j.seq F) hd).cyl Y p
      rw [Porthole.pull_cyl, port_cyl, port_cyl]
      change ((win d).map (F.map (j.mul X Y).hom)).push _ = _
      rw [← Mor.seq_push, ← AF.map_seq]
      rfl, fun _ => rfl⟩
  exact i.attained fun _ _ _ => ⟨_,rfl⟩

variable [LengthComplete C]
variable [WindowDescentAPI] {B : Base} [B.Valid] [Full B.R] [SlopeTensor B.R]
    {v : B.R.Place} [v.Central] {s : SkySample v C} {enter : TFun B.R.N N}

public theorem Spools.port_attained (h : Spools B.R v enter s F) {d} (hd : 0 < d) :
    (port F hd).sys.Attained := by
  cases h with
  | point_mass U e F j surj _ cast =>
    apply pass hd j surj
    rw [cast]
    exact U.formal_port_attained v _ hd

public theorem Spools.gen_attained [GenericKit.{0}] (h : Spools B.R v enter s F) :
    (F.seq (genT C)).wireSys.Attained :=
  Low.gen_attained F (Spools.port_attained (B := B) h)

end OAI.NumberTheory.Langlands.LatticeModifications
