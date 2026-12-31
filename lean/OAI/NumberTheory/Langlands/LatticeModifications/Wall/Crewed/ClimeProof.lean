module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clime
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.AirDay

/-!
# Fertility from climate
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}


namespace Crewed
variable [ClimateAPI S] [LandAPI S] [ChartDimAPI R.k]
  (port : ∀ {X : Space R.k} {G : GD X}, G.Tiled → G.TileBase → Cup.port G = ⊤)
include port

lemma fertile {M : Farm O} (m : M.Climate) {d n : ℕ} (e : O.fdim d = n)
    (p : PureDim M.space (n+1))
    (t : M.special.gd.Tiled) (f : PQPProper M.special.map) :
    M.Fertile d := by
  have c := M.special.equivariant.cart_of_level rfl
  have b : M.special.gd.TileBase :=
    GD.tileBase m.sp ((LandAPI.fresh M.special.act).arr m.sp).1
  refine ⟨m.charted, ?_,m.normal,m.fresh.toAiry,m.good,m.closed,m.range,
    ⟨m.sp,f,_,c⟩,by rw [e]; exact m.dim_sp p, port t b⟩
  rw [e]
  have := m.charted.quasiSober
  exact p.dim_le

variable [AirAPI S] [DeltaAPI R.toGround]

lemma proveClimeAPI : ClimeAPI S where
  fertile m e p _ _ := fertile port m e p
  rig h X :=
    fertile port X.nice.climate X.O.overhead_eq X.nice.pure
      (h.policy.day X).tiled (X.nice.proper.base X.M.sp_cart)

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
