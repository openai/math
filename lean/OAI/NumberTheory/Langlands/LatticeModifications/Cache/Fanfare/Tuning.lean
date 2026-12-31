module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Voucher

/-! # Pre-voucher actor functor -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare

open _root_.CategoryTheory Filter

open DG Supply Emission PIT

noncomputable section

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
  {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]
variable {h : Perch x U F G m}

variable {M : Type} (t : Trolley h M)

open Stand

/-- Identification of seed images through transport by the wy thread. -/
structure Conduct (q : h.tY.Packet) (L : h.seed ⥤ h.X.Obj) where
  here (v) : t.HereX v q
  iso (v) : L.obj v ≅ (gen h.ex U F m).obj (t.inX v q (here v))
  move {v w} (e : h.Edge v w) :
    ∃ r : h.hedgeX.Arrow (t.landX v q) (t.landX w q),
      r.shoot = Freight.haul (t.wy q) e.shoot ∧
      L.map (Shuttle.catchEdge v w e) ≫ (iso w).hom =
        (iso v).hom ≫ mapGrain h.ex U F m (here v) (here w) r

def Tuned (q : h.tY.Packet) : Prop :=
  ∃ L : h.seed ⥤ h.X.Obj, L.Additive ∧ Nonempty (Conduct t q L)

class TuningLaw : Prop where
  tuned :
    ∀ {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {x : Years K S}
      {U : UFrame I} {F G : Face} {m : S.Records} [Serre.Available.{0}]
      {h : Perch x U F G m} {p : x.Buttons} {s : ℕ → ℕ}
      {M : Type} {t : Trolley h M} {q},
      h.ValidAt p s → (∀ v, t.HereX v q) → Tuned t q

end

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Fanfare
