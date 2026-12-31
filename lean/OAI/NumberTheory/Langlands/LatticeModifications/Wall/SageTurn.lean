module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Halo
public import OAI.NumberTheory.Langlands.Voyage
public import OAI.NumberTheory.Langlands.LatticeModifications.Tumble
public import OAI.NumberTheory.Langlands.LatticeModifications.FullRational

/-!
## Rotation and return-leg comparison

Slot projection of the strict rotation diagram interchanges raw rotation
with rotation of return legs, up to an arrow ("change base lattice back
to the standard lattice"). On related badges this arrow is given by
the gauge changing the marking frame. This is available also at infinity:
apply to `payload_matrix`.
-/

@[expose] public noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG

namespace Shape.Rotor

variable {R : Roster} {S : Shape R}

structure Nimble (r : S.Rotor)
    {X : Space R.k} {G : GD X} {l l' : ℕ∞} {f : X ⟶ S.atlas l} {f' : X ⟶ r.dst.atlas l'}
    (F : G.Map (S.gd l) f) (F' : G.Map (r.dst.gd l') f') : Prop where
  aux {m m'} (k : S.Fits m l) (k' : r.dst.Fits m' l') :
    f ≫ S.trimmings k = f' ≫ r.dst.trimmings k'
  turn {i u v} (h : (r.wheel i).Ahead u v)
      {m m' s s'} (k : S.Fits m l) (k' : r.dst.Fits m' l')
      (hs : S.throttle m = s) (hs' : r.dst.throttle m' = s')
      (e : uAtlas.Room v m' m) (e' : uAtlas.Room v s' s) :
    ∃ D : GD.Transform
      ((F.trans (S.voyageMap k i h.src hs)).trans
        (uAtlas.rotateMap R.p R.k R.σ e (S.voyageRoom i h.src hs)
          (r.dst.voyageRoom i h.dst hs') e'))
      (F'.trans (r.dst.voyageMap k' i h.dst hs')),
      ∀ {A : R.Alg} [PerfectRing A R.p] (x : X A)
        {b : Badge S A} {c : Badge r.dst A},
        b.low l = f.app x → r.Halo c b → ∃ L,
          (D.obj.app x).val.1 =
            isoJet.ofGauge s' L (ghostGauge.rat ((c.g i)⁻¹ * b.g i))

end Shape.Rotor

class SageRotor (R : Roster) : Prop where
  nimble {S : Shape R} {r : S.Rotor}
    {X : Space R.k} {G : GD X} {l l' : ℕ∞} {f : X ⟶ S.atlas l} {f' : X ⟶ r.dst.atlas l'}
    {F : G.Map (S.gd l) f} {F' : G.Map (r.dst.gd l') f'} :
    r.Payload F F' → r.Nimble F F'

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
