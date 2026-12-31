module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Wake
public import OAI.NumberTheory.Langlands.AG.AmpleDefs

/-!
# Wave: the full incidence cycle

For any Roll, spooled to level l as in its definition, and
any vertical stamp system lighting that Roll. Wake gives a map
of the special fibre into the exchange incidence (`basin`).
Together with its relation, through the arch, to both slot
readouts and their equivariance (`play`).

This target says such data exist and *any* such data give
the crossing correspondence by pushing the oriented special cycle.

Compare MS IV §11.6 / "full specialization correspondence".
Here in neutral Wall settings, including simultaneous tips.
-/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space

variable {R : Roster}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [Crossing R.p R.k R.n R.E]

namespace Shape.Rattle.Roll

variable {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {M : Model (Layer.plain S 1) A.T}
  {B : Ordnance r.dst} {l l' : ℕ} [NeZero l]

structure Wave (p : r.Roll A M B l l') (e : r.Hot → EStamp M.gd)
    {m : ℕ} (k : S.Fits m l) (k' : r.dst.Fits m l') : Prop where
  reeds : r.Reeds
  reflux : p.spool.Reflux
  wakes : Nonempty (p.Wake e k k')
  proper (w : p.Wake e k k') : PQPProper w.map
  grade (w : p.Wake e k k') : push w.map p.spool.foam ∈ grade _ (S.rawDim l)
  spray (w : p.Wake e k k') : r.Spray p.spool k w.map
  tight (w : p.Wake e k k') (z : r.Hot) :
    RelAmple M.map (e z).stamp.L → IntegralMap w.map

end Shape.Rattle.Roll

variable (R) in
class WaveAPI : Prop where
  refl {S : Shape R} {T : Trait S} {l : ℕ} [NeZero l]
      (M : Model (Layer.plain S l) T) : M.Valid → M.Reflux
  reeds {S : Shape R} (r : S.Rattle) : r.Reeds
  wave {S : Shape R} {r : S.Rattle} {A : Ordnance S}
      {M : Model (Layer.plain S 1) A.T} {B : Ordnance r.dst}
      {l l' : ℕ} [NeZero l] {p : r.Roll A M B l l'}
      {e : r.Hot → EStamp M.gd} :
    p.Lit e → (∀ z, (e z).Vertical M.param) →
    ∀ {m : ℕ} (k : S.Fits m l) (k' : r.dst.Fits m l'), p.Wave e k k'

namespace Shape.Rattle

alias Roll.Lit.wave := WaveAPI.wave

variable [WaveAPI R]
  {S : Shape R} {r : S.Rattle} {A : Ordnance S} {B : Ordnance r.dst}
  {l l' : ℕ} [NeZero l] {f : r.Flame A}
  {p : r.Roll A f.M B l l'} {m : ℕ}

theorem Flame.Ok.wave [Subsingleton r.Hot] (h : f.Ok) (a : p.Fair f)
    (k : S.Fits m l) (k' : r.dst.Fits m l') :
    p.Wave f.stamp k k' := by
  refine a.toLit.wave (fun z => ?_) k k'
  obtain ⟨d,eq⟩ := h.unary z z.solo
  rw [← eq]
  exact d.vertical

end Shape.Rattle
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
