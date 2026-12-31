module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Warp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shuttle
import OAI.NumberTheory.Langlands.AG.PortDescent
import OAI.NumberTheory.Langlands.AG.Cup.Factor

/-!
Port transport on raising to trimmed level l via the keyhole.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
open Cup GD
variable {R : Roster} {S : Shape R} {m l l' : ℕ}
variable {h : S.Fits m l} {h' : S.Fits l l'}
variable {X Y X' Y' : Space R.k}
variable {f : X ⟶ S.trim m} {f' : X' ⟶ S.trim l}
    {p : Y ⟶ S.atlas l} {p' : Y' ⟶ S.atlas l'}
    {u : Y ⟶ X} {u' : Y' ⟶ X'} {i : X' ⟶ X} {j : Y' ⟶ Y}

variable (s : IsPullback p u (S.bridge h) f)
    (t : IsPullback f' i (S.lowerTrim h.le) f)
    (s' : IsPullback p' u' (S.bridge h') f')
    (t' : IsPullback p' j (S.forget h'.le) p) (e : j ≫ u = u' ≫ i)

variable {G : GD X} {H : GD Y} {G' : GD X'} {F : Map G (S.street m) f}
    {P : Map H (S.gd l) p} {F' : Map G' (S.street l) f'}
    (cx : Cart F) (cy : Cart P)
    (U : Map H G u)
    (w : P.arr ≫ (S.bridgeMap h).arr = U.arr ≫ F.arr)
    (I : Map G' G i)
    (v : F'.arr ≫ (S.lowerTrimMap h.le).arr = I.arr ≫ F.arr)
variable [S.Tidy]

include s s' t' e cx cy U w I v

/-- Any test over the raised trim stage reaches the original raw stage. -/
lemma spindle {H' : GD Y'} (U' : Map H' G' u') :
    ∃ J : Map H' H j, ∀ z, linePull J (linePull U z) = linePull U' (linePull I z) := by
  have ff : (S.curbMap h').FF := ff_restrict ..
  obtain ⟨A,b⟩ := ff.exists_lift (U'.trans F') p' s'.w
  change _ = U'.arr ≫ F'.arr at b
  have q := Shuttle.climb s cx cy w (A.trans (S.key h')) (U'.trans I) j t'.w.symm e
  obtain ⟨J,_,d⟩ := q (by
    change (A.arr ≫ _) ≫ _ = (_ ≫ _) ≫ _
    rw [Category.assoc,key_bridge, ← Category.assoc,b,Category.assoc,v,Category.assoc])
  have a : Agree (J.trans U) (U'.trans I) := ⟨e,d⟩
  exact ⟨J,fun z => by rw [← linePull_trans, ← linePull_trans, a.line]⟩

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [S.River] [ChartDimAPI R.k] [NeZero l']

/-- Detect port on the high bridge after upgrading from the original raw stage,
using full faithfulness for a Čech test. -/
lemma spindle_port {z} (hz : linePull U z ∈ port H) :
    linePull I z ∈ port G' := by
  obtain ⟨J,d⟩ := spindle s s' t' e cx cy U w I v (G'.restrictMap u')
  have c := (River.bridge h').base s'
  have a : PortCover u' :=
    ⟨c.cover,fun q hy _ => ⟨c.stays q hy,(c.base q).irred⟩⟩
  exact (a.iff (ff_restrict G' u')).mp (d z ▸ port_pull hz J)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
