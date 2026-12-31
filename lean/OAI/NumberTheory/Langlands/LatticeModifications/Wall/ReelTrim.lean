module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Tale
public import OAI.NumberTheory.Langlands.AG.EOTint
public import OAI.NumberTheory.Langlands.Voyage
public import OAI.NumberTheory.Langlands.AG.Grass

/-!
# Auxiliary factors of the legend
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

lemma Shape.trimmings_steady {l m} (k : S.Fits m l) :
    (S.gd l).Steady (S.trimmings k) :=
  (show (S.traffic m).Steady Space.prod.snd from rfl).pre (S.runMap k)

namespace Eon.Valid
variable {q : Eon} {a : ℕ} (h : q.Valid S a) (i : R.I)

def decoration : (h.reed i Unit).Y ⟶ S.auxiliary :=
  (h.reed i Unit).base ≫ S.trimmings h.fits

lemma decoration_steady :
    (h.reed i Unit).act.gd.Steady (h.decoration i) :=
  (S.trimmings_steady h.fits).pre (h.reed i Unit).e.map

lemma band_support [ReelBase R] (α : Type) [Finite α] :
    EO.Support (h.reed i α).act.gd (h.band i α) :=
  ⟨h.band_closed i α,h.band_stable i α⟩

end Eon.Valid

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

namespace Shape

def auxHp (S : Shape R) (j : S.Aux) : A S.auxiliary :=
  A.pull (pi.π _ j ≫ perfection.proj R.p (ProjSpace (pt R.k) (S.auxIndex j)))
    (hyperplane (QC.free _ _))

def trimPower (S : Shape R) (i : R.I) (e : (S.profile i).Aux → ℕ) :
    A S.auxiliary :=
  ∏ j, S.auxHp ⟨i,j⟩ ^ e j

end Shape

variable [BMLaws (Space R.k)] [CycleAPI R.k]
  [ReelBase R] [ReelLegend R]

variable (R) in
class ReelTrim : Prop where
  power {S : Shape R} [Zariski S.auxiliary] {q : Eon} {a}
    (h : q.Valid S a) (i : R.I) (e : (S.profile i).Aux → ℕ)
    (x : S.Scroll i a) :
    h.legend i e x =
      EO.tint (h.band_support i _) (h.decoration_steady i)
        (S.trimPower i e) (h.legend i 0 x)

alias Eon.Valid.legend_power := ReelTrim.power

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
