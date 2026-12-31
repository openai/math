module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Fires

/-!
# Before and after: walking and expanding
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Filter Topology
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {D : Depot K}
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {β : TempoBand U} {γ : TempoBand V}
variable {A : S.Patch} {B : T.Patch} {g F : Face}

variable {i : S.Pad U} {j : T.Pad V} {a : ℝ}

variable {R : Type} {X : UFrame R} {Jd : R → Type} {Y : ∀ r, UFrame (Jd r)}
  {π : (X.bind Y).Reindex V}

namespace Shift

variable [Theme.GrowLaw] [CableKit]

lemma Crossing.before (l : D.Law) {r : Face → ℝ} {i' : S.Pad U}
    (h : k.Crossing β γ p q s A B g F r)
    (hi : OnRamp b β γ A g F i) (hi' : OnRamp b β γ A g F i')
    (t : i.tempo ≤ i'.tempo) (hj : B.Fits γ g F j) (le : i'.tempo.roll b ≤ j.tempo) :
    D.walk x A g F i i' ≫ D.sendOff k B π g F i' j = D.sendOff k B π g F i j := by
  unfold Depot.sendOff
  rw [← Category.assoc,(h.channel l.toBasicLaw).src hi hi' t hj le]

open Lab
variable [Price.InitialAPI] [BookLaw]
variable {B' : T.Patch} {F' : Face} {j' : T.Pad V} {δ : ∀ r, TempoBand (Y r)}
  {t t' : ∀ r, Tempo (Y r)} {a' : ℝ}

lemma Delivers.after (l : D.Law) (h : k.Delivers p q s B g F i j a)
    (h' : k.Delivers p q s B' g F' i j' a')
    (e : y.Stretch γ q s B B' g F F') (fest : y.Festival π γ δ q s B' g F')
    (ti : γ.time (i.tempo.roll b))
    (hj : B.Fits γ g F j) (hj' : B'.Fits γ g F' j') (tj : j.tempo ≤ j'.tempo)
    (w : Waves π δ j.tempo t) (w' : Waves π δ j'.tempo t')
    (le : ∀ᶠ r in X.f, t r ≤ t' r) :
    Slab X (D.crowd y π g j.data).A (D.crowd y π g j'.data).A (𝟙 _)
      (D.sendOff k B π g F i j) (D.sendOff k B' π g F' i j')
      (fun r => D.walk (y.pull (π.piece r)) (B'.pull (π.piece r)) g F'
        (j.piece (π.piece r) (t r)) (j'.piece (π.piece r) (t' r))) := by
  have v := fest.walk l (e.fits hj) w hj' w' tj le
  refine ⟨v.cheap,?_⟩
  unfold Depot.sendOff
  erw [Category.id_comp, ← h.stretch l h' e ti hj hj' tj, Category.assoc]
  exact (congrArg (D.dispatch k B g F i j ≫ ·) v.eq).trans (Category.assoc ..).symm

end Shift
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
