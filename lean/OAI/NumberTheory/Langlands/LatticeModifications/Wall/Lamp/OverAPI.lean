module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.OverTown
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Backed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.HomeAPI

/-!
# Upstairs output seam
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp
open _root_.CategoryTheory AG Space Ordnance Lab Mint WT
variable {R : Roster} [ReelBase R] {S : Shape R} {A : Ordnance S}
  {σ : Type} {a l : ℕ}

class OverAPI (R : Roster) [ReelBase R] [Subsingleton R.I] : Prop where
  city {S : Shape R} {A : Ordnance S} {σ} [Finite σ]
    {E : A.Edition σ} {H : A.Heat}
    (b : A.Body) (v : E.Valid) (hv : H.Valid) (send : E.Sends H)
    (i : R.I) (a : ℕ) {l} (k : 1 ≤ l)
    (le : A.floor ≤ l) (mi : H.min ≤ l) (bright : S.Bright l)
    (α : Type) [Finite α] :
    (overCity E H i a k α).Wealthy ∧
    (overLit E H i a k α).Valid E.chart
  post {S : Shape R} {A : Ordnance S} {σ} [Finite σ]
    {E : A.Edition σ} {H : A.Heat}
    (b : A.Body) (v : E.Valid) (hv : H.Valid) (send : E.Sends H)
    {a q} (h : Eon.Valid q S a) (i : R.I) (k : 1 ≤ q.l)
    (le : A.floor ≤ q.l) (mi : H.min ≤ q.l)
    (α : Type) [Finite α] :
    (overPost E H h i k α).Valid E.chart
  backed {S : Shape R} {A : Ordnance S} {σ}
    (E : A.Edition σ) (H : A.Heat) (D : Drape H.M)
    (i : R.I) (a : ℕ) {l} (k : 1 ≤ l) (α : Type) [Finite α]
    (hv : H.Valid := by assumption) :
    (overCity E H i a k α).Backed
      (fun y => D.seam y.2.1 i (k.trans y.2.2) α)
  straight {S : Shape R} {A : Ordnance S} {σ τ} [Finite σ]
    {d : Dial S σ} {E : A.Edition τ} {H : A.Heat}
    (b : A.Body) (v : d.Valid) (send : E.Sends H)
    {g} (into : (A.chamber d).Into E g)
    {a q} (h : Eon.Valid q S a) (i : R.I) (k : 1 ≤ q.l)
    (mi : H.min ≤ q.l) (α : Type) [Finite α] :
    (homePost A d h i α).Permits (overPost E H h i k α)
      (.plain A g) Eq (H.M.lug.view h i k α).roof
end Lamp
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
