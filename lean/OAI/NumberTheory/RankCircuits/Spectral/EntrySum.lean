/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Entry
public import OAI.NumberTheory.RankCircuits.HX.SumHom
public import OAI.NumberTheory.RankCircuits.NSA.IPredSum

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena.Pt

open NSA Growth HX
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}
variable {V W : (C.views g).Obj}
variable {P : V.Pt} {Q : W.Pt}

variable {I : NSA.Obj.{0}} [G.Small I] [g.Small I]

open IPred

theorem leak_sum (F : I → (V.carrier ⟶ₕ W.carrier)) (l : Legal F := by legal) :
    P.leak (∑ₕ i, F i) Q ≤ Scale.sum (fun i => P.leak (F i) Q) := by
  classical
  let m := fun s : IPred I => ∑ₕ i, if i ∈ s then F i else 0
  have step (s) (i) (d : i ∉ s) : m (plus i s) = m s + F i := by
    have h := Hom.sum_add
      (f:=fun j => if j ∈ s then F j else 0)
      (g:=fun j => if j = i then F j else 0)
    rw [Hom.sum_ite_eq] at h
    unfold m; rw [← h]
    exact Hom.sum_congr (fun j => by by_cases e : j = i <;> simp [e,d])
  simpa [m] using ipred_le_sum (fun s => P.leak (m s) Q) (fun i => P.leak (F i) Q)
    (fun s i d => by rw [step s i d]; exact leak_add ..)

theorem Entry.sum {F : I → (V.carrier ⟶ₕ W.carrier)} (h : ∀ i, P.Entry (F i) Q)
    (l : Legal F := by legal) :
    P.Entry (∑ₕ i, F i) Q := by
  simp only [entry_iff] at h
  exact Entry.of_le ((leak_sum F).trans (by simp [h]))

end OAI.NumberTheory.RankCircuits.Arena.Pt
