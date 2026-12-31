module

public import OAI.NumberTheory.Langlands.LatticeModifications.EarnAPI

/-!
# Additional earning: identities restricted to the marked center
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG Space _root_.CategoryTheory Wall MvPolynomial Filter

class Rialto.CrossAPI (R : Roster)
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] : Prop where
  horizontal {S : Shape R} {l : ℕ} {E : Type} {P : Profile l E} {a : Mosaic P.word}
    {z : P.Marker a R.k} {idx : P.Panel ≃ S.Panel} {b : Regalia S.Panel}
    {I : QC (P.castSpace a R.k)} {i : I ⟶ QC.unit _}
    {f : Brocade S} {bare : Brocade S} {A : Ordnance S}
    {c : f.Seal A.D} {c₀ : bare.Seal A.D} {n : ℕ+}
    {σ : Type} [Finite σ] {d : Dial S σ} {u : S.Panel → σ → ℝ}
    (cu : Bev.Cuts z.ι i) (wr : z.Writ idx b)
    (fr : f.Renders bare A c c₀ n (z.deskP idx) (P.deskQ idx I))
    (tm : f.Trade A c n) (tb : bare.Trade A c₀ n)
    (ba : A.Body) (hd : d.Valid) (hu : d.Lifts u) :
    ∀ U, A.D.Coin U → ∀ p : MvPolynomial S.Panel ℚ,
      aeval (z.highC idx) p = 0 → ∀ᶠ X : A.Rig in atTop,
        let Q := (A.alcove d).q X
        ∀ v, f.Prices c n U X (Q.costs.eCost v) →
          Q.desk.ZeroOn [v]
            (aeval (fun i => Q.desk.deriv (Q.hor (u i))) p)

end OAI.NumberTheory.Langlands.LatticeModifications
