/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Pocket

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth

lemma log_card_fun (I J : Obj.{0}) [HFinite I] [HFinite J] :
    hlog (hcard (I ⟶ᵢ J)) = hcard I * hlog (hcard J) := by
  have i : HFinite I := inferInstance
  have j : HFinite J := inferInstance
  standardize with i j
  let := @Fintype.ofFinite _ i
  let := @Fintype.ofFinite _ j
  classical
  simp [Nat.card_eq_fintype_card, Real.log_pow]

lemma log_card_IPred (I : Obj.{0}) [HFinite I] :
    hlog (hcard (IPred I)) = hcard I * hlog 2 := by
  have i : HFinite I := inferInstance
  standardize with i
  let := @Fintype.ofFinite _ i
  classical
  simp [Nat.card_eq_fintype_card, Real.log_pow]

lemma Scale.pocket_fun (G : Scale) [G.Pocket] (I J : Obj.{0}) [G.Small I] [HFinite J]
    (h : G.Mod (hlog (hcard J))) : Testable (I ⟶ᵢ J) := by
  have : HFinite I := G.small_hFinite _
  have l : hlog (hcard (I ⟶ᵢ J)) ≤ hlog horizonH := by
    rw [log_card_fun]
    have a : 0 ≤ hlog horizonH := by
      have p : 1 < horizonH := by trop
      standardize with p
      exact (Real.log_pos p).le
    trop [Scale.Pocket.gap' (G := G), (Scale.Small.mod : G.Mod (hcard I))]
  have p : 0 < horizonH := by trop
  have e : (hcard (I ⟶ᵢ J) : ℝˢ) ≤ horizonH := by
    standardize with p l
    by_contra! g
    exact (Real.log_lt_log p g).not_ge l
  rw [testable_iff_card]; trop

end OAI.NumberTheory.RankCircuits.NSA
