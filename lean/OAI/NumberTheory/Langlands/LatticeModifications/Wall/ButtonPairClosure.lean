module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonPairAPI.ButtonPair
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonProof.Riff

/-! The single and double button pair tests. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open ButtonProof

theorem buttonPairAPI : ButtonPairAPI where
  single {_ _ F _} c {_} e := by
    intro a ha α hα d
    let b : Prism F := Prism.mk α a ha hα
    exact tuneSingle e ((Flutter.center b c).dial (Sum.inl ∘ e))
      (.left .center e) d
  double {R S F C} c {σ} e := by
    intro a ha α hα d
    let b : Prism F := ⟨α,a,ha,hα⟩
    have : Finite σ := Finite.of_equiv _ e
    let I := S.Rung ⊕ σ
    obtain ⟨n,hn⟩ := (Set.finite_range (fun r : S.Rung => beat r + 1)).bddAbove
    let w : I → ℕ := Sum.elim beat (fun i => n + beat (e.symm i))
    let L : S.Rung → I := Sum.inl
    let J : S.Rung → I := Sum.inr ∘ e
    have l r : w (L r) = 0 + beat r := (Nat.zero_add _).symm
    have j r : w (J r) = n + beat r := by simp [w,J]
    have lt (r) : w (L r) < n := hn (Set.mem_range_self r)
    let Z : Flutter b c (I ⊕ I) := .center _ _
    let X := Z.dial (Sum.inl ∘ L)
    let Y := Z.dial (Sum.inr ∘ L)
    obtain ⟨p,hp,f⟩ := riff X Z w 0 (.left .center _) .center L l d
    obtain ⟨q,hq,g⟩ := riff (X.dial (Sum.inl ∘ J)) Y w n
      (.left (.left .center _) _) (.right .center _ lt) J j d
    let m : I → Note F I := Sum.elim p (q ∘ e.symm)
    have hm (i) : Pitch w i (m i) := by
      cases i with
      | inl => exact hp _
      | inr i => simpa [J] using! hq (e.symm i)
    obtain ⟨s,hs,h⟩ := pitch_hear m hm
    refine ⟨s,hs,fun t ht x y => ?_⟩
    let z : I ⊕ I → F.osc.ball := Sum.elim x y
    refine (and_congr (f t ht z) (g t ht z)).trans ?_
    simp_rw [← h]
    rw [Sum.forall]
    exact and_congr Iff.rfl e.symm.forall_congr_right.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
