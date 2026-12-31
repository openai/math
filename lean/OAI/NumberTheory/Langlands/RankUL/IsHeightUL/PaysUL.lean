module

public import OAI.NumberTheory.Langlands.RankUL.IsHeightUL.HeightUL
public import OAI.NumberTheory.Langlands.RankUL.WindowUL
import OAI.NumberTheory.Langlands.HeightULBasic

@[expose] public section

namespace OAI.NumberTheory.Langlands.RankUL.IsHeightUL

open Filter Topology

variable {C : Ac} {I : Type} {U : UFrame I} {S : I → RankPP C ℝ} {T : RankPP C ℝ}
  {Q : RankPP.UL U S T} {h : ∀ i, (S i).Height} {k : T.Height}

theorem pays {J : Type*} [Fintype J] {w : I → J → ℝ} {v : J → ℝ}
    {W : ∀ i, J → (S i).Window} {V : J → T.Window}
    (a : Q.IsHeightUL h k)
    (b : ∀ j, Q.WindowUL (fun i => W i j) (V j))
    (hw : ∀ j, Tendsto (fun i => w i j) U.f (𝓝 (v j)))
    (hp : ∀ᶠ i in U.f, (h i).Pays (w i) (W i)) :
    k.Pays v V := by
  intro X x y
  obtain ⟨p,rfl,hp'⟩ := a.recover x
  obtain ⟨q,rfl,hq'⟩ := a.recover y
  rw [← Q.cls_sup, ← Q.cls_inf]
  refine (add_le_add (add_le_add (a.le_limUnder _) (a.le_limUnder _)) le_rfl).trans ?_
  exact le_of_tendsto_of_tendsto
    (((U.tendsto_compact_limUnder _).add (U.tendsto_compact_limUnder _)).add
     (ENNReal.tendsto_ofReal (tendsto_finsetSum _ fun j _ =>
        (hw j).mul ((b j).tendsto_bonus p q))))
    (hp'.add hq') (hp.mono fun i hi => hi (p i) (q i))

end OAI.NumberTheory.Langlands.RankUL.IsHeightUL
