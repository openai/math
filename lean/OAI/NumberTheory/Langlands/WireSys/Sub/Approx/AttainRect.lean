module

public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.NumberTheory.Langlands.WireTransverse
import OAI.NumberTheory.Langlands.WireSys.Interchange
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.TensorPP.Spectate

/-! With transversality, approximate attainment can use arbitrary spectator cuts. -/

public section
namespace OAI.NumberTheory.Langlands.WireSys.Sub

open scoped Ac

lemma Approx.rect {C : Ac} [Tensor C] {S : WireSys C} [S.HasTransverse] [S.Independent]
    {U : S.Sub} {X} {x : S.pred X}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (Z : C) (z : S.pred Z), 0 < rk z ∧
      ∃ p, U.mem p ∧ dist p (S.ten.rect x z) ≤ ε * rk z) :
    U.Approx x := by
  intro ε hε
  obtain ⟨δ,d,q⟩ := exists_between hε
  obtain ⟨Z,z,hz,p,hp,e⟩ := h _ d
  obtain ⟨Y,hY⟩ := S.exists_mass _ hz.le
  obtain ⟨W,f,hW,k⟩ := S.transverse Z Y
  have m : S.mass (Y ⊗ₒ W) = rk z := by rw [mass_tensor,hY,hW,mul_one]
  have t : S.map f (S.ten.cyl W z) = ⊤ :=
    eq_of_le_of_rk_ge le_top (by rw [S.rk_top,m,k,hY,min_self])
  have a : S.ten.cyl12 W (S.ten.rect x z) = S.ten.rect x (S.ten.cyl W z) := by
    unfold TensorPP.cyl12 TensorPP.rect
    rw [S.ten.cyl_inf, S.map_hom_inf, S.ten.cyl_assoc, S.ten.lcyl_cyl_eq]
    rfl
  have b : S.map (X ◁ₐ f) (S.ten.cyl12 W (S.ten.rect x z)) =
      S.ten.cyl (Y ⊗ₒ W) x := by
    rw [a,TensorPP.Interchange.right S.interchange,t,S.ten.rect_top]
  refine ⟨_, S.map (X ◁ₐ f) (S.ten.cyl12 W p), hz.trans_eq m.symm,
    U.map _ (U.map _ (U.cyl W hp)), ?_⟩
  rw [dist_comm,← b,m]
  apply (S.dist_map ..).trans_lt
  rw [dist_cyl12,hW,mul_one]
  exact e.trans_lt (mul_lt_mul_of_pos_right q hz)

end OAI.NumberTheory.Langlands.WireSys.Sub
