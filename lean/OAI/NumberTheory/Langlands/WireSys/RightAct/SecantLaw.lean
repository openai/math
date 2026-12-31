module

public import OAI.NumberTheory.Langlands.WireSys.RightAct.Blocks
public import OAI.NumberTheory.Langlands.WireSys.RightAct.Assemble
public import OAI.NumberTheory.Langlands.WireSys.UL.ULHom
public import OAI.NumberTheory.Langlands.WireSys.UL.ULFull
public import OAI.NumberTheory.Langlands.RankUL.ULOps
public import OAI.NumberTheory.Langlands.WireSys.ULExist

/-!
# Products and secants from separation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.RightAct

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {R S T : WireSys C} {G : Type} [Group G]
variable {a : S.RightAct G} {I J K : Type} {X : C}

open Filter Topology

variable {t : G → ℝ} {z : I → J → G} {U : UFrame I}

theorem productLaw_lift (Q : UL U (fun _ => T) R) (hc : S.Common T)
    (e : I → J → S.Emb T)
    (h : ∀ (s : Finset J) {X} (p : J → S.pred X),
      Tendsto (fun i => rk (s.inf fun j => e i j (p j))) U.f (𝓝 (a.price s p))) :
    a.ProductLaw (fun j => Q.lift (fun i => e i j)) where
  common := hc.trans Q.diag.common
  glb s _ p := by
    simp only [UL.lift_app, ← RankUL.cls_finset_inf]
    rw [tendsto_nhds_unique (Q.tendsto_rk _) (h s p)]
    exact a.price_glb ..

namespace Separates

theorem secant (h : a.Separates t)
    (hz : ∀ j k, j ≠ k → Tendsto (fun i => |t (z i j) - t (z i k)|) U.f atTop)
    (Q : UL U (fun _ => S) R) :
    a.ProductLaw (fun j => Q.lift (fun i => a.act (z i j))) :=
  productLaw_lift Q (.refl S) (fun i j => a.act (z i j)) fun s _ p => h.tendsto s p hz

theorem multiSecant [Finite K] (h : a.Separates t) (hc : Clock t)
    {g : K → S.Emb T} (hg : a.ProductLaw g) (f : J → K)
    (hz : ∀ j k, f j = f k → j ≠ k →
      Tendsto (fun i => |t (z i j) - t (z i k)|) U.f atTop)
    (Q : UL U (fun _ => T) R) :
    a.ProductLaw (fun j => Q.lift (fun i => (g (f j)).comp (a.act (z i j)))) :=
  productLaw_lift Q hg.common (fun i j => (g (f j)).comp (a.act (z i j))) fun s _ p =>
    h.blocks hc hg s p f hz

theorem products_valid [RankQuotients.{0}] [S.Independent] [S.Attained]
    (h : a.Separates t) (hc : Clock t) : a.products.Valid := by
  apply products_valid_of_canPlace
  intro J _
  obtain ⟨z, -, hz⟩ := hc.escapes J
  let U : UFrame ℕ := ⟨Ultrafilter.of atTop⟩
  obtain ⟨R, ⟨Q⟩⟩ := (bdd_const U S).exists_ul
  exact ⟨R, Q.attained, Q.independent, _, h.secant (z := z) (U := U)
    (fun j k he => (hz j k he).mono_left (Ultrafilter.of_le _)) Q⟩

end Separates
end OAI.NumberTheory.Langlands.WireSys.RightAct
