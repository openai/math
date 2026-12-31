module

public import OAI.NumberTheory.Langlands.WireSys.PullSub
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Attainment closure over wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C D : Ac} [Tensor C] [Tensor D] {S : WireSys C} {T : WireSys D}
  {F : TFun C D}

theorem EmbOver.attainClosed_comap (f : S.EmbOver F T) {V : T.Sub} (h : V.AttainClosed) :
    (f.comap V).AttainClosed := by
  intro X p hp
  apply h
  intro ε hε
  obtain ⟨Y,q,hY,hq,d⟩ := hp ε hε
  refine ⟨F Y, T.map (F.mul X Y).inv (f q), f.mass_eq _ ▸ hY, V.map _ hq, ?_⟩
  rwa [← T.dist_map_hom (F.mul X Y), T.map_hom_inv, ← f.app_cyl, f.dist_app, ← f.mass_eq]

end OAI.NumberTheory.Langlands.WireSys
