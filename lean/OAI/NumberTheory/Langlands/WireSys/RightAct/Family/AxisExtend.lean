module

public import OAI.NumberTheory.Langlands.WireSys.RightAct.Family
public import OAI.NumberTheory.Langlands.WireSys.EmbOver.OverAttained
import OAI.NumberTheory.Langlands.WireSys.RightAct.ProductLaw

/-!
# Axis extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.RightAct

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {R S T : WireSys C} {G : Type} [Group G]
variable {a : S.RightAct G} {I J K : Type} {X : C}

variable (P : a.Family) [P.Valid] [Finite J]
variable {D : Ac.{0}} [Tensor D] {W : WireSys D} {F : TFun C D}
  (e : (P.D J).EmbOver F W)

theorem Family.maps_of_axis {V : W.Sub} (h : V.AttainClosed)
    (hf : ∀ (j : J) {X} (p : S.pred X), V.mem (e (P.axis j p)))
    (p : (P.D J).pred X) :
    V.mem (e p) := by
  have htop : ⊤ ≤ e.comap V := by
    rw [← P.generated]
    exact Sub.attain_le (iSup_le fun j _ _ ⟨q, hq⟩ => hq ▸ hf j q) (e.attainClosed_comap h)
  exact htop (p := p) trivial

theorem Family.eval_of_axis {M : Type*} [Monoid M] (b : W.SubRightAct M)
    (h : ∀ {X} (p : (P.D J).pred X), b.sub.mem (e p)) (k : (P.D J).Emb (P.D J)) (z : M)
    (hf : ∀ (j : J) {X} (q : S.pred X), e (k (P.axis j q)) = b.eval z (e (P.axis j q)))
    (p : (P.D J).pred X) :
    e (k p) = b.eval z (e p) := by
  let g := (e.lift b.sub h).toEmb
  let f := (b.action.act z).pull F
  have eq : g.comp k = f.comp g := by
    apply P.hom_ext
    intro j Y q
    refine b.sub.incl.injective (X := F Y) ?_
    exact (hf j q).trans (b.eval_of_mem z (h _))
  have : g (k p) = f (g p) := show (g.comp k) p = (f.comp g) p from eq ▸ rfl
  exact (congrArg (b.sub.incl.app (X := F X)) this).trans (b.eval_of_mem z (h p)).symm

end OAI.NumberTheory.Langlands.WireSys.RightAct
