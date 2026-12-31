module

public import OAI.NumberTheory.Langlands.WireSys.PullAttained
public import OAI.NumberTheory.Langlands.WireSys.DescentAt
import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.PP.CutsBasic

/-!
# Ascent of attainment to the ambient system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


universe u
variable {C D : Ac.{u}} [Tensor C] [Tensor D] (S : WireSys D) (F : TFun C D)

lemma descends_range [h : (S.pull F).Attained] (X Y : C) : S.Descends (F X) (F Y) := by
  let f := S.pullEmb F
  intro hy p
  obtain ⟨q,rfl⟩ : ∃ q, f.pair X Y q = p := ⟨S.map (F.mul X Y).hom p,S.map_inv_hom ..⟩
  obtain ⟨x,hx⟩ := h.descend hy q
  refine ⟨f x, ?_⟩
  rw [← f.pair_cyl, f.dist_pair, f.replicaDist_pair]
  exact hx

open Filter Topology

private lemma complete_of_retract {α β : Type*} [UniformSpace α] [UniformSpace β]
    {f : α → β} {g : β → α} (h : CompleteSpace β)
    (hf : UniformContinuous f) (hg : Continuous g) (e : Function.LeftInverse g f) :
    CompleteSpace α where
  complete {l} hl := by
    obtain ⟨b,hb⟩ := h.complete (hl.map hf)
    refine ⟨g b, ?_⟩
    have : Tendsto (g ∘ f) l (𝓝 (g b)) := hg.continuousAt.tendsto.comp hb
    rwa [e.id, tendsto_id'] at this

lemma attained_of_pull [h : (S.pull F).Attained]
    (gen : ∀ X : D, ∃ (B : C) (U : D) (i : Mor U (F B)) (q : Mor U X),
      S.pre i ⊥ = ⊥ ∧ S.map q ⊤ = ⊤)
    (amp : ∀ Y : D, ∃ (Z : D) (A : C), 0 < S.mass Z ∧ Nonempty (IsoA (Y ⊗ₒ Z) (F A))) :
    S.Attained where
  descend {X Y} := by
    obtain ⟨B,U,i,q,hi,hq⟩ := gen X
    obtain ⟨Z,A,hz,⟨e⟩⟩ := amp Y
    exact (((S.descends_range F B A).via_iso e |>.via_amp hz).sub i hi).quot q hq
  completeSpace X := by
    obtain ⟨B,U,i,q,hi,hq⟩ := gen X
    have hU := complete_of_retract (show CompleteSpace (S.pred (F B)) from h.completeSpace B)
      (S.lipschitz_map i).uniformContinuous (S.continuous_pre i)
      (fun _ => S.pre_map_of_le (by rw [hi]; exact bot_le))
    exact complete_of_retract hU (S.lipschitz_pre q).uniformContinuous (S.continuous_map q)
      (fun _ => S.map_pre_of_le (by rw [hq]; exact le_top))

end OAI.NumberTheory.Langlands.WireSys
