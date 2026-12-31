module

public import OAI.NumberTheory.Langlands.Carry
public import OAI.NumberTheory.Langlands.Law.Tri

/-!
# Direct images of bound PP conditions
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law
open scoped Ac

variable {C A : Ac.{0}}

namespace Binder

open CategoryTheory.Langlands

variable {x y : C} (V : Binder x)

/-- Encode membership z ∈ f(V) by
(z,0)=(f(u),p(u)+q(v)). -/
def push (f : Mor x y) : Binder y :=
  ⟨_,_,bip.inl,tri f V.leg V.var⟩

variable [Abel A]

private theorem solve {X Y Z W : A} (f : Mor X Y) (h : Mor X W) (g : Mor Z W) :
    bip.inl.pull (tri f h g).range = f.push (h.pull g.range) := by
  ext z
  constructor
  · rintro ⟨v,hv⟩
    unfold tri at hv
    simp [bip.inl_apply] at hv
    refine ⟨_,⟨-(bip.snd.act v),?_⟩,hv.1⟩
    rw [Mor.map_neg]
    exact (eq_neg_of_add_eq_zero_left hv.2).symm
  · rintro ⟨u,⟨v,hv⟩,rfl⟩
    refine ⟨bip.pair u (-v),?_⟩
    simp [tri,hv,bip.inl_apply]

theorem push_cut (f : Mor x y) (F : AF C A) :
    (V.push f).cut F = (F.map f).push (V.cut F) := by
  unfold cut push
  dsimp only
  rw [← (F.bipIso y V.dst).hom_monic.pull_push ((F.map _).range),
    ← Mor.seq_pull,AF.bipIso_inl_hom,← Mor.range_seq,tri.map,
    (F.bipIso ..).hom_epic.range_seq,solve]

variable [Tensor A] {a b : A} (W : Binder (packet x a))

def send (f : Mor a b) : Binder (packet x b) :=
  W.push ((BoxAc.box C A).map (aid x) f)

theorem send_on (f : Mor a b) (F : AF C A) :
    (W.send f).on F = (F x ◁ₐ f).push (W.on F) := by
  rw [on,send,push_cut]
  change (F.map (aid x) ⊗ₐ f).push _ = _
  rw [F.map_aid]

end Binder

namespace Pivot
variable [Tensor A] [Abel A] {F G : AF C A}
variable (v : Pivot F G) {a b : A} (V : Binder (packet v.x a)) (f : Mor a b)

theorem sendD : (v.l ◁ₐ f).push (v.portD V) ≤ v.portD (V.send f) := by
  rw [portD,portD,V.send_on,Mor.push_le_iff,← Mor.seq_pull,wl_seq_wr,
     ← wr_seq_wl _ f,Mor.seq_pull]
  exact fun u hu => ⟨_,hu,rfl⟩

theorem sendE : v.portE (V.send f) = (v.r ◁ₐ f).push (v.portE V) := by
  rw [portE,portE,V.send_on,← Mor.seq_push,← Mor.seq_push,wr_seq_wl,wl_seq_wr]

end Pivot
end OAI.NumberTheory.Langlands.Law
