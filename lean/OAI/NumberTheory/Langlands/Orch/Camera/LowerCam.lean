module

public import OAI.NumberTheory.Langlands.PerformanceReprise

/-! # Lowering a camera through a functor fully faithful on its good values -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Orch.Camera
open scoped Ac

variable {A B C D : Ac.{0}} [Tensor A] {S : Orch B A} {T : Orch C A}
  {R : Orch D A} {M : Type} {i : AF C D}
  (c : Camera S T M) (b : T.Bridge R i)

abbrev lower : Camera S R M where
  high := c.high
  ok := c.ok
  obs m := (c.obs m).seq i
  bridge m := (c.bridge m).seq b
  test := c.test
  ray t := (c.ray t).post i

variable {c} (h : c.Clear)
  (ff : ∀ {m n x y}, c.ok m x → c.ok n y →
    Function.Bijective (@i.map (c.obs m x) (c.obs n y)))
include h ff

lemma Clear.lower : (c.lower b).Clear where
  ray_act t a x := by
    change i.map _ ≫ₐ _ = _ ≫ₐ (R.obj a).map (i.map ((c.ray t).app x))
    rw [Bridge.seq_go,Bridge.seq_go,← raₐ% AF.map_seq,h.ray_act,AF.map_seq,
      Mor.seq_assoc,Mor.seq_assoc,b.go_obj]
  ok_actor := h.ok_actor
  sharp f g x y e :=
    h.sharp _ _ x y ((e.and (x.and y)).mono fun _ ⟨a,p,q⟩ => (ff p q).1 a)
  lift {x y} live hl hx hy u nat := by
    choose f hf using fun m l => (ff (hx m l) (hy m l)).2 (u m l).hom
    choose g hg using fun m l => (ff (hy m l) (hx m l)).2 (u m l).inv
    let v m l : IsoA (c.obs m x) (c.obs m y) := ⟨f m l,g m l,by
        apply (ff (hx m l) (hx m l)).1
        rw [AF.map_seq,hf,hg,IsoA.hom_inv,AF.map_aid],by
        apply (ff (hy m l) (hy m l)).1
        rw [AF.map_seq,hf,hg,IsoA.inv_hom,AF.map_aid]⟩
    obtain ⟨e,w⟩ := h.lift live hl hx hy v (by
      intro m n t l k
      apply (ff (hx m l) (hy n k)).1
      change i.map (_ ≫ₐ f _ _) = i.map (f _ _ ≫ₐ _)
      rw [AF.map_seq,AF.map_seq,hf,hf]
      exact nat t l k)
    exact ⟨e,fun m l => (congrArg i.map (w m l)).trans (hf m l)⟩

end OAI.NumberTheory.Langlands.Orch.Camera
