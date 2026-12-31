module

public import OAI.NumberTheory.Langlands.PerformanceReprise
public import OAI.NumberTheory.Langlands.LatticeModifications.Correct
public import OAI.NumberTheory.Langlands.DG.Score
import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness
import OAI.NumberTheory.Langlands.AcReassociation

/-! # The camera on a concert over tester representations -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open _root_.CategoryTheory DG Orch
open scoped Ac

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} (S : Test ι) (M : Metal) {A : Ac.{0}} [Tensor A]
  {s : Concert M.C A} {t : Concert (S.Rep M.C) A}
  (h : s.Posts t)

@[instance_reducible]
def obs (p : S.Packet) := acFunctor (S.atPacket M.C p).h

def strand {p q} (u : p ⟶ q) : AT (S.obs M p) (S.obs M q) where
  app X := ((S.observe M.C).obj X).map u
  natural f := (((S.observe M.C).map f).naturality u).symm

abbrev printCam : Camera t.data s.data S.Packet where
  high := S.high
  ok p X := M.ok (S.obs M p X)
  obs := S.obs M
  bridge p := h.bridge (S.gen.obj p)
  test p q := p ⟶ q
  ray := S.strand M

variable {S M}

lemma print_ray {p q : S.Packet} (u : p ⟶ q) (a X) :
    (S.strand M u).app (t.data.obj a X) ≫ₐ ((S.printCam M h).bridge q |>.go a X).hom =
      ((S.printCam M h).bridge p |>.go a X).hom ≫ₐ
        (s.data.obj a).map ((S.strand M u).app X) := by
  let k p := ((S.printCam M h).bridge p).go a X
  have e : (s.data.obj a).map ((S.strand M u).app X) ≫ₐ (k q).inv =
      (k p).inv ≫ₐ (S.strand M u).app (t.data.obj a X) :=
    h.on_line a X (S.gen.map u)
  change _ ≫ₐ (k q).hom = (k p).hom ≫ₐ _
  apply (k p).inv_isIso.cancel_left.mp
  rw [← raₐ% e,IsoA.inv_hom,Mor.seq_aid,raₐ% IsoA.inv_hom]

variable [RoofLaw] (r : S.Resolves)
include r

private lemma print_sharp {x y} (f g : Mor x y)
    (hx : (S.printCam M h).Lit x) (hy : (S.printCam M h).Lit y)
    (e : ∀ᶠ p in S.high, (S.obs M p).map f = (S.obs M p).map g) :
    f = g :=
  (clean r).faithful hx hy f g e

lemma print_clear (ok : ∀ a X, M.ok X → M.ok (s.data.obj a X)) :
    (S.printCam M h).Clear where
  ray_act := print_ray h
  ok_actor p a x k := by
    let g := ((S.printCam M h).bridge p).go a x
    exact (clean r).ok ⟨g.hom,g.inv,g.hom_inv,g.inv_hom⟩ (ok a _ k)
  sharp := print_sharp h r
  lift {x y} live hl hx hy u natural := by
    obtain ⟨f,hf⟩ := (clean r).full live hl hx hy (fun p l => (u p l).hom) natural
    obtain ⟨g,hg⟩ := (clean r).full live hl hy hx (fun p l => (u p l).inv) (by
      intro p q t i j
      change _ ≫ₐ (u q j).inv = (u p i).inv ≫ₐ _
      apply (u p i).hom_isIso.cancel_left.mp
      erw [← raₐ% natural t i j,IsoA.hom_inv,Mor.seq_aid,raₐ% IsoA.hom_inv]
      rfl)
    change ∀ p i, (S.obs M p).map f = (u p i).hom at hf
    change ∀ p i, (S.obs M p).map g = (u p i).inv at hg
    refine ⟨⟨f,g,?_,?_⟩,hf⟩
    · apply print_sharp h r _ _ (hl.mono hx) (hl.mono hx)
      refine hl.mono fun p i => ?_
      erw [AF.map_seq,AF.map_aid,hf p i,hg p i,IsoA.hom_inv]
    · apply print_sharp h r _ _ (hl.mono hy) (hl.mono hy)
      refine hl.mono fun p i => ?_
      erw [AF.map_seq,AF.map_aid,hf p i,hg p i,IsoA.inv_hom]

end OAI.NumberTheory.Langlands.LatticeModifications.Test
