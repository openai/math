module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Oratorio.Orchestra
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Amplifying an orchestra
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

section

variable {S : Ac.{0}} [Tensor S] [Abel S] {s : GridShape}
variable {L : Layout S s}
variable {C : TriCat.{0}} {E : Ac.{0}} [Abel E] {G : Grid s C E}
variable {y : Seed L G} {a b : S} {U : L.Mask a} {V : L.Mask b}

def Seed.back (y : Seed L G) (l) (e : IsoA (y.w b) (y.w a)) :
    IsoA (y.real (L.wire l ⊗ₒ b)) (y.real (L.wire l ⊗ₒ a)) :=
  (y.run l b).trans (((G.eval l).iso e).trans (y.run l a).symm)

lemma Seed.Presents.amplify {T : C.ac} {f : Mor (y.w a) T} (hf : y.Presents U f)
    (e : IsoA (y.w b) (y.w a)) (pos : G.Pos (y.w b))
    (h : ∀ l, (y.back l e).hom.push (y.real.sub (V l)) = y.real.sub (U l)) :
    y.Presents V (e.hom ≫ₐ f) := by
  refine ⟨⟨pos,hf.epi.target,fun l => ?_⟩,fun l => ?_⟩
  · rw [AF.map_seq]
    exact ((G.eval l).iso e).hom_epic.seq (hf.epi.epic l)
  · have t : y.output (e.hom ≫ₐ f) l = (y.back l e).hom ≫ₐ y.output f l := by
      simp [back,output]
    rw [t,Mor.ker_seq,hf.ker,← h,(y.back l e).hom_monic.pull_push]

end

namespace Oratorio.Orchestra

open Gauge

variable [Serre.Available.{0}]
variable {I : Type} {g : Gauge I} {v : I → Venue} {s : Format} (x : Orchestra g v s)
variable {B a : house v} (h : (tempo g v).bat B)

def insert (B a : house v) (h : (tempo g v).bat B) :
    IsoA (x.seed.w (B ⊗ₒ a)) (x.seed.w a) :=
  (x.root _).isoA (x.root _) (fun i => (x.p i).insert (B i) (a i) (h i))

lemma patch_inv (l) (a : house v) :
    Aspect (x.view l (x.root a)) (.refl _) (x.patch l a).inv
      (fun i => ((x.X i).seed.run l (a i)).inv) :=
  Aspect.inv (e := fun i => (x.X i).seed.run l (a i)) (x.patch_recipe l a)

lemma back (l) (a : house v) :
    (x.seed.back l (x.insert B a h)).hom =
      g.arrow (fun i => ((x.X i).move l (B i) (a i) (h i)).hom) :=
  ((x.patch_recipe l _).seq ((x.aspect l (x.root (B ⊗ₒ a)) (x.root a)
    (fun i => ((x.p i).insert (B i) (a i) (h i)).hom)).seq (x.patch_inv l a))).raw_eq


lemma push (l) (U : Sb (x.L.wire l ⊗ₒ a)) :
    (x.seed.back l (x.insert B a h)).hom.push (x.seed.real.sub (amp B U)) =
      x.seed.real.sub U := by
  rw [x.back, x.sub ((coords_self U).amp B), x.sub (coords_self U)]
  erw [← sub_push]
  exact congrArg (fun u => g.sub u) (funext fun i => (x.p i).good.insert _ _ _ (h i) _)

variable [BUP.Law]

lemma amplify {U : x.L.Mask a} {T : x.C.ac} {f : Mor (x.seed.w a) T}
    (hf : x.seed.Presents U f) :
    x.seed.Presents (fun l => amp B (U l)) ((x.insert B a h).hom ≫ₐ f) :=
  hf.amplify _ (x.pos _) (fun l => x.push h l (U l))

lemma good : x.seed.Good (tempo g v) :=
  ⟨x.grid_good,x.detector.exact,x.detector.null,x.pos,x.edge,
    fun h hf => ⟨_,x.amplify h hf⟩⟩

end Oratorio.Orchestra
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
