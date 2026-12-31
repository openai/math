module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Sharp
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Loader

/-! # Recognizing via the raw generators -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache
open _root_.CategoryTheory Supply PIT DG Shuttle

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
variable (D : DGCat.{0}) [Stable D] [MoritaLaw]

attribute [local irreducible] DGCat.instCategoryObj cpx.ι

omit [Stable D] [MoritaLaw] in
private lemma natural (h : Hinged H v)
    (F G : Raw H v ⥤ D.Obj) [F.Additive] [G.Additive]
    (f : ∀ i, F.obj ((caught H v).obj i) ⟶ G.obj ((caught H v).obj i))
    (n : ∀ {i j} (e : H.grove.graph.edge i j),
      F.map ((caught H v).map e) ≫ f j = f i ≫ G.map ((caught H v).map e))
    {x y : Raw H v} (g : x ⟶ y) :
    F.map g ≫ f (index y) = f (index x) ≫ G.map g :=
  h.naturality (F := F) (G := G) (fun e => @n (index x) (index y) e) g

lemma keen_raw (h : Hinged H v) :
    Keen ((caught H v).post (cpx.ι _)) D := by
  intro F G q
  have b := (cpx.control D).bijective (F := F) (G := G)
    (fun x y => q (index x) (index y))
  constructor
  · intro f g eq
    exact b.injective (NatTrans.ext (funext fun x => eq (index x) trivial))
  · intro f n
    have n' {i j} (e : H.grove.graph.edge i j) :
        (cpx.ι _ ⋙ F.h).map ((caught H v).map e) ≫ f j trivial =
        f i trivial ≫ (cpx.ι _ ⋙ G.h).map ((caught H v).map e) :=
      n e trivial trivial
    let t : cpx.ι _ ⋙ F.h ⟶ cpx.ι _ ⋙ G.h :=
      ⟨fun x => f (index x) trivial, fun _ _ g =>
        natural D h (cpx.ι _ ⋙ F.h) (cpx.ι _ ⋙ G.h) (fun i => f i trivial) n' g⟩
    obtain ⟨g,e⟩ := b.surjective t
    exact ⟨g, fun i _ => NatTrans.congr_app e ((caught H v).obj i)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
