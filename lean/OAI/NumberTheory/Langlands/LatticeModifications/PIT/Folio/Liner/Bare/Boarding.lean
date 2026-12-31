module
public import OAI.NumberTheory.Langlands.Reservoir.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Liner.Bare.Glide
public import OAI.NumberTheory.Langlands.CatExact

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open scoped Ac

open DG Filter Bench
variable {I D : Type} {M : Machine I} [AddCommGroup D]

namespace Folio
variable {ι : Type} (F : Folio M D ι)

namespace Liner
variable {F} [Serre.Available.{0}] {s : F.Setting} {l : F.Liner s}

namespace Bare

open _root_.CategoryTheory Reservoir
variable (n : l.Bare)
  {C D' : Type*} [Category* C] [Category* D']
  {y : F.seeds.Rep C} {J : s.E ⥤ D'} {Γ : C ⥤ D'} {p : F.Token}
  (r : Receipt y F.roll (l.view.cat ⋙ J) Γ p)
  (x : F.seeds.Obj) (hx : F.roll.live x p)

abbrev board (X) :
    Γ.obj (y.obj (F.plus x X)) ≅ J.obj (s.see (l.wire x p hx ⊗ₒ X)) :=
  r.iso (F.plus x X) hx ≪≫ J.mapIso (n.glide x X p hx).cat

lemma board_load [Rollout.Tools] (o : F.hedge.Open)
    (X Y : F.thread) (f : Thread.Arr X Y)
    (hf : Thread.Supported F.hedge.region f) :
    Γ.map (y.map (o.load x X Y f hf)) ≫ (n.board r x hx Y).hom =
      (n.board r x hx X).hom ≫ J.map (s.arr (Thread.left (l.wire x p hx) f)).cat := by
  let e := o.load x X Y f hf
  have h : CommSq (l.view.cat.map (F.roll.stroke e p))
      (n.glide x X p hx).cat.hom (n.glide x Y p hx).cat.hom
      (s.arr (Thread.left (l.wire x p hx) f)).cat :=
    ⟨n.glide_load o x X Y f hf p hx⟩
  exact ((CommSq.mk (r.square e hx hx)).vert_comp (h.map J)).w

end Bare
end Liner
end Folio
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
