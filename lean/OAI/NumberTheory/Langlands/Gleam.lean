module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Spotlight
public import OAI.NumberTheory.Langlands.DG.Mist
import OAI.NumberTheory.Langlands.DG.GermFamily.Silence

/-!
# Uniformity upstairs

Halo proxy criterion for comparisons in a germ.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands
open _root_.CategoryTheory Filter DG
open scoped Ac
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

namespace LatticeModifications.Scene

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
  {D : DGCat.{0}} [Stable D] {B : Ac.{0}} [Tensor B]
  (p : Mist)

def Haze (A : Scene L) (m : Seal.Mode)
    (F : Enh (A.sec m).C (p.s (A.sec m).C).cat) : Prop :=
  ∃ G, A.Inner m G ∧ F = (p.melt _).comp G

namespace Acoustic

lemma haze_orth {F G} (a : A.Haze p m F) (b : A.Haze p m G) :
    (A.seal m).Orth F G := by
  obtain ⟨F,a,rfl⟩ := a
  obtain ⟨G,b,rfl⟩ := b
  intro i k x y h g
  exact (p.s _).diagonal_zero (entry_orth a b i h g)

variable [SealLaw]

omit [SealLaw] in
private lemma echo_diagonal {B : SealBase} {z : Seal B} (s : GermFamily)
    [CountableInterFilter s.l]
    {F : Enh z.S D} (h : z.Echo m F) :
    z.Echo m ((s.diagonal D).enh.comp F) where
  up a i x u v := by
    rw [DGCat.Obj.comp_assoc, Strict.enh_comp]
    exact s.diagonalSeq (h.up a i x u v)
  down a i x u v := by
    rw [DGCat.Obj.comp_assoc, Strict.enh_comp]
    exact s.diagonalTwr (h.down a i x u v)

lemma through (s : A.Acoustic m) : Audible (A.gen m) (A.Haze p m) := by
  refine s.audible_of ?_ (haze_orth p)
  rintro _ ⟨F,a,rfl⟩
  exact echo_diagonal (p.s (A.sec m).C) (entry_echo (s.ready.clear m) a)

attribute [local irreducible] DGCat.Obj.comp

lemma like (s : A.Acoustic m)
    (t : Performance (A.sec m).C B)
    (inner : ∀ a, A.Inner m (t.actor a)) (a b : B)
    (u : p.I → ∀ x, IsoA (t.data.obj a ((A.gen m).seat x)) (t.data.obj b ((A.gen m).seat x)))
    (nat : ∀ {x y} (e : A.seed.edge x y), ∀ᶠ j in p.l,
      (t.data.obj a).map ((A.gen m).speak e) ≫ₐ (u j y).hom =
        (u j x).hom ≫ₐ (t.data.obj b).map ((A.gen m).speak e)) :
    p.Like (t.actor a) (t.actor b) := by
  let f a := (t.perform.obj a).seq (p.fogOver _)
  have eq a : (f a).enh = (p.melt _).comp (t.actor a) :=
    OverAF.seq_enh (t.perform.obj a) (p.fogOver _)
  have mem a : A.Haze p m (f a).enh := ⟨_,inner a,eq a⟩
  rw [Mist.Like,← eq,← eq]
  apply (s.through p).iso (mem a) (mem b) (fun x => p.mixIso (fun j => u j x))
  intro x y e
  exact p.mixIso_square (nat e)

end Acoustic
end LatticeModifications.Scene

lemma AF.Thread.lift_iso {C D : Ac} {i : AF C D}
    (iso : ∀ {x y} (u : Mor x y), (i.map u).IsIso → u.IsIso)
    {x y : C} {a b : D} {p : IsoA a (i x)} {q : IsoA b (i y)} {f : IsoA a b}
    (h : i.Thread p q f.hom) :
    ∃ u : IsoA x y, f.hom ≫ₐ q.hom = p.hom ≫ₐ i.map u.hom := by
  obtain ⟨u,e⟩ := h
  have t := f.hom_isIso.seq q.hom_isIso
  rw [e] at t
  exact ⟨(iso u (.of_seq_right t p.hom_isIso)).iso,e⟩

namespace DG.Halo
variable {C D : DGCat.{0}} [Stable C] [Stable D] {B : Ac.{0}} [Tensor B]
  {Q : Graph} {X : Q.Rep C.Obj} {i : AF C.triCat.ac D.triCat.ac}
  {T : Orch D.triCat.ac B} (w : Halo X i T)

/-- Wavering isomorphisms through halo lifts. -/
def Gleam (p : Mist) (a b : B) : Prop :=
    ∃ t : p.I → ∀ x, IsoA (T.obj a (i (X.seat x))) (T.obj b (i (X.seat x))),
    (∀ j x, i.Thread (w.via x a) (w.via x b) (t j x).hom) ∧
    ∀ {x y} (e : Q.edge x y), ∀ᶠ j in p.l,
      (T.obj a).map (i.map (X.speak e)) ≫ₐ (t j y).hom =
        (t j x).hom ≫ₐ (T.obj b).map (i.map (X.speak e))

end DG.Halo

namespace LatticeModifications.Scene.Spotlight

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
  {D : DGCat.{0}} [Stable D] {B : Ac.{0}} [Tensor B]
  {q : Lab.Prices ι D} {r : ℝ} {i : (A.sec m).C ⟶ D}
  {t : Concert D B}
  {w : Halo (A.gen m) (acFunctor i.rep.h) t.data}

lemma cloudy [SealLaw] (z : Spotlight t w) (s : A.Acoustic m)
    (c : L.Clear m q) (hi : A.Runs m q r i) {p : Mist} {a b} (g : w.Gleam p a b) :
    p.Like (z.play.actor a) (z.play.actor b) := by
  have booth := s.booth c hi
  obtain ⟨v,k,r⟩ := g
  choose u d using fun j x =>
    ((k j x).near (z.near x a) (z.near x b)).lift_iso booth.iso
  apply s.like p _ z.inner a b u
  intro x y e
  refine (r e).mono (fun j hj => ?_)
  have inj : Function.Injective (@(acFunctor i.rep.h).map (z.play.data.obj a ((A.gen m).seat x))
      (z.play.data.obj b ((A.gen m).seat y))) :=
    booth.sharp (.inr ⟨e⟩) (z.inner a) (z.inner b)
  apply inj
  have nat a := (z.pair.square a).cmp.natural ((A.gen m).speak e)
  dsimp only [AF.seq_map] at nat
  apply ((z.pair.square a).cmp.app ((A.gen m).seat x)).hom_isIso.cancel_left.mp
  rw [AF.map_seq,AF.map_seq,← Mor.seq_assoc,← nat,Mor.seq_assoc,
    ← d, ← Mor.seq_assoc,hj,Mor.seq_assoc,nat,← Mor.seq_assoc,d,Mor.seq_assoc]

end LatticeModifications.Scene.Spotlight
end OAI.NumberTheory.Langlands
