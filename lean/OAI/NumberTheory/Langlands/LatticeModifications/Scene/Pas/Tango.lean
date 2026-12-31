module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Pas
public import OAI.NumberTheory.Langlands.DG.Graph.Ride
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Edges under the dance -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene.Pas

open _root_.CategoryTheory DG Filter Orch Active
open scoped Ac

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
  {D : DGCat.{0}} [Stable D] {B C : Ac.{0}} [Tensor B]
  {i : (A.sec m).C ⟶ D} {t : Concert D B}
  {F : AF B C} {M : Type} {T : Orch C B} {s : T.Sound}
  {c : Camera t.data T M}
  {z : (ActionA.regular B).ModData (T.action s) F}
  {R : Store.{0}} {N : Ac.{0}} {r : A.seed.Carriage N} {j : AF N B}
  {p : Pas (F := F) i c r j} {V : z.active.Vault R}
  {ρ : R.Region} {rank : B → ℝ}
  {v : p.Script}

def Seedlike (A : Scene L) (m) (w : (A.sec m).C.triCat.ac) : Prop :=
  ∃ x, Nonempty (IsoA w ((A.gen m).seat x))

lemma seed (A : Scene L) (m) (x) : Seedlike A m ((A.gen m).seat x) :=
  ⟨x,⟨.refl _⟩⟩

lemma Dance.seeds [DirectedStore R] (d : p.Dance V ρ rank)
    (span : ∀ a, ∃ b, rank a = rank (j b)) (x a) :
    Seedlike A m (d.play.data.obj a ((A.gen m).seat x)) := by
  obtain ⟨b,e⟩ := span a
  obtain ⟨u⟩ := R.stageMist.same (d.uniform e) ((A.gen m).obj x)
  exact ⟨_,⟨(acIso u).trans (d.sit x b)⟩⟩

variable (tr : p.Tracks V v)
include tr

lemma Tracks.lit (x) : c.Lit (acFunctor i.rep.h ((A.gen m).seat x)) :=
  (tr.high x).mono (tr.good x)

lemma Tracks.piece (x n l) : Piece (p.row x n l) := by
  obtain ⟨_,e,-⟩ := tr.header x n l
  exact ⟨_,e⟩

variable {q : Lab.Prices ι D} {k : ℝ}
  (ac : A.Acoustic m) (hi : A.Runs m q k i)

include ac hi

lemma Tracks.detect {x y} (hx : Seedlike A m x) (hy : Seedlike A m y)
    {f g : Mor x y}
    (h : ∀ᶠ n in c.high, (c.obs n).map ((acFunctor i.rep.h).map f) =
      (c.obs n).map ((acFunctor i.rep.h).map g)) : f = g := by
  obtain ⟨u,⟨a⟩⟩ := hx
  obtain ⟨w,⟨b⟩⟩ := hy
  apply b.hom_isIso.cancel_right.mp
  apply a.inv_isIso.cancel_left.mp
  apply ac.inj_seed hi
  exact tr.clear.sharp _ _ (tr.lit u) (tr.lit w) (h.mono fun n e => by
    simp only [AF.map_seq,e])

namespace Dance

variable (ch : p.Choreography V ρ v) (d : p.Dance V ρ rank)
include ch

lemma edge {x y} (e : A.seed.edge x y) (a) :
    (d.play.data.obj (j a)).map ((A.gen m).speak e) ≫ₐ (d.sit y a).hom =
      (d.sit x a).hom ≫ₐ (A.gen m).speak (r.edge e a) := by
  apply tr.detect ac hi ⟨_,⟨d.sit x a⟩⟩ (seed ..)
  refine ((tr.high x).and (tr.high y)).mono fun n ⟨u,w⟩ => ?_
  have u' := (ch.live x a n).mp u
  have w' := (ch.live y a n).mp w
  apply (tr.piece _ n w').cancel
  have h := (d.pair.seq (c.bridge n)).grow_obj z (tr.edge e n u w) (j a)
  dsimp only [AF.seq_map] at h
  simp only [AF.map_seq,Mor.seq_assoc]
  rw [d.realize _ _ _ w,raₐ% h,ch.spectate _ _ _ _ _ u',tr.edge _ _ u',raₐ% d.realize _ _ _ u]

lemma push (x) {a b} (f : Mor a b) :
    (d.play.data.map (j.map f)).app ((A.gen m).seat x) ≫ₐ (d.sit x b).hom =
      (d.sit x a).hom ≫ₐ (A.gen m).speak (r.push x f) := by
  apply tr.detect ac hi ⟨_,⟨d.sit x a⟩⟩ (seed ..)
  refine (tr.high x).mono fun n u => ?_
  have u' := (ch.live x a n).mp u
  apply (tr.piece _ n ((ch.live x b n).mp u)).cancel
  have h := (d.pair.seq (c.bridge n)).grow_cross z (p.row x n u) (j.map f)
  dsimp only [AF.seq_map] at h
  simp only [AF.map_seq,Mor.seq_assoc]
  rw [d.realize _ _ _ u,raₐ% h,ch.push _ _ _ _ u',tr.edge _ _ u',raₐ% d.realize _ _ _ u]

lemma rides [Tensor N] (f : TFun N B) (e : j = f.toAF) :
    r.Rides (A.gen m).trace (d.play.action.restrict f) := by
  subst j
  refine ⟨d.sit,?_,?_⟩
  · intro x y u a
    change (d.play.data.action d.play.sound).map _ (f.map (aid a)) ≫ₐ _ = _
    rw [AF.map_aid,action_aid]
    exact d.edge tr ac hi ch u a
  · intro x a b g
    change (d.play.data.action d.play.sound).map (aid _) (f.map g) ≫ₐ _ = _
    rw [action_aid_left]
    exact d.push tr ac hi ch x g

end Dance
end OAI.NumberTheory.Langlands.LatticeModifications.Scene.Pas
