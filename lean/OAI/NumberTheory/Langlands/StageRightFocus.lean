module

public import OAI.NumberTheory.Langlands.Halo
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Acoustic
public import OAI.NumberTheory.Langlands.DG.Graph.Rep.Span
import OAI.NumberTheory.Langlands.DG.Graph.Rep.SpanExtend
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect
import OAI.NumberTheory.Langlands.DG.UnderlyingFunctor

/-! # Sparse spotlight

We take through-display lifts on the chosen subpresentation only.
To lift each actor, we lift its generators on that subpresentation
and then extend that lift to all generators via resolution.
-/

public noncomputable section
open OAI.NumberTheory.Langlands DG CategoryTheory
open scoped Ac

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

namespace OAI.NumberTheory.Langlands.DG
variable {C D : DGCat.{0}} {Q J : Graph}
  {X : Q.Rep C.Obj} {j : J.Map Q}
  {R : Enh C D → Prop}

theorem Audible.sparse (h : Audible X R) (r : X.Resolves j) :
    Audible (X.pre j) R where
  ext {F G} hF hG {u v} e := h.ext hF hG fun i => by
    obtain ⟨k,z,_⟩ := r.cover i
    rw [← cancel_epi (F.h.map z.hom), atV_nat, atV_nat]
    exact congrArg (· ≫ _) (e k)
  lift hF hG t := by
    obtain ⟨u,p⟩ := r.post_extend t
    obtain ⟨a,w⟩ := h.lift hF hG u
    exact ⟨a,fun k => (w _).trans (p k)⟩

theorem Booth.sparse [Stable C] [Stable D] {i : AF C.triCat.ac D.triCat.ac}
    {I : OverAF i} {P} (h : Booth I X P R) (r : X.Resolves j) :
    Booth I (X.pre j) P R where
  inner := h.inner.sparse r
  outer := h.outer.sparse r
  see := h.see
  id := h.id
  seq := h.seq
  iso := h.iso
  sharp e := h.sharp (e.imp (congrArg _) (Nonempty.map j.map))

end OAI.NumberTheory.Langlands.DG

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene.Acoustic

open Lab
variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
  {D : DGCat.{0}} [Stable D] {B : Ac.{0}} [Tensor B]
  {q : Prices ι D} {r : ℝ} {i : (A.sec m).C ⟶ D}
  {t : Concert D B}
  {J : Graph} {j : J.Map A.seed}
  {w : Halo ((A.gen m).pre j) (acFunctor i.rep.h) t.data}

variable (s : A.Acoustic m) (c : L.Clear m q) (hi : A.Runs m q r i)
include s hi

private lemma sharp_seed (x y) :
    Function.Injective (i.h.map (X := (A.gen m).obj x) (Y := (A.gen m).obj y)) := by
  obtain ⟨z,hz,p,h,k⟩ := s.narrow x y
  intro u v e
  rw [← sub_eq_zero]
  exact (hi hz).display'.short_zero h k (by rw [Functor.map_sub,e,sub_self])

variable [SealLaw] (d : (A.gen m).Resolves j)
include c d

private lemma sparse_inner {F} (hf : A.Entry m q F)
    (y : J.Obj → A.seed.Obj)
    (l : ∀ {x z}, J.edge x z → ((A.gen m).obj (y x) ⟶ (A.gen m).obj (y z))) :
    let g : J.Rep (A.sec m).C.Obj := ⟨_,l⟩
    (((A.gen m).pre j).post F.h ≅ g.post i.h) →
    ∃ G, A.Inner m G ∧ Nonempty (((A.gen m).pre j).post G.h ≅ g) := by
  intro g e
  have := (hi (tube_nonempty L).choose_spec).reflectsIsomorphisms
  obtain ⟨z,⟨b⟩,⟨a⟩⟩ := (d.post F.h).complete g i.h e.symm (fun _ _ => s.sharp_seed hi _ _)
  obtain ⟨G,h,⟨k⟩⟩ := s.ready.inner c hi hf b.symm
  exact ⟨G,h,⟨Graph.Rep.isoPre k j ≪≫ a⟩⟩

variable (access : ∀ a, L.Access q q (t.actor a)) (g : w.Good)
include access g

local notation "X" => Graph.Rep.pre (A.gen m) j
local notation "I" => acFunctor i.rep.h
local notation "over" => OverAF.basic i.rep

private lemma pick_join (a : B) :
    ∃ (u : AF (A.sec m).C.triCat.ac (A.sec m).C.triCat.ac) (R : OverAF u)
      (k : Join over over R (t.perform.obj a)),
      A.Inner m R.enh ∧ ∀ x, (I).Near (k.link.cmp.app ((X).seat x)) (w.via x a) := by
  let F := (over).seq (t.perform.obj a)
  have h : A.Entry m q F.enh := (Access.shows hi).comp (access a)
  choose l el using fun x y (e : J.edge x y) => g.edge e a
  obtain ⟨G,hG,⟨z⟩⟩ := s.sparse_inner c hi d h (fun x => j.obj (w.proxy x a)) (fun e => l _ _ e)
    (Graph.Rep.isoMk (fun x => ⟨_,_, (w.via x a).hom_inv, (w.via x a).inv_hom⟩) (fun e => by
      exact (congrArg (· ≫ₐ (w.via _ a).hom) (F.map_eq ((X).speak e))).trans (el _ _ e)))
  let R := OverAF.basic G
  have hR : A.Inner m R.enh := hG
  let v : ∀ x, IsoA ((X).seat (w.proxy x a)) (acFunctor G.h ((X).seat x)) :=
    fun x => acIso (Graph.Rep.isoAt z.symm x)
  have b := (s.booth c hi).sparse d
  obtain ⟨k,p,f⟩ := b.outer.lift_iso h (b.see' hR)
    (fun x => (w.via x a).trans ((I).iso (v x))) (fun {x y} e => by
      have z' : l _ _ e ≫ₐ (v y).hom = (v x).hom ≫ₐ (acFunctor G.h).map ((X).speak e) :=
        z.inv.naturality e
      change (t.data.obj a).map _ ≫ₐ (w.via _ a).hom ≫ₐ (I).map (v y).hom = _
      rw [← Mor.seq_assoc, el, Mor.seq_assoc, ← AF.map_seq, z', AF.map_seq, ← Mor.seq_assoc]; rfl)
  exact ⟨_,R,⟨⟨k⟩,p⟩,hR,fun x => AF.Near.symm ⟨v x,(f x).symm⟩⟩

theorem sparse_spotlight (laws : ∀ x, t.data.Laws ((I) ((X).seat x))) :
    ∃ (e : Performance (A.sec m).C B) (p : e.data.Bridge t.data I),
      (∀ a, A.Inner m (e.actor a)) ∧
      ∀ x a, (I).Near ((p.square a).cmp.app ((X).seat x)) (w.via x a) := by
  choose f F k u n using s.pick_join c hi d access g
  let cast : Booth.Cast t over := ⟨f,F,k⟩
  have plays : cast.Plays w := fun x a => n a x
  have work := Booth.Cast.works plays g u
  have b := (s.booth c hi).sparse d
  exact ⟨b.showtime work laws,b.link work,u,plays⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Scene.Acoustic
