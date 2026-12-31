module

public import OAI.NumberTheory.Langlands.LatticeModifications.PoseZip
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.KitSplit

/-!
# Generic cut of zipped pose

No disjoint-slot condition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {C : Ac.{0}} [Abel C] [TauDepth C]
  [Measured C] [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]

variable {A B D : Badges}

namespace Station

variable (r : Station I l y) (P : Reserve)

omit [LocalCore C] [SemTensor C] [TailTensor C] [VelocityKit.{0}] in
lemma cut_projects (d : Vox R p C) {i} {x : r.poses A i} {z : (r.v i).Pose Z}
    (e : z.Projects x) :
    r.cut d P A i x =
      d.panelCut r.x (r.lens i).layer P (r.s i) z (r.word A i) := by
  apply d.weave.tuck_congr
  rintro ⟨b, n⟩ h
  have hb := (Badges.mem_withZoom.mp h).1
  have hk : b.slot ∈ A.slots := Finset.mem_image_of_mem _ hb
  rw [d.signalCut_eq _ _ _ _ _ _ hk, d.signalCut_eq _ _ _ _ _ _ (e.slots hk)]
  have he : z.site (r.s i) b (e.slots hk) = x.site (r.s i) b hk := by
    rw [Venue.Pose.site, Venue.Pose.site, e.offset b hb, ← e.pair ⟨_, hk⟩]
  unfold Venue.Pose.songs
  simp only [he]

open scoped Ac
open Lab

omit [VelocityKit.{0}] in
lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.KitRep.genericPair
    (ρ : KitRep K (FB C)) {a b c : Lab K} (g : Gate (a.prod b) c)
    (x : Sb (ρ.fiber.wire a)) (y : Sb (ρ.fiber.wire b)) :
    ((gen C).iso ((ρ.tensIso a b).trans (ρ.gate g))).sub (x.tensor y) =
      ρ.fiber.sub.act g (ρ.fiber.sub.mul x y) := by
  rw [KitRep.sub_act, KitRep.sub_mul, KitRep.fiber_gate, KitRep.fiber_tensIso,
    ← IsoA.trans_sub]
  congr 2
  apply IsoA.ext
  exact (gen C).map_seq _ _

lemma cut_merge (q : Vocalist R p C) (h : CatWords A B D) {i}
    {x : r.poses A i} {y : r.poses B i} {z : r.poses D i}
    (hx : z.Projects x) (hy : z.Projects y) :
    ((gen C).iso (r.bundleMerge q P h i)).sub
      ((r.cut q.vox P A i x).tensor (r.cut q.vox P B i y)) =
    r.cut q.vox P D i z := by
  rw [r.cut_projects _ _ hx, r.cut_projects _ _ hy]
  refine Eq.trans ?_ (q.vox.panelCut_merge _ _ _ _ _ (r.cat_word h i))
  exact q.rep.genericPair
    (stack.merge (S.chassis.brocade R r.x (r.lens i).layer P) (r.cat_word h i)) _ _

end Station

end OAI.NumberTheory.Langlands.LatticeModifications
