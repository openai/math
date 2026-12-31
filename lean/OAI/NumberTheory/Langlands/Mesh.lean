module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hitch
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! Hitching tools: bundle comparison isomorphisms, preserving paint and packet programs. -/

open OAI.CategoryTheory.Langlands

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open LatticeModifications PIT Coat
open scoped Ac

namespace BiproData

variable {I J : Type} [Fintype I] [Fintype J]
variable {C : Ac.{0}} {X X' : I → C} {Y Y' : J → C}
variable (x : BiproData X) (y : BiproData Y)

/-- Use biproducts as cables. -/
def pmCable : Cable X x.obj :=
  ⟨x.incl, x.proj, x.diag, x.off, x.total⟩

variable [Tensor C] {Z : C}
variable (e : I ≃ J) (v : ∀ i, IsoA (X i ⊗ₒ Z) (Y (e i)))

/-- Hitching on the same spectator, by components. -/
def pmMesh : IsoA (x.obj ⊗ₒ Z) y.obj :=
  (x.pmCable.map (tRight Z)).iso ((y.pmCable.reindex e).via v)

lemma pm_mesh_incl (i) :
    x.incl i ▷ₐ Z ≫ₐ (x.pmMesh y e v).hom = (v i).hom ≫ₐ y.incl (e i) :=
  (x.pmCable.map (tRight Z)).incl_compare ((y.pmCable.reindex e).via v) i

lemma pm_mesh_proj (i) :
    (x.pmMesh y e v).hom ≫ₐ y.proj (e i) = x.proj i ▷ₐ Z ≫ₐ (v i).hom :=
  ((x.pmCable.map (tRight Z)).proj_iff (y.pmCable.reindex e) (fun i => (v i).hom) _).mpr
    (x.pm_mesh_incl y e v) i

lemma pm_mesh_eq (a : IsoA (x.obj ⊗ₒ Z) y.obj)
    (h : ∀ i, x.incl i ▷ₐ Z ≫ₐ a.hom = (v i).hom ≫ₐ y.incl (e i)) :
    x.pmMesh y e v = a :=
  IsoA.ext ((x.pmCable.map (tRight Z)).ext_out fun i =>
    (x.pm_mesh_incl y e v i).trans (h i).symm)

lemma pm_mesh_nat (x' : BiproData X') (y' : BiproData Y')
    (v' : ∀ i, IsoA (X' i ⊗ₒ Z) (Y' (e i)))
    (f : ∀ i, Mor (X i) (X' i)) (g : ∀ j, Mor (Y j) (Y' j))
    (h : ∀ i, (v i).hom ≫ₐ g (e i) = f i ▷ₐ Z ≫ₐ (v' i).hom) :
    (x.pmMesh y e v).hom ≫ₐ y.pmZip y' g =
      x.pmZip x' f ▷ₐ Z ≫ₐ (x'.pmMesh y' e v').hom := by
  apply (x.pmCable.map (tRight Z)).ext_out
  intro i
  change x.incl i ▷ₐ Z ≫ₐ _ = x.incl i ▷ₐ Z ≫ₐ _
  rw [← Mor.seq_assoc, ← Mor.seq_assoc, pm_mesh_incl, ← wr_seq, pmZip_incl, wr_seq,
    Mor.seq_assoc, pmZip_incl, ← Mor.seq_assoc, h, Mor.seq_assoc, Mor.seq_assoc,
    pm_mesh_incl]

end BiproData

namespace LatticeModifications.Coat.Medium

variable {b : Bench} (d : Medium b.A)
variable {X Y Z W : b.N}

abbrev paints (f : Mor X Y) := d.ok (b.F.map f)
abbrev dyed (e : IsoA X Y) := d.admits (b.F.iso e)

def pmDyedBP {I : Type} [Fintype I] {T : I → b.N} (x : BiproData T) :=
  (∀ i, d.paints (x.incl i)) ∧ ∀ i, d.paints (x.proj i)

variable {d}

lemma paints_sum {I : Type} (s : Finset I) (f : I → Mor X Y) (h : ∀ i, d.paints (f i)) :
    d.paints (∑ i ∈ s, f i) := by
  rw [paints, b.F.map_sum]
  exact Finset.sum_induction _ _ (fun _ _ => d.add) d.zero fun i _ => h i

lemma paints.seq {f : Mor X Y} {g : Mor Y Z} (u : d.paints f) (v : d.paints g) :
    d.paints (f ≫ₐ g) := by
  rw [paints, b.F.map_seq]
  exact d.seq u v

lemma paints.wr {f : Mor X Y} (u : d.paints f) (Z) : d.paints (f ▷ₐ Z) := by
  rw [paints, ← b.A.wr_passive]
  exact d.wr u Z

lemma paints.wl {f : Mor X Y} (u : d.paints f) (Z) : d.paints (Z ◁ₐ f) := by
  rw [paints, ← b.A.wl_passive]
  exact d.wl u Z

lemma paints.tensor {f : Mor X Y} {g : Mor Z W} (u : d.paints f) (v : d.paints g) :
    d.paints (f ⊗ₐ g) := by
  rw [← wr_seq_wl]
  exact (u.wr _).seq (v.wl _)

lemma dyed.hom {e : IsoA X Y} (u : d.dyed e) : d.paints e.hom := u.1
lemma dyed.inv {e : IsoA X Y} (u : d.dyed e) : d.paints e.inv := u.2

lemma dyed.trans {e : IsoA X Y} {f : IsoA Y Z} (u : d.dyed e) (v : d.dyed f) :
    d.dyed (e.trans f) :=
  ⟨u.hom.seq v.hom, v.inv.seq u.inv⟩

lemma dyed.symm {e : IsoA X Y} (u : d.dyed e) : d.dyed e.symm :=
  ⟨u.inv, u.hom⟩

lemma dyed.tensor {e : IsoA X Y} {f : IsoA Z W} (u : d.dyed e) (v : d.dyed f) :
    d.dyed (e.tensor f) :=
  ⟨u.hom.tensor v.hom, u.inv.tensor v.inv⟩

variable (d)

lemma dyed_refl (X) : d.dyed (IsoA.refl X) := by
  have h : d.paints (aid X) := by rw [paints,b.F.map_aid]; exact d.id _
  exact ⟨h,h⟩

lemma dyed_runit (X) : d.dyed (tRUnit X) := ⟨d.runit _, d.runit_inv _⟩
lemma dyed_braid (X Y) : d.dyed (tBraid X Y) := ⟨d.braid .., d.braid_inv ..⟩
lemma dyed_assoc (X Y Z) : d.dyed (tAssoc X Y Z) := ⟨d.assoc .., d.assoc_inv ..⟩

lemma pm_mesh {I J : Type} [Fintype I] [Fintype J] {X : I → b.N} {Y : J → b.N}
    (x : BiproData X) (y : BiproData Y) (e : I ≃ J) (v : ∀ i, IsoA (X i ⊗ₒ Z) (Y (e i)))
    (hx : d.pmDyedBP x) (hy : d.pmDyedBP y) (hv : ∀ i, d.dyed (v i)) :
    d.dyed (x.pmMesh y e v) := by
  constructor
  · change d.paints (∑ i, x.proj i ▷ₐ Z ≫ₐ (v i).hom ≫ₐ y.incl (e i))
    exact paints_sum _ _ fun i => ((hx.2 i).wr Z).seq ((hv i).hom.seq (hy.1 _))
  · change d.paints (∑ i, (y.proj (e i) ≫ₐ (v i).inv) ≫ₐ x.incl i ▷ₐ Z)
    exact paints_sum _ _ fun i => ((hy.2 _).seq (hv i).inv).seq ((hx.1 i).wr Z)

end LatticeModifications.Coat.Medium

namespace LatticeModifications.Posture

variable {N : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable {x y : Atom N G} {X Z : N} {g : G}
variable {R S : Graded N G} (f : ∀ g, Mor (R.v g) (S.v g))

lemma pm_iso_nat (a : Posture x g X) :
    f g ▷ₐ X ≫ₐ (a.iso S).hom = (a.iso R).hom ≫ₐ x.aux ◁ₐ f x.g := by
  obtain ⟨rfl,c⟩ := a
  rw [iso_same, iso_same, ← Mor.seq_assoc, wr_seq_wl, ← wl_seq_wr, Mor.seq_assoc,
    tBraid_nat, Mor.seq_assoc]

lemma pm_extend_nat (a : Posture x g X) (a' : Posture y g (X ⊗ₒ Z)) :
    (a.extend a' R).hom ≫ₐ y.aux ◁ₐ f y.g =
      (x.aux ◁ₐ f x.g) ▷ₐ Z ≫ₐ (a.extend a' S).hom := by
  rw [extend_hom, extend_hom, ← Mor.seq_assoc ((x.aux ◁ₐ _) ▷ₐ Z), ← wr_seq,
    IsoA.inv_natural (a.pm_iso_nat f), wr_seq, Mor.seq_assoc, Mor.seq_assoc,
    Mor.seq_assoc, ← Mor.seq_assoc ((f _ ▷ₐ X) ▷ₐ Z), tAssoc_nat₁, Mor.seq_assoc,
    pm_iso_nat f]

lemma pm_sew_nat (c : Posture x g Z) (y : Atom N G) :
    (c.sew R y).hom ≫ₐ (x.mul y).aux ◁ₐ f (x.mul y).g =
      (((stub N g).mul y).aux ◁ₐ f ((stub N g).mul y).g) ▷ₐ Z ≫ₐ (c.sew S y).hom :=
  pm_extend_nat ..

end LatticeModifications.Posture

namespace LatticeModifications.Posture

variable {b : Bench} {d : Medium b.A}
variable {G : Type} [AddCommGroup G]
variable {x y : Atom b.N G} {X Z : b.N} {g : G}

lemma pm_iso_dyed (a : Posture x g X) (h : d.dyed a.aux) (R : Graded b.N G) :
    d.dyed (a.iso R) := by
  obtain ⟨rfl,c⟩ := a
  exact ((d.dyed_refl _).tensor h).trans (d.dyed_braid ..)

lemma pm_extend_dyed (a : Posture x g X) (a' : Posture y g (X ⊗ₒ Z))
    (h : d.dyed a.aux) (h' : d.dyed a'.aux) (R : Graded b.N G) :
    d.dyed (a.extend a' R) :=
  (((a.pm_iso_dyed h R).symm.tensor (d.dyed_refl _)).trans (d.dyed_assoc ..)).trans
    (a'.pm_iso_dyed h' R)

lemma pm_sew_dyed (c : Posture x g Z) (h : d.dyed c.aux) (R : Graded b.N G) (y : Atom b.N G) :
    d.dyed (c.sew R y) := by
  apply pm_extend_dyed
  · exact (d.dyed_runit _).symm.trans
      ((d.dyed_braid ..).trans ((d.dyed_refl _).tensor (d.dyed_refl _)))
  · exact (d.dyed_braid ..).trans (h.tensor (d.dyed_refl _))

end LatticeModifications.Posture
end OAI.NumberTheory.Langlands

end
end

/-! Twisted correspondence on cuts along a passive frame. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp
open scoped Ac

variable {b : Bench} {X X' Y Y' Z : b.N} (p : Lamp b)

abbrev Span (Z X X' : b.N) := IsoA (X ⊗ₒ Z) X'

/-- Hitch one cut to another. -/
def Carries (a : Span Z X X') (u : p.Cut X) (u' : p.Cut X') :=
  (p.eval.map a.hom).push (p.wr u Z) = u'

abbrev Hooks (a : Span Z X X') (c : Span Z Y Y') (f : Mor X Y) (g : Mor X' Y') :=
  a.hom ≫ₐ g = f ▷ₐ Z ≫ₐ c.hom

abbrev Knots (a : Span Z X X') (c : Span Z Y Y') (f : b.Arr X Y) (g : b.Arr X' Y') :=
  b.F.map a.hom ≫ₐ g = b.A.wr f Z ≫ₐ b.F.map c.hom

variable {p} {a : Span Z X X'} {c : Span Z Y Y'}

lemma Hooks.knots {f g} (h : Hooks a c f g) :
    Knots a c (b.F.map f) (b.F.map g) := by
  rw [Knots, ← b.F.map_seq, h, b.F.map_seq, b.A.wr_passive]

lemma Hooks.seq {W W' : b.N} {d : Span Z W W'} {f g u v}
    (h : Hooks a c f g) (k : Hooks c d u v) :
    Hooks a d (f ≫ₐ u) (g ≫ₐ v) := by
  rw [Hooks, ← Mor.seq_assoc, h, Mor.seq_assoc, k, wr_seq, Mor.seq_assoc]

lemma Knots.seq {W W' : b.N} {d : Span Z W W'} {f g u v}
    (h : Knots a c f g) (k : Knots c d u v) :
    Knots a d (f ≫ₐ u) (g ≫ₐ v) := by
  rw [Knots, ← Mor.seq_assoc, h, Mor.seq_assoc, k, Active.wr_seq, Mor.seq_assoc]

lemma knots_sum {J : Type} [Fintype J] {f : J → b.Arr X Y} {g : J → b.Arr X' Y'}
    (h : ∀ j : J, Knots a c (f j) (g j)) :
    Knots a c (∑ j, f j) (∑ j, g j) := by
  have e : b.A.wr (∑ j, f j) Z = ∑ j, b.A.wr (f j) Z :=
    apply_sum_additive (fun x => b.A.wr x Z) (fun _ _ => b.A.wr_add _ _ _) _ _
  rw [Knots, Mor.seq_sum, e, Mor.sum_seq]
  exact Finset.sum_congr rfl fun j _ => h j

variable (r : p.Bright)
include r

lemma carries_top : p.Carries a ⊤ ⊤ := by
  rw [Carries, r.wr_top, Mor.push_top]
  exact (p.eval.iso a).hom_epic.range

lemma Carries.inf {u u' v v'} (h : p.Carries a u u') (k : p.Carries a v v') :
    p.Carries a (u ⊓ v) (u' ⊓ v') := by
  have m : (p.eval.map a.hom).Monic := (p.eval.iso a).hom_monic
  rw [Carries, r.wr_inf, m.push_inf, h, k]

lemma carries_all {J : Type} [Fintype J] {u : J → p.Cut X} {u' : J → p.Cut X'}
    (h : ∀ j, p.Carries a (u j) (u' j)) :
    p.Carries a (Finset.univ.inf u) (Finset.univ.inf u') := by
  classical
  induction (Finset.univ : Finset J) using Finset.induction_on with
  | empty => rw [Finset.inf_empty, Finset.inf_empty]; exact carries_top r
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert]
    exact (h j).inf r ih

lemma Carries.sup {u u' v v'} (h : p.Carries a u u') (k : p.Carries a v v') :
    p.Carries a (u ⊔ v) (u' ⊔ v') := by
  rw [Carries, r.wr_sup, Mor.push_sup, h, k]

lemma Knots.carries {f g v v'} (s : Knots a c f g) (h : p.Carries c v v') :
    p.Carries a ((p.eye.map f).pull v) ((p.eye.map g).pull v') := by
  have m : (p.eval.map c.hom).Monic := (p.eval.iso c).hom_monic
  have e := congrArg p.eye.map s
  rw [p.eye.map_seq, p.eye.map_seq, p.eye.map_passive, p.eye.map_passive,
    p.eye.map_wr] at e
  have e' : (p.eval.map c.hom).pull v' = p.wr v Z := by rw [← h, m.pull_push]
  rw [Carries, r.wr_pull, ← e', ← Mor.seq_pull, ← e, Mor.seq_pull]
  exact (p.eval.iso a).hom_epic.push_pull _

lemma Hooks.carries {f g v v'} (s : Hooks a c f g) (h : p.Carries c v v') :
    p.Carries a ((p.eval.map f).pull v) ((p.eval.map g).pull v') := by
  rw [← p.eye.map_passive, ← p.eye.map_passive]
  exact s.knots.carries r h

private lemma carries_rg {f g} (h : p.eval.map a.hom ≫ₐ g =
      p.eye.active.wr f Z ≫ₐ p.eval.map c.hom) :
    p.Carries c f.range g.range := by
  rw [Carries, r.wr_range, ← Mor.range_seq, ← h]
  exact (p.eval.iso a).hom_epic.range_seq _

lemma Hooks.rg {f g} (s : Hooks a c f g) :
    p.Carries c (p.eval.map f).range (p.eval.map g).range := by
  apply carries_rg (a := a) r
  rw [← p.eval.map_seq, s, p.eval.map_seq, Active.wr_passive]

omit r in
lemma Good.carries_foot (q : p.Good) (n) :
    p.Carries a (p.film.foot _ n) (p.film.foot _ n) := by
  have w : p.eye.active.wr (p.film.force (p.eval X) n) Z = p.film.force _ n := by
    induction n with
    | zero => exact Active.wr_aid ..
    | succ n ih =>
      change p.eye.active.wr (p.τ.app (p.eval X) ≫ₐ _) Z = p.τ.app _ ≫ₐ _
      rw [Active.wr_seq, ih, ← q.wr]
      rfl
  apply carries_rg (a := a) q.bright
  rw [w]
  exact p.film.force_natural _ n

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp

end
end

/-! Comparing joint clearance systems. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat.Ink.Adder

open PIT Lamp
open scoped Ac

variable {b : Bench} {G : Type} [AddCommGroup G]
variable {R : Graded b.N G} (l : Lamp b)
variable {c : Coat R} {d : c.Ink b.A} (v : d.Adder)

variable {Z : b.N}

/-- Data for hitching a pair of packets. -/
structure Hawser (p q : Pkt b.N G) (a : Span Z (p.val R) (q.val R)) where
  line : Span Z (v.housing p).obj (v.housing q).obj
  paint : d.dyed line
  row : Hooks line a (v.dump p) (v.dump q)
  spin : Hooks line line (v.wheel p) (v.wheel q)

variable {J K : Fidx}
variable {p p' : J → Pkt b.N G} {q q' : K → Pkt b.N G}
variable {f : ∀ k j, Mat R b.A (p j) (q k)} {f' : ∀ k j, Mat R b.A (p' j) (q' k)}
variable {a : ∀ j, Span Z ((p j).val R) ((p' j).val R)}
variable {a' : ∀ k, Span Z ((q k).val R) ((q' k).val R)}
variable (r : ∀ j, v.Hawser (p j) (p' j) (a j))

def ropes : Span Z (v.deck p).obj (v.deck p').obj :=
  (v.deck p).pmMesh (v.deck p') (.refl _) (fun j => (r j).line)

lemma ropes_paint : d.dyed (v.ropes r) :=
  d.pm_mesh _ _ _ _ ⟨v.incl J _, v.proj J _⟩ ⟨v.incl J _, v.proj J _⟩ (fun j => (r j).paint)

lemma ropes_spin :
    Hooks (v.ropes r) (v.ropes r) (v.keelWheel p) (v.keelWheel p') :=
  (v.deck p).pm_mesh_nat _ _ _ _ _ _ _ _ (fun j => (r j).spin)

lemma ropes_proj (j) :
    Hooks (v.ropes r) (r j).line ((v.deck p).proj j) ((v.deck p').proj j) :=
  (v.deck p).pm_mesh_proj _ _ _ j

lemma ropes_vent (j) :
    Hooks (v.ropes r) (a j) (v.vent p j) (v.vent p' j) :=
  (v.ropes_proj r j).seq (r j).row

variable (h : ∀ k j, Knots (a j) (a' k) (f k j).eval (f' k j).eval)
include h

lemma ropes_outflow (k) :
    Knots (v.ropes r) (a' k) (v.outflow p q f k) (v.outflow p' q' f' k) :=
  knots_sum fun j => (v.ropes_vent r j).knots.seq (h k j)

omit h in
def ropes_hitch (r : ∀ j, v.Hawser (p j) (p' j) (a j))
    (h : ∀ k j, Knots (a j) (a' k) (f k j).eval (f' k j).eval)
    (br : l.Bright)
    {u u' w w'} (hu : ∀ j, l.Carries (a j) (u j) (u' j))
    (hw : ∀ k, l.Carries (a' k) (w k) (w' k)) (j) :
    Hitch l d.toMedium Z
      ((v.deck p).proj j) (v.bilge l.eye p q f u w) (v.packet l.eye (p j)).q.hi
      ((v.deck p').proj j) (v.bilge l.eye p' q' f' u' w') (v.packet l.eye (p' j)).q.hi where
  src := v.ropes r
  tgt := (r j).line
  src_ink := v.ropes_paint r
  tgt_ink := (r j).paint
  comm := v.ropes_proj r j
  left := Carries.inf br ((v.ropes_spin r).rg br)
    (Carries.inf br
      (carries_all br (fun j => (v.ropes_vent r j).carries br (hu j)))
      (carries_all br (fun k => (v.ropes_outflow r h k).carries br (hw k))))
  right := by
    rw [← wheel_range, ← wheel_range]
    exact (r j).spin.rg br

end OAI.NumberTheory.Langlands.LatticeModifications.Coat.Ink.Adder

end
end

/-! Hitch a short skiff to the long skiff under the spectator attached to the test case. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Coat
open scoped Ac

variable {I D : Type} {M : Machine I}
variable {d : Term I D}
variable [AddCommGroup D]

namespace TestCase

variable (t : TestCase M D) {i : I} (h : t.Fresh i) (p : Batch M.N)

/-- Reindex short and long packets. -/
def pmIdx (h : t.Fresh i) (p) : (t.short p i).idx ≃ (t.long p i).idx :=
  (t.finDial h).idx.prodCongr (.refl (p i).idx)

/-- On each atom, the individual strand can carry any graded cargo. -/
def pmStrand (R : Graded (M.N i) Grade) (j) :
    Lamp.Span (t.stamp.aux i)
      (((t.short p i).term j).val R)
      (((t.long p i).term (t.pmIdx h p j)).val R) :=
  ((t.finDial h).pos ()).sew R ((p i).term j.2)

lemma pm_wrap_mesh :
    ((t.short p i).bipro (M.R i)).pmMesh ((t.long p i).bipro (M.R i)) (t.pmIdx h p)
      (t.pmStrand h p (M.R i)) = t.wrap h p := by
  apply BiproData.pm_mesh_eq
  intro j
  exact (t.finDial h).incl_stitch (p i) () j.2

lemma pm_strand_nat {R S : Graded (M.N i) Grade} (f : ∀ g, Mor (R.v g) (S.v g)) (j) :
    Lamp.Hooks (t.pmStrand h p R j) (t.pmStrand h p S j)
      (((t.short p i).term j).aux ◁ₐ f _)
      (((t.long p i).term (t.pmIdx h p j)).aux ◁ₐ f _) :=
  ((t.finDial h).pos ()).pm_sew_nat f ((p i).term j.2)

variable {k : Paper M.R} (v : k.Storage)

def pmHawser : (v i).Hawser (t.short p i) (t.long p i) (t.wrap h p) where
  line := ((v i).housing (t.short p i)).pmMesh ((v i).housing (t.long p i)) (t.pmIdx h p)
    (t.pmStrand h p (k.coat i).B)
  paint := by
    refine (k.ink i).pm_mesh _ _ _ _ ⟨(v i).incl _ _, (v i).proj _ _⟩
      ⟨(v i).incl _ _, (v i).proj _ _⟩ (fun j => ?_)
    exact ((t.finDial h).pos ()).pm_sew_dyed
      ((k.ink i).dyed_runit _).symm _ ((p i).term j.2)
  row := by
    rw [← pm_wrap_mesh]
    exact BiproData.pm_mesh_nat _ _ _ _ _ _ _ _ _ (t.pm_strand_nat h p (k.coat i).bleeder)
  spin := BiproData.pm_mesh_nat _ _ _ _ _ _ _ _ _ (t.pm_strand_nat h p (k.coat i).rotor)

lemma pm_slice (o : Office M D) (g : (o.lamp i).Bright)
    (z : Sheet M.N D) (b) (r : Receipts M (t.short z.box)) :
    (o.lamp i).Carries (t.wrap h z.box)
      (o.slice (t.caster.sheet M * z) b r i)
      (o.slice (t.ctx.sheet * z) b (t.dress r) i) := by
  have e : t.ctx.sheet.tag = (t.caster.sheet M).tag := zero_add _
  simp only [Office.slice, Sheet.mul_tag, e]
  exact (t.dress_claim h g _ r).symm

end TestCase

namespace KSkiff
variable {c : Challenge M d}
variable (c) (o : Office M D) {p : Paper M.R} (v : p.Storage)
variable (b : TestCase M D) (r : Region M) (n : ℕ)

lemma pm_limit {i} (h : b.Fresh i) (g : (o.lamp i).Good) (z : Sheet M.N D) (t) :
    (o.lamp i).Carries (b.wrap h z.box)
      ((short c o v b r n).limit i z t)
      ((long c o v b r n).limit i z t) :=
  (b.pm_slice h o g.bright z t _).sup g.bright (g.carries_foot n)

def hitch {i} (h : b.Fresh i) (g : (o.lamp i).Good) :
    HitchYear c o v b r n i :=
  (v i).ropes_hitch (o.lamp i)
    (a := fun j => b.wrap h (c.men j).box) (a' := fun k => b.wrap h (c.dest k).box)
    (fun j => b.pmHawser h (c.men j).box v)
    (fun k j => b.wrap_fire h (c.muster k j) (o.mask i))
    g.bright
    (fun j => pm_limit c o v b r n h g (c.men j) _)
    (fun k => pm_limit c o v b r n h g (c.dest k) _)
    c.captain

end KSkiff
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
