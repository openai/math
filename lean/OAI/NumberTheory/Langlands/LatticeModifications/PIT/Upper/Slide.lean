module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Support

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

/-!
Right whiskering in packets; interchange for separated supports.
-/

open Program

variable (b : e.Basic) {x y z p q : e.Packet}

def slide (u : Compatible x p) (v : Compatible y p) (f : x ⟶ y) :
    pair u ⟶ pair v :=
  (Edict.braid b u).hom ≫ whisk (sym u) (sym v) f ≫ (Edict.braid b v).inv

lemma slide_id (u : Compatible x p) : slide b u u (𝟙 x) = 𝟙 _ := by
  simp [slide]

lemma slide_comp (u : Compatible x p) (v : Compatible y p) (w : Compatible z p)
    (f : x ⟶ y) (g : y ⟶ z) :
    slide b u w (f ≫ g) = slide b u v f ≫ slide b v w g := by
  unfold slide
  rw [whisk_comp _ (sym v)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

lemma slide_braid (u : Compatible x p) (v : Compatible y p) (f : x ⟶ y) :
    slide b u v f ≫ (Edict.braid b v).hom =
      (Edict.braid b u).hom ≫ whisk (sym u) (sym v) f := by
  simp [slide]

include b in
lemma slide_go (u : Compatible x p) (v : Compatible y p)
    {f} (h : e.program.Go false x.val y.val f) :
    e.program.Go false (pair u).val (pair v).val (f.wr _) :=
  Loom.wr b.good h x.ok y.ok p.ok (sym u) (sym v)

lemma whisk_go (u : Compatible x p) (v : Compatible x q)
    {f} (h : e.program.Go false p.val q.val f) :
    e.program.Go false (pair u).val (pair v).val (f.wl _) :=
  .wl p.ok q.ok x.ok h

lemma slide_arrow (u : Compatible x p) (v : Compatible y p)
    {f} (h : e.program.Go false x.val y.val f) :
    slide b u v (e.program.arrow _ _ f) = e.program.arrow _ _ (f.wr _) := by
  rw [← cancel_mono (Edict.braid b v).hom,slide_braid,whisk_arrow _ _ h]
  refine Program.arrow_square (Loom.braid b.good _ _).1
    (Loom.braid b.good _ _).1 (slide_go b u v h) (whisk_go (sym u) (sym v) h) ?_
  rw [Rib.braid_left]

lemma slide_nat (u : Compatible x p) (v : Compatible y p)
    (u' : Compatible x q) (v' : Compatible y q)
    {s : Region M} {f : x ⟶ y} {g : p ⟶ q}
    (h : Supported (Outside s) f) (k : Supported s g) :
    slide b u v f ≫ whisk v v' g = whisk u u' g ≫ slide b u' v' f := by
  obtain ⟨_,a,w,rfl⟩ := h
  obtain ⟨_,c,t,rfl⟩ := k
  rw [slide_arrow _ _ _ a, slide_arrow _ _ _ a, whisk_arrow _ _ c, whisk_arrow _ _ c]
  exact Program.arrow_square (slide_go b u v a) (slide_go b u' v' a)
    (whisk_go u u' c) (whisk_go v v' c)
    (w.interchange t (.of_forall fun _ => disjoint_compl_left))

@[instance_reducible]
def slideIso (u : Compatible x p) (v : Compatible y p) (f : x ≅ y) :
    pair u ≅ pair v where
  hom := slide b u v f.hom
  inv := slide b v u f.inv
  hom_inv_id := by rw [← slide_comp, Iso.hom_inv_id, slide_id]
  inv_hom_id := by rw [← slide_comp, Iso.inv_hom_id, slide_id]

@[instance_reducible]
def assoc (u : Compatible x y) (v : Compatible x z) (w : Compatible y z) :
    pair (sym (compat₂ (sym v) (sym w) u)) ≅ pair (compat₂ u v w) :=
  Loom.Pass.iso (Loom.assoc b.good ..)

lemma assoc_nat (u : Compatible x y)
    (v : Compatible x p) (w : Compatible y p)
    (v' : Compatible x q) (w' : Compatible y q) (f : p ⟶ q) :
    whisk (sym (compat₂ (sym v) (sym w) u)) (sym (compat₂ (sym v') (sym w') u)) f ≫
        (assoc b u v' w').hom =
      (assoc b u v w).hom ≫ whisk (compat₂ u v w) (compat₂ u v' w') (whisk w w' f) := by
  have h := e.program.go_rep f
  rw [← e.program.arrow_rep f, whisk_arrow _ _ h, whisk_arrow _ _ h,
    whisk_arrow _ _ (whisk_go w w' h)]
  refine Program.arrow_square (whisk_go _ _ h) (whisk_go _ _ (whisk_go w w' h))
    (Loom.assoc b.good ..).1 (Loom.assoc b.good ..).1 ?_
  rw [Rib.assoc_right]
  exact .refl _

def whiskAdd (u : Compatible x p) (v : Compatible x q) : (p ⟶ q) →+ (pair u ⟶ pair v) :=
  .mk' (whisk u v) (whisk_add u v)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
