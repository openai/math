import OAI.Tactic.MonoidalDiagram.WireModel

/-!
Certificates compose by tensor product and categorical composition, including replacement of an
equal subdiagram.
-/

namespace OAI.Tactic.MonoidalDiagram

noncomputable section

open _root_.CategoryTheory Category MonoidalCategory
universe v u

def tableLeaf {α : Type u} (x : α) (_ : Nat) := x

def tableNode {α : Type u} (k : Nat) (l r : Nat → α) (i : Nat) : α :=
  Bool.rec (r i) (l i) (i.ble k)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {F : WireModel C}

structure Certificate (S : EventFamily F) {x y : Nat} (s : WireIso F x) (t : WireIso F y)
    (p : Usage) where
  hom : s.obj ⟶ t.obj
  walk : Walk S p (transportHom s t hom)

def wire (P : Nat → C) (n i : Nat) (h : Nat.ble i.succ n = true) :
    WireIso (WireModel.ofLabels P n) (1 <<< i) :=
  ⟨P i, by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact WireModel.singletonIso P n i (Nat.ble_eq.mp h)⟩

def unitWireIso (F : WireModel C) : WireIso F 0 :=
  ⟨𝟙_ C, F.unitIso⟩

def tensorWireIso {x y z} (p : DisjointUnion x y z) (s : WireIso F x) (t : WireIso F y) :
    WireIso F z :=
  ⟨s.obj ⊗ t.obj, (s.iso ⊗ᵢ t.iso) ≪≫ F.tensorIso p⟩

theorem disjointUnionOfMasks {x y} (h : DisjointMasks x y) : DisjointUnion x y (x ||| y) :=
  ⟨h, rfl⟩

def tensorOfDisjoint {x y} (s : WireIso F x) (t : WireIso F y) (h : DisjointMasks x y) :=
  tensorWireIso (disjointUnionOfMasks h) s t

def emptyEvents (F : WireModel C) : EventFamily F :=
  ⟨fun _ => ⟨0, 0, unitWireIso F, unitWireIso F, 𝟙 _⟩⟩

def NoReuse (p q : Usage) :=
    ((p.events &&& q.events) ||| (p.inputs &&& q.inputs) ||| (p.outputs &&& q.outputs)) = 0

theorem NoReuse.compatible {p q} (h : NoReuse p q) : p.Compatible q :=
  ⟨by ms_tag_eq [h], by ms_tag_eq [h], by ms_tag_eq [h]⟩

namespace Certificate

variable (S : EventFamily F)

def ofStructural {x} (s t : WireIso F x) (f : s.obj ⟶ t.obj)
    (h : f ≫ t.iso.hom = s.iso.hom) :
    Certificate S s t .nil :=
  ⟨f, by unfold transportHom; rw [h, Iso.inv_hom_id]; exact .nil _⟩

def ofStructuralInv {x} (s t : WireIso F x) (f : s.obj ≅ t.obj)
    (h : f.hom ≫ t.iso.hom = s.iso.hom) :
    Certificate S t s .nil :=
  ofStructural S t s f.inv (by rw [← h, Iso.inv_hom_id_assoc])

def refl {x} (s : WireIso F x) : Certificate S s s .nil :=
  ofStructural S s s (𝟙 _) (id_comp _)

section
variable {x y z a b c : Nat}

theorem associator_natural
    (p : DisjointUnion x y a) (q : DisjointUnion a z c) (r : DisjointUnion y z b)
      (h : DisjointUnion x b c)
    (s : WireIso F x) (t : WireIso F y) (u : WireIso F z) :
    (α_ _ _ _).hom ≫ (tensorWireIso h s (tensorWireIso r t u)).iso.hom =
      (tensorWireIso q (tensorWireIso p s t) u).iso.hom := by
  simp only [tensorWireIso, Iso.trans_hom, tensorIso_hom]
  conv_lhs =>
    rw [← comp_id s.iso.hom, ← tensorHom_comp_tensorHom,
        id_tensorHom, assoc _ (F.obj x ◁ (F.tensorIso r).hom), ← associator_naturality_assoc]
  conv_rhs =>
    rw [← comp_id u.iso.hom, ← tensorHom_comp_tensorHom,
        tensorHom_id, assoc, F.associative p q r h]

end

def associator {x y z a b c}
    (p : DisjointUnion x y a) (q : DisjointUnion a z c) (r : DisjointUnion y z b)
      (h : DisjointUnion x b c)
    (s : WireIso F x) (t : WireIso F y) (u : WireIso F z) :=
  ofStructural S (tensorWireIso q (tensorWireIso p s t) u) (tensorWireIso h s (tensorWireIso r t u))
    (α_ _ _ _).hom (associator_natural p q r h s t u)

def associatorInv {x y z a b c}
    (p : DisjointUnion x y a) (q : DisjointUnion a z c) (r : DisjointUnion y z b)
      (h : DisjointUnion x b c)
    (s : WireIso F x) (t : WireIso F y) (u : WireIso F z) :=
  ofStructuralInv S (tensorWireIso q (tensorWireIso p s t) u) (tensorWireIso h s
      (tensorWireIso r t u))
    (α_ _ _ _) (associator_natural p q r h s t u)

theorem leftUnitor_natural {x} (s : WireIso F x) :
    (λ_ _).hom ≫ s.iso.hom = (tensorWireIso (.emptyLeft x) (unitWireIso F) s).iso.hom := by
  simp only [tensorWireIso, unitWireIso, Iso.trans_hom, tensorIso_hom]
  rw [tensorHom_def', assoc, F.unitLeft, leftUnitor_naturality]

theorem rightUnitor_natural {x} (s : WireIso F x) :
    (ρ_ _).hom ≫ s.iso.hom = (tensorWireIso (.emptyRight x) s (unitWireIso F)).iso.hom := by
  simp only [tensorWireIso, unitWireIso, Iso.trans_hom, tensorIso_hom]
  rw [tensorHom_def, assoc, F.unit, rightUnitor_naturality]

def leftUnitor {x} (s : WireIso F x) :=
  ofStructural S (tensorWireIso (.emptyLeft x) (unitWireIso F) s) s (λ_ _).hom
    (leftUnitor_natural s)

def leftUnitorInv {x} (s : WireIso F x) :=
  ofStructuralInv S (tensorWireIso (.emptyLeft x) (unitWireIso F) s) s (λ_ _) (leftUnitor_natural s)

def rightUnitor {x} (s : WireIso F x) :=
  ofStructural S (tensorWireIso (.emptyRight x) s (unitWireIso F)) s (ρ_ _).hom
    (rightUnitor_natural s)

def rightUnitorInv {x} (s : WireIso F x) :=
  ofStructuralInv S (tensorWireIso (.emptyRight x) s (unitWireIso F)) s (ρ_ _)
    (rightUnitor_natural s)

theorem braiding_natural {x y z} (p : DisjointUnion x y z) (s : WireIso F x) (t : WireIso F y) :
    (β_ _ _).hom ≫ (tensorWireIso p.swap t s).iso.hom = (tensorWireIso p s t).iso.hom := by
  simp only [tensorWireIso, Iso.trans_hom, tensorIso_hom]
  rw [← BraidedCategory.braiding_naturality_assoc, F.braid]

def braiding {x y} (s : WireIso F x) (t : WireIso F y) (d : DisjointMasks x y) :=
  ofStructural S (tensorWireIso (disjointUnionOfMasks d) s t)
    (tensorWireIso (disjointUnionOfMasks d).swap t s)
    (β_ _ _).hom (braiding_natural (disjointUnionOfMasks d) s t)

def braidingInv {x y} (s : WireIso F x) (t : WireIso F y) (d : DisjointMasks x y) :=
  ofStructuralInv S (tensorWireIso (disjointUnionOfMasks d) s t)
    (tensorWireIso (disjointUnionOfMasks d).swap t s)
    (β_ _ _) (braiding_natural (disjointUnionOfMasks d) s t)

def atom (i) : Certificate S (S.event i).src (S.event i).dst (S.usage i) :=
  ⟨(S.event i).arrow, Walk.atom S i⟩

theorem hom_eq {x y} {s : WireIso F x} {t : WireIso F y} {p}
    (u v : Certificate S s t p) :
    u.hom = v.hom := by
  have h := u.walk.unique v.walk rfl
  unfold transportHom at h
  exact (cancel_mono _).mp ((cancel_epi _).mp h)

def adjust {x y} {s : WireIso F x} {t : WireIso F y} {p}
    (u : Certificate S s t p) (f : s.obj ⟶ t.obj) (h : u.hom = f) : Certificate S s t p :=
  ⟨f, h ▸ u.walk⟩

def comp {x y z} {s : WireIso F x} {t : WireIso F y} {r : WireIso F z} {p q}
    (u : Certificate S s t p) (v : Certificate S t r q)
    (h : NoReuse p q) : Certificate S s r (p.add q) :=
  ⟨u.hom ≫ v.hom, by
    have b := u.walk.comp v.walk h.compatible
    simpa [transportHom] using b⟩

def tensor {x y z w} {s : WireIso F x} {t : WireIso F y} {m : WireIso F z} {n : WireIso F w}
    {p q} (u : Certificate S s t p) (v : Certificate S m n q)
    (i : DisjointMasks x z) (j : DisjointMasks y w) (h : NoReuse p q)
    (d : DisjointMasks (y ||| p.wires) (z ||| q.wires)) :
    Certificate S (tensorOfDisjoint s m i) (tensorOfDisjoint t n j) (p.add q) :=
  ⟨u.hom ⊗ₘ v.hom, by
    have b := u.walk.tensor v.walk (disjointUnionOfMasks i) (disjointUnionOfMasks j) h.compatible d
    simpa [WireModel.tensorHom, transportHom, tensorOfDisjoint, tensorWireIso, tensorHom_comp_tensorHom_assoc] using b⟩

theorem noReuse_nil (p) : NoReuse p .nil := by simp [NoReuse, Usage.nil]

theorem nil_noReuse (p) : NoReuse .nil p := by simp [NoReuse, Usage.nil]

def whiskerRight {x y z} {s : WireIso F x} {t : WireIso F y} {p}
    (u : Certificate S s t p) (r : WireIso F z)
    (i : DisjointMasks x z) (j : DisjointMasks y z) (d : DisjointMasks (y ||| p.wires) (z ||| Usage.nil.wires)) :=
  adjust S (tensor S u (refl S r) i j (noReuse_nil p) d)
    (u.hom ▷ r.obj) (tensorHom_id ..)

def whiskerLeft {x y z} {s : WireIso F x} {t : WireIso F y} {p}
    (u : Certificate S s t p) (r : WireIso F z)
    (i : DisjointMasks z x) (j : DisjointMasks z y) (d : DisjointMasks (z ||| Usage.nil.wires) (x ||| p.wires)) :=
  adjust S (tensor S (refl S r) u i j (nil_noReuse p) d)
    (r.obj ◁ u.hom) (id_tensorHom ..)

end Certificate

variable (S : EventFamily F)

def Reachable (x y : Nat) (p : Usage) := ∃ f : F.obj x ⟶ F.obj y, Walk S p f

theorem reachable_self (x) : Reachable S x x .nil := ⟨_, .nil x⟩

theorem reachable_of_step (i a b r z : Nat) (q : Usage)
    (event : S.usage i = ⟨1 <<< i, a, b⟩)
    (da : DisjointMasks a r) (db : DisjointMasks b r)
    (h : NoReuse ⟨1 <<< i, a, b⟩ q)
    (tail : Reachable S (b ||| r) z q) :
    Reachable S (a ||| r) z (Usage.add ⟨1 <<< i, a, b⟩ q) := by
  unfold EventFamily.usage at event
  cases event
  obtain ⟨g, n⟩ := tail
  exact ⟨_, .cons (S := S) (i := i) ⟨r, disjointUnionOfMasks da, disjointUnionOfMasks db⟩
      h.compatible n⟩

def replaceSubdiagram {x y a b} (r : Nat)
    {s : WireIso F x} {t : WireIso F y} {m : WireIso F a} {n : WireIso F b}
    (l k : Usage) {p q : Usage}
    (whole : Certificate S s t (l.add (p.add k)))
    (old : Certificate S m n p)
    (new : Certificate S m n q)
    (eqn : old.hom = new.hom)
    (i : DisjointMasks a r) (j : DisjointMasks b r)
    (pre : Reachable S x (a ||| r) l)
    (post : Reachable S (b ||| r) y k)
    (dp : DisjointMasks p.wires r) (dq : DisjointMasks q.wires r)
    (p₁ : NoReuse l (p.add k)) (p₂ : NoReuse p k)
    (q₁ : NoReuse l (q.add k)) (q₂ : NoReuse q k) :
    Certificate S s t (l.add (q.add k)) :=
  ⟨whole.hom, by
    obtain ⟨f, before⟩ := pre
    obtain ⟨g, after⟩ := post
    have v :=
      before.comp (((old.walk.tensor_id (disjointUnionOfMasks i) (disjointUnionOfMasks j) dp).comp
            after p₂.compatible)) p₁.compatible
    have w :=
      before.comp (((new.walk.tensor_id (disjointUnionOfMasks i) (disjointUnionOfMasks j) dq).comp
            after q₂.compatible)) q₁.compatible
    rw [whole.walk.unique v rfl, eqn]
    exact w⟩

end

end OAI.Tactic.MonoidalDiagram
