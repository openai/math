module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Coherent inertia: the subdivided join

Finite combinatorics in place of the topological argument of FC:rec:inertia.
Cliques with consistent group labels and a diagram of isomorphisms over the
corresponding flags; obtain a section of the tag projection.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Crown

open CategoryTheory



universe v u

variable {D V : Type} [Group D]

/-- Vertices, with desired tag of edge comparisons. -/
structure Net (V D : Type) [Group D] where
  label : V → V → D
  refl (x) : label x x = 1
  symm (x y) : label y x = (label x y)⁻¹

attribute [simp] Net.refl

/-- Abstract column choice. A tag points from the chart to the given vertex. -/
structure Panel (V D : Type) where
  support : Set V
  nonempty : support.Nonempty
  tag : V → D

/-- Inclusion with change of base vertex. -/
structure Edge (p q : Panel V D) (d : D) : Prop where
  subset : q.support ⊆ p.support
  label (x) : x ∈ q.support → q.tag x * d = p.tag x

theorem Edge.trans {p q r : Panel V D} {d e f : D}
    (h : Edge p q d) (k : Edge q r e) (s : e * d = f) :
    Edge p r f where
  subset := k.subset.trans h.subset
  label x hx := by rw [← s, ← mul_assoc, k.label x hx, h.label x (k.subset hx)]


variable (n : Net V D)

/-- Cliques. -/
structure Face extends Panel V D where
  agree (x y) : x ∈ support → y ∈ support → n.label x y * tag x = tag y

variable {n}

/-- Compatibility of the labels on any overlap. -/
theorem Face.union (p q : Face n) :
    ∃ (r : Panel V D) (d : D), Edge r p.toPanel 1 ∧ Edge r q.toPanel d := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, ∀ x, x ∈ p.support → x ∈ q.support → q.tag x * d = p.tag x := by
    by_cases h : ∃ x, x ∈ p.support ∧ x ∈ q.support
    · obtain ⟨x,hx,hx'⟩ := h
      refine ⟨(q.tag x)⁻¹ * p.tag x, fun y hy hy' => ?_⟩
      rw [← mul_assoc, ← q.agree x y hx' hy', mul_inv_cancel_right, p.agree x y hx hy]
    · exact ⟨1, fun x hx hx' => (h ⟨_,hx,hx'⟩).elim⟩
  refine ⟨⟨_,p.nonempty.mono (Set.subset_union_left (t := q.support)),
    fun x => if x ∈ p.support then p.tag x else q.tag x * d⟩, d,
    ⟨Set.subset_union_left, fun x hx => (mul_one _).trans (ite_eq_left hx).symm⟩,
    ⟨Set.subset_union_right, fun x hx => ?_⟩⟩
  by_cases h : x ∈ p.support
  · exact (hd x h hx).trans (ite_eq_left h).symm
  · exact (ite_eq_right h).symm


variable (n)

def single (x : V) : Face n where
  support := {x}
  nonempty := Set.singleton_nonempty x
  tag _ := 1
  agree := by simp

def pair (x y : V) : Face n where
  support := {x,y}
  nonempty := ⟨x,Set.mem_insert _ _⟩
  tag := n.label x
  agree := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro a b (rfl | rfl) (rfl | rfl) <;> simp
    rw [n.symm, inv_mul_cancel]

def triple (x y z : V) (h : n.label y z * n.label x y = n.label x z) : Face n where
  support := {x,y,z}
  nonempty := ⟨x,Set.mem_insert _ _⟩
  tag := n.label x
  agree := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl) <;> try simp [h]
    · rw [n.symm, inv_mul_cancel]
    · rw [n.symm, inv_mul_cancel]
    · rw [n.symm, ← h, inv_mul_cancel_left]

variable {n} {p q r : Face n} {x y z : V}

abbrev Incident (p q : Face n) (d : D) := Edge p.toPanel q.toPanel d

theorem Face.single (hx : x ∈ p.support) : Incident p (single n x) (p.tag x) where
  subset := Set.singleton_subset_iff.mpr hx
  label _ hy := by cases Set.mem_singleton_iff.mp hy; exact one_mul _


theorem Face.pair (hx : x ∈ p.support) (hy : y ∈ p.support) :
    Incident p (pair n x y) (p.tag x) where
  subset := Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  label _ ha := p.agree _ _ hx
    (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy) ha)

variable {A : Type u} [Category.{v} A] (B : Face n → A)

/-- Diagram of points in the quotient, with comparison isomorphisms. -/
structure Diagram where
  arrow {p q : Face n} {d} : Incident p q d → (B p ≅ B q)
  comp {p q r : Face n} {d e f} (h : Incident p q d) (k : Incident q r e) (l : Incident p r f) :
    e * d = f → (arrow h).hom ≫ (arrow k).hom = (arrow l).hom

variable {B}

/-- Arrows with the given tag over identity. -/
structure Tracks (Q : Diagram B) (R : {p q : Face n} → (B p ⟶ B q) → D → Prop) : Prop where
  arrow {p q : Face n} {d} (h : Incident p q d) : R (Q.arrow h).hom d
  inv {p q : Face n} {f : B p ⟶ B q} [IsIso f] {d} : R f d → R (inv f) d⁻¹
  comp {p q r : Face n} {f : B p ⟶ B q} {g : B q ⟶ B r} {d e} : R f d → R g e → R (f ≫ g) (e*d)

namespace Diagram

variable (Q : Diagram B)

abbrev leg (p : Face n) (x) (hx : x ∈ p.support) : B p ⟶ B (single n x) :=
  (Q.arrow (p.single hx)).hom


/-- Comparison through the pair simplex. -/
def step (x y) : B (single n x) ⟶ B (single n y) :=
  inv (Q.leg (pair n x y) x (Set.mem_insert _ _)) ≫
    Q.leg _ y (Set.mem_insert_of_mem x rfl)

instance (x y) : IsIso (Q.step x y) := by unfold step; infer_instance

theorem leg_step (hx : x ∈ p.support) (hy : y ∈ p.support) :
    Q.leg p x hx ≫ Q.step x y = Q.leg p y hy := by
  have h := p.pair hx hy
  have e (z) (hz : z ∈ (pair n x y).support) :
      Q.leg p z (h.subset hz) = (Q.arrow h).hom ≫ Q.leg (pair n x y) z hz :=
    (Q.comp _ _ _ (h.label z hz)).symm
  rw [e x (Set.mem_insert _ _), e y (Set.mem_insert_of_mem _ rfl), Category.assoc, step,
    IsIso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency.types false in
theorem triangle (h : n.label y z * n.label x y = n.label x z) :
    Q.step x y ≫ Q.step y z = Q.step x z := by
  let p := triple n x y z h
  have hy : y ∈ p.support := Or.inr (Or.inl rfl)
  have hz : z ∈ p.support := Or.inr (Or.inr rfl)
  rw [← cancel_epi (Q.leg p x (Set.mem_insert _ _)), ← Category.assoc,
    Q.leg_step _ hy, Q.leg_step _ hz, Q.leg_step _ hz]

end Diagram


theorem Tracks.step {Q : Diagram B} {R} (h : Tracks Q R) (x y) :
    R (Q.step x y) (n.label x y) := by
  suffices R (Q.step x y) (n.label x y * (n.label x x)⁻¹) by simpa using this
  exact h.comp (h.inv (h.arrow _)) (h.arrow _)


/-!
## Subdivision

Three copies A,B,C. There are edges A-B of any label d, edges B-C of
any label e, edges A-C of any label f, and triangles if f=e*d. To
meet the flag conditions we use barycentric subdivision, i.e. add
a vertex on each edge and in each triangle.
-/

namespace Join

abbrev Vertex (D : Type) := Fin 3 ⊕ (Fin 3 × D) ⊕ (D × D)

open Cardinal in
omit [Group D] in
theorem size {κ} (h : ℵ₀ ≤ κ) (hD : #D ≤ κ) : #(Vertex D) ≤ κ := by
  have hf : #(Fin 3) ≤ κ := (mk_lt_aleph0_iff.mpr inferInstance).le.trans h
  simp only [Vertex, mk_sum, mk_prod, lift_id]
  exact add_le_of_le h hf (add_le_of_le h (mul_le_of_le h hf hD) (mul_le_of_le h hD hD))

def aV : Vertex D := .inl 0
def bV : Vertex D := .inl 1
def cV : Vertex D := .inl 2
def abV (d : D) : Vertex D := .inr (.inl (1,d))
def bcV (e : D) : Vertex D := .inr (.inl (0,e))
def acV (f : D) : Vertex D := .inr (.inl (2,f))
def center (d e : D) : Vertex D := .inr (.inr (d,e))


def toCorner (m : Fin 3 × D) (i : Fin 3) : D :=
  if i = (if m.1 = 1 then 1 else 2) then m.2 else 1

def toMid (p : D × D) (m : Fin 3 × D) : D :=
  if m.1 = 0 then p.1 else 1

def direct (p : D × D) (i : Fin 3) : D :=
  if i = 0 then 1 else if i = 1 then p.1 else p.2 * p.1

def route : Vertex D → Vertex D → D
  | .inl _, .inl _ => 1
  | .inl i, .inr (.inl m) => (toCorner m i)⁻¹
  | .inl i, .inr (.inr p) => (direct p i)⁻¹
  | .inr (.inl m), .inl i => toCorner m i
  | .inr (.inr p), .inl i => direct p i
  | .inr (.inl _), .inr (.inl _) => 1
  | .inr (.inl m), .inr (.inr p) => (toMid p m)⁻¹
  | .inr (.inr p), .inr (.inl m) => toMid p m
  | .inr (.inr _), .inr (.inr _) => 1

def net (D : Type) [Group D] : Net (Vertex D) D where
  label := route
  refl := by rintro (_|_|_) <;> rfl
  symm := by rintro (_|_|_) (_|_|_) <;> simp [route]


end Join

namespace Diagram

open Join

variable {Y : Face (net D) → A} (Q : Diagram Y)

def via (i m j : Vertex D) : Y (single _ i) ⟶ Y (single _ j) :=
  inv (Q.step m i) ≫ Q.step m j

instance (i m j) : IsIso (Q.via i m j) := by unfold via; infer_instance

theorem step_via (t i m j : Vertex D)
    (hi : route m i * route t m = route t i)
    (hj : route m j * route t m = route t j) :
    Q.step t i ≫ Q.via i m j = Q.step t j := by
  rw [← Q.triangle (x := t) (y := m) hi, Category.assoc, via, IsIso.hom_inv_id_assoc]
  exact Q.triangle hj

abbrev ab (d : D) := Q.via aV (abV d) bV
abbrev bc (d : D) := Q.via bV (bcV d) cV
abbrev ac (d : D) := Q.via aV (acV d) cV

theorem product (d e : D) : Q.ab d ≫ Q.bc e = Q.ac (e*d) := by
  rw [← cancel_epi (Q.step (center d e) aV), ← Category.assoc]
  unfold ab bc ac
  rw [step_via, step_via, step_via]
  · exact mul_one 1
  · exact mul_one (e*d)
  · exact one_mul d
  · rfl
  · exact mul_one 1
  · exact mul_one d


/-- Coherent inertia. -/
def loop : D →* End (Y (single _ aV)) where
  toFun d := Q.ab d ≫ inv (Q.ab 1)
  map_one' := IsIso.hom_inv_id _
  map_mul' e d := by
    have via : inv (Q.ab 1) ≫ Q.ab e ≫ Q.bc 1 = Q.bc e := by
      rw [← cancel_epi (Q.ab 1), IsIso.hom_inv_id_assoc, product, product, one_mul, mul_one]
    have h : Q.ab (e*d) = Q.ab d ≫ inv (Q.ab 1) ≫ Q.ab e := by
      rw [← cancel_mono (Q.bc 1), Category.assoc, Category.assoc, via,
        product, product, one_mul]
    rw [h]
    simp only [End.mul_def, Category.assoc]

end Diagram

open Join in
theorem Tracks.loop {Y : Face (net D) → A} {Q : Diagram Y} {R}
    (h : Tracks Q R) (d) : R (Q.loop d) d := by
  have ha (d : D) : R (Q.ab d) d := by
    have hd := h.comp (h.inv (h.step (abV d) aV)) (h.step (abV d) bV)
    change R (Q.ab d) (d * 1⁻¹) at hd
    simpa using hd
  simpa using! h.comp (ha d) (h.inv (ha 1))

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Crown
