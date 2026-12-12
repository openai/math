module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Basic

public section
noncomputable section

universe u v w z

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx.{u}} {Y : Cx.{v}} {X' : Cx.{w}} {Y' : Cx.{z}}

private def rightInv (p : X ⟶ₖ Y) (i : ℤ) : Y.H i →+ X.H i := by
  classical
  exact if hp : p.Qiso then (AddEquiv.ofBijective _ (hp i)).symm.toAddMonoidHom else 0

/-- Operator induced by the roof `p,q` on cohomology in degree `i`.
Totalized by zero if `p` is not a quasi-isomorphism. -/
def conn (p q : X ⟶ₖ Y) (i : ℤ) : AddMonoid.End (Y.H i) :=
  (q.H i).comp (rightInv p i)

variable {p q : X ⟶ₖ Y} {p' q' : X' ⟶ₖ Y'} {i : ℤ}

lemma conn_p (hp : p.Qiso) (q : X ⟶ₖ Y) (x : X.H i) :
    conn p q i (p.H i x) = q.H i x := by
  unfold conn rightInv
  rw [dite_eq_left hp]
  exact congrArg (q.H i) ((AddEquiv.ofBijective _ (hp i)).symm_apply_apply x)

@[simp] lemma conn_zero (p : X ⟶ₖ Y) (i : ℤ) : conn p 0 i = 0 := by
  unfold conn
  rw [Hom.zero_H]
  rfl

lemma conn_add (p q r : X ⟶ₖ Y) (i : ℤ) :
    conn p (q + r) i = conn p q i + conn p r i := by
  unfold conn
  rw [Hom.add_H]
  rfl

lemma conn_sub (p q r : X ⟶ₖ Y) (i : ℤ) :
    conn p (q - r) i = conn p q i - conn p r i := by
  unfold conn
  rw [Hom.sub_H]
  rfl

lemma conn_comp_p (hp : p.Qiso) (f : Y ⟶ₖ Y) (y : Y.H i) :
    conn p (f.comp p) i y = f.H i y := by
  obtain ⟨x, rfl⟩ := (hp i).2 y
  rw [conn_p hp, Hom.comp_H]
  rfl

lemma conn_self (hp : p.Qiso) (i : ℤ) : conn p p i = 1 := by
  apply AddMonoid.End.ext
  intro y
  obtain ⟨x, rfl⟩ := (hp i).2 y
  exact conn_p hp p x

/-- Leibniz at cochain level descends to the operator. -/
lemma conn_leibniz (hp : p.Qiso) (hp' : p'.Qiso)
    (a : X ⟶ₖ X') (b c : Y ⟶ₖ Y')
    (h : p'.comp a = b.comp p)
    (h' : q'.comp a = b.comp q + c.comp p)
    (y : Y.H i) :
    conn p' q' i (b.H i y) = b.H i (conn p q i y) + c.H i y := by
  obtain ⟨x, rfl⟩ := (hp i).2 y
  have hb : b.H i (p.H i x) = p'.H i (a.H i x) := by
    simpa using congrArg (fun f ↦ f.H i x) h.symm
  rw [hb, conn_p hp', conn_p hp]
  simpa using congrArg (fun f ↦ f.H i x) h'

lemma conn_naturality (hp : p.Qiso) (hp' : p'.Qiso)
    (a : X ⟶ₖ X') (b : Y ⟶ₖ Y')
    (h : p'.comp a = b.comp p)
    (h' : q'.comp a = b.comp q)
    (y : Y.H i) :
    conn p' q' i (b.H i y) = b.H i (conn p q i y) := by
  simpa using conn_leibniz hp hp' a b 0 h
    (by simpa using h') y

lemma conn_horizontal (hp : p.Qiso) (a : X' ⟶ₖ X) (b : X' ⟶ₖ Y)
    (h : p.comp a = b) (h' : q.comp a = 0) (y : X'.H i) :
    conn p q i (b.H i y) = 0 := by
  rw [← h, Hom.comp_H, AddMonoidHom.comp_apply, conn_p hp]
  simpa using congrArg (fun f ↦ f.H i y) h'

lemma conn_bijective_iff (hp : p.Qiso) (q : X ⟶ₖ Y) (i : ℤ) :
    Function.Bijective (conn p q i) ↔ Function.Bijective (q.H i) := by
  have h : conn p q i ∘ (p.H i) = q.H i := funext (conn_p hp q)
  rw [← h]
  exact (Function.Bijective.of_comp_iff _ (hp i)).symm

lemma conn_bijective (hp : p.Qiso) (hq : q.Qiso) (i : ℤ) :
    Function.Bijective (conn p q i) :=
  (conn_bijective_iff hp q i).2 (hq i)

lemma conn_naturality_degree (hp : p.Qiso) (hp' : p'.Qiso) {j : ℤ}
    (a : X.H i → X'.H j) (b : Y.H i → Y'.H j)
    (h : ∀ x, p'.H j (a x) = b (p.H i x))
    (h' : ∀ x, q'.H j (a x) = b (q.H i x))
    (y : Y.H i) :
    conn p' q' j (b y) = b (conn p q i y) := by
  obtain ⟨x, rfl⟩ := (hp i).2 y
  rw [← h, conn_p hp', conn_p hp, h']

end OAI.NumberTheory.Transcendence.Cx
