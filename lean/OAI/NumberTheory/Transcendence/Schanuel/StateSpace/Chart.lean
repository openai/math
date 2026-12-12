module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Alphabet
public import Mathlib.Algebra.Exact.Basic

/-!
# Register charts and triangular maps (§D6)

A chart is simply an equivalence from a label set to a product. Good charts express
an exact sequence of abelian groups (with chosen section).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Function

variable {X Q K Y R L : Type}

/-- Product chart. -/
def zipChart (e : X ≃ Q × K) (d : Y ≃ R × L) : X × Y ≃ (Q × R) × (K × L) :=
  (e.prodCongr d).trans (Equiv.prodProdProdComm ..)

@[simp] lemma zipChart_apply (e : X ≃ Q × K) (d : Y ≃ R × L) (p : X × Y) :
    zipChart e d p = (((e p.1).1, (d p.2).1), (e p.1).2, (d p.2).2) := rfl

@[simp] lemma zipChart_symm_apply (e : X ≃ Q × K) (d : Y ≃ R × L) (p : (Q × R) × (K × L)) :
    (zipChart e d).symm p = (e.symm (p.1.1, p.2.1), d.symm (p.1.2, p.2.2)) := rfl

/-- Trivial charts: concentrated in quotient degree or kernel degree. -/
def allQ (X : Type) : X ≃ X × Unit := (Equiv.prodPUnit X).symm
def allK (X : Type) : X ≃ Unit × X := (Equiv.uniqueProd X Unit).symm

@[simp] lemma allQ_apply (x : X) : allQ X x = (x, ()) := rfl
@[simp] lemma allK_apply (x : X) : allK X x = ((), x) := rfl
@[simp] lemma allQ_symm_apply (p : X × Unit) : (allQ X).symm p = p.1 := rfl
@[simp] lemma allK_symm_apply (p : Unit × X) : (allK X).symm p = p.2 := rfl

section

variable [AddCommGroup X]

/-- Chart for the comparator: inputs ordered like (target, source) in $D$. -/
def diffChart (X : Type) [AddCommGroup X] : X × X ≃ X × X :=
  (Equiv.prodComm _ _).trans ((shear id).trans (Equiv.prodComm _ _))

@[simp] lemma diffChart_apply (p : X × X) : diffChart X p = (p.1 - p.2, p.2) := rfl
@[simp] lemma diffChart_symm_apply (p : X × X) :
    (diffChart X).symm p = (p.1 + p.2, p.2) := rfl

end

/-- A set map is triangular relative to source and target chart with components $g,h$
if in coordinates it's $(q,k)↦(g q,h k + α q)$ for some $α$. -/
def Triangular [Add L] (e : X ≃ Q × K) (d : Y ≃ R × L)
    (f : X → Y) (g : Q → R) (h : K → L) : Prop :=
  ∃ α : Q → L, ∀ q k, d (f (e.symm (q, k))) = (g q, h k + α q)

variable [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]

/-- Good chart: the first coordinate gives a quotient homomorphism and the second
records the kernel coordinate (relative to a section preserving zero). -/
structure GoodChart (e : X ≃ Q × K) : Prop where
  zero : e 0 = 0
  add (x y : X) : (e (x + y)).1 = (e x).1 + (e y).1
  translate (x : X) (k : K) : (e (x + e.symm (0, k))).2 = (e x).2 + k

namespace GoodChart

variable {e : X ≃ Q × K} (g : GoodChart e)

/-- The quotient map. -/
def proj (g : GoodChart e) : X →+ Q where
  toFun x := (e x).1
  map_zero' := by rw [g.zero]; rfl
  map_add' := g.add

lemma proj_apply (x : X) : g.proj x = (e x).1 := rfl

@[simp] lemma proj_symm (p : Q × K) : g.proj (e.symm p) = p.1 := by
  rw [proj_apply, Equiv.apply_symm_apply]

lemma surjective : Surjective g.proj :=
  fun q => ⟨e.symm (q,0), by simp⟩

include g in
lemma add_symm (q : Q) (a b : K) :
    e.symm (q, a) + e.symm (0, b) = e.symm (q, a+b) := by
  apply e.injective
  simp only [Equiv.apply_symm_apply]
  apply Prod.ext
  · simp [g.add]
  · simp [g.translate]

include g in
lemma split (q : Q) (k : K) :
    e.symm (q, k) = e.symm (q, 0) + e.symm (0, k) := by
  rw [g.add_symm, zero_add]

include g in
lemma symm_zero : e.symm 0 = 0 := by
  apply e.injective
  simp [g.zero]

/-- The subgroup injection. -/
def incl (g : GoodChart e) : K →+ X where
  toFun k := e.symm (0, k)
  map_zero' := g.symm_zero
  map_add' a b := (g.add_symm 0 a b).symm

lemma incl_apply (k : K) : g.incl k = e.symm (0,k) := rfl

@[simp] lemma apply_incl (k : K) : e (g.incl k) = (0,k) :=
  e.apply_symm_apply _

lemma injective : Injective g.incl :=
  fun _ _ h => congrArg Prod.snd (e.symm.injective h)

lemma exact : Exact g.incl g.proj := by
  intro x
  constructor
  · intro h
    exact ⟨(e x).2, e.injective (by simp only [apply_incl]; exact Prod.ext h.symm rfl)⟩
  · rintro ⟨k,rfl⟩
    simp [incl_apply]

include g in
/-- Subtraction in chart coordinates has a correction depending on quotient coordinates
only. -/
lemma sub : ∃ c : Q → Q → K, ∀ q k r l,
    e (e.symm (q,k) - e.symm (r,l)) = (q-r, k-l + c q r) := by
  refine ⟨fun q r => (e (e.symm (q,0) - e.symm (r,0))).2, fun q k r l => Prod.ext ?_ ?_⟩
  · simp [← g.proj_apply]
  · rw [g.split q k, g.split r l, add_sub_add_comm,
      ← g.incl_apply, ← g.incl_apply, ← map_sub g.incl, g.incl_apply, g.translate]
    exact add_comm _ _

lemma of_addEquiv (e : X ≃+ Q × K) : GoodChart e.toEquiv where
  zero := e.map_zero
  add x y := by simp
  translate x k := by simp

lemma refl : GoodChart (Equiv.refl (Q × K)) :=
  by exact of_addEquiv (AddEquiv.refl (Q × K))

lemma allQ : GoodChart (allQ X) where
  zero := rfl
  add _ _ := rfl
  translate _ _ := rfl

lemma allK : GoodChart (allK X) where
  zero := rfl
  add _ _ := rfl
  translate _ _ := rfl

lemma diff : GoodChart (diffChart X) where
  zero := by simp
  add x y := by simp [add_sub_add_comm]
  translate _ _ := rfl

variable [AddCommGroup Y] [AddCommGroup R] [AddCommGroup L] {d : Y ≃ R × L}

include g in
lemma zip (h : GoodChart d) : GoodChart (zipChart e d) where
  zero := by simp [g.zero, h.zero]
  add x y := by simp [g.add, h.add]
  translate x k := by simp [g.translate, h.translate]; rfl

lemma triangular (h : GoodChart d)
    (f : X →+ Y) (q : Q → R) (k : K → L)
    (hq : ∀ x, h.proj (f x) = q (g.proj x))
    (hk : ∀ i, f (g.incl i) = h.incl (k i)) :
    Triangular e d f q k := by
  refine ⟨fun r => (d (f (e.symm (r,0)))).2, fun r i => Prod.ext ?_ ?_⟩
  · simp [← h.proj_apply, hq]
  · rw [g.split, map_add, ← g.incl_apply, hk, h.incl_apply, h.translate]
    exact add_comm _ _

end GoodChart

/-- A short exact sequence can be put in good-chart coordinates. -/
theorem exists_goodChart_of_exact (i : K →+ X) (p : X →+ Q) (hi : Injective i)
    (hp : Surjective p) (he : Exact i p) :
    ∃ (e : X ≃ Q × K) (g : GoodChart e), g.incl = i ∧ g.proj = p := by
  obtain ⟨s, section_eq⟩ := hp.hasRightInverse
  let t q := s q - s 0
  have t0 : t 0 = 0 := sub_self _
  have pt q : p (t q) = q := by
    rw [map_sub, section_eq, section_eq, sub_zero]
  let f (b : Q × K) := t b.1 + i b.2
  have proj b : p (f b) = b.1 := by rw [map_add, pt, he.apply_apply_eq_zero, add_zero]
  have inj : Injective f := by
    rintro ⟨q,k⟩ ⟨r,l⟩ h
    have h' := congrArg p h
    rw [proj, proj] at h'
    change q = r at h'
    subst r
    exact Prod.ext rfl (hi (add_left_cancel h))
  have surj : Surjective f := by
    intro x
    have : p (x - t (p x)) = 0 := by rw [map_sub, pt, sub_self]
    obtain ⟨k,hk⟩ := (he _).mp this
    exact ⟨(p x,k), by simp [f, hk]⟩
  let e := (Equiv.ofBijective f ⟨inj, surj⟩).symm
  have proj' x : (e x).1 = p x := by
    rw [← proj]
    exact congrArg p (e.symm_apply_apply x)
  have inc k : e.symm (0,k) = i k := by
    change t 0 + i k = _
    rw [t0, zero_add]
  have add k q l : e.symm (q,l) + e.symm (0,k) = e.symm (q,l+k) := by
    rw [inc]
    change t q + i l + i k = t q + i (l+k)
    rw [map_add, add_assoc]
  have g : GoodChart e := {
    zero := by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      exact ((inc 0).trans i.map_zero).symm
    add x y := by rw [proj', proj', proj', map_add]
    translate x k := by
      obtain ⟨⟨q,l⟩,rfl⟩ := e.symm.surjective x
      rw [add, e.apply_symm_apply, e.apply_symm_apply]
  }
  exact ⟨e, g, DFunLike.ext _ _ inc, DFunLike.ext _ _ proj'⟩

end OAI.NumberTheory.Transcendence.Schanuel

namespace OAI.NumberTheory.Transcendence.Schanuel

variable {X Y : Type} [AddCommGroup Y]

/-- Read an output plus a fresh coordinate. -/
def mixQuot (f : X → Y) : X × Y ≃ Y × X :=
  (byKey (fun x => Equiv.addLeft (f x))).trans (Equiv.prodComm ..)

@[simp] lemma mixQuot_apply (f : X → Y) (p : X × Y) :
    mixQuot f p = (f p.1 + p.2, p.1) := rfl

@[simp] lemma mixQuot_symm_apply (f : X → Y) (p : Y × X) :
    (mixQuot f).symm p = (p.2, -f p.2 + p.1) := rfl

end OAI.NumberTheory.Transcendence.Schanuel
