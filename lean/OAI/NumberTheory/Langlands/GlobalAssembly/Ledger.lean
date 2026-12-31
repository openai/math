module

public import OAI.NumberTheory.Langlands.GlobalAssembly.Formation

/-!
# Comparison framework: ledgers

Logs (class maps) at levels of the absolute Galois group. Common language
for local-global comparison, global uniqueness, and recognition (paper 2).
-/

public section
noncomputable section

open OAI.NumberTheory.Langlands

open Filter Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly

open Langlands.CFT Langlands.WeilAtlas

abbrev Q := pack ℚ
abbrev Posn := Arrow Q
abbrev High := GArrow Q

variable {F E : GObj}

theorem galois_iff (i : Posn F) : i.base.IsGalois ↔ IsGalois ℚ F := by
  rw [Subsingleton.elim i.base (algebraMap ℚ F)]
  exact RingHom.isGalois_algebraMap ..

abbrev base : High Q :=
  ⟨.id Q,(galois_iff _).mpr (inferInstanceAs (IsGalois ℚ ℚ))⟩

theorem mem_base (x) : x ∈ base.range :=
  ⟨x,by change (ClosureHom.id Q).galMap x = x; simp⟩

variable {D W : Type} [Group D] [TopologicalSpace D] [Group W] [TopologicalSpace W]

@[expose] def overAt (gal : D →ₜ* AbsGal ℚ) (i : Posn F) : Subgroup D :=
  i.range.comap gal.toMonoidHom

/-- A group over Galois and class maps on the field subgroups. Each
`mark` is totalized; we ignore its value off the subgroup in question. -/
structure Ledger (D : Type) [Group D] [TopologicalSpace D] where
  gal : D →ₜ* AbsGal ℚ
  mark {F : GObj} : Posn F → D → IdeleClass F
  continuous {F : GObj} (i : Posn F) : Continuous (mark i)
  mul {F : GObj} {i : Posn F} {x y} : x ∈ overAt gal i → y ∈ overAt gal i →
    mark i (x*y) = mark i x * mark i y
  wants {F : GObj} : Posn F → Prop
  high {F : GObj} (f : High F) : wants f.toArrow

end OAI.NumberTheory.Langlands.GlobalAssembly

namespace OAI.NumberTheory.Langlands.GlobalAssembly.Ledger

open Langlands.CFT Langlands.WeilAtlas

variable {F E : GObj} {D W : Type} [Group D] [TopologicalSpace D]
  [Group W] [TopologicalSpace W] (A : Ledger D) (B : Ledger W)

abbrev over (i : Posn F) := overAt A.gal i
abbrev proj (f : High F) : D →* f.base.Gal := f.q.comp A.gal.toMonoidHom

theorem one_iff (f : High F) (x) : A.proj f x = 1 ↔ x ∈ A.over f.toArrow :=
  f.one_iff _

theorem base_mem (x) : x ∈ A.over base.toArrow := mem_base _

theorem mono {i : Posn F} {j : Posn E} (h : j.range ≤ i.range) :
    A.over j ≤ A.over i := fun _ hx => h hx

theorem op (i : Posn F) : IsOpen (A.over i : Set D) := i.op.preimage A.gal.continuous

theorem one (i : Posn F) : A.mark i 1 = 1 := by
  simpa using A.mul (A.over i).one_mem (A.over i).one_mem

theorem div {i : Posn F} {x y} (hx : x ∈ A.over i) (hy : y ∈ A.over i) :
    A.mark i (x/y) = A.mark i x / A.mark i y :=
  eq_div_iff_mul_eq'.mpr ((A.mul ((A.over i).div_mem hx hy) hy).symm.trans
    (by rw [div_mul_cancel]))

/-- Compatibility of class maps via norms. -/
@[expose] def Coherent : Prop :=
  ∀ {F E : GObj} {i : Posn F} {j : Posn E}, A.wants i → A.wants j →
    ∀ (g : Arrow F E), g.comp i = j → ∀ x ∈ A.over j,
      A.mark i x = IdeleClass.norm g.base (A.mark j x)

/-- Full class maps including a cyclic compatibility. -/
structure Full : Prop where
  coherent : A.Coherent
  all {F : GObj} (i : Posn F) : A.wants i
  cyclic {F E : GObj} {f : High F} {i : Posn E} {b : GArrow E F}
      (d : Cut f i b) (x : D) {s} : Generates s → d.sub s = A.proj f x →
    A.mark f.toArrow (x ^ b.base.degree) = IdeleClass.map b.base (A.mark i x)

/-- Compatibility with Galois action at normal levels. -/
structure Rich : Prop where
  onto {F : GObj} (f : High F) : Function.Surjective (A.proj f)
  conj {F : GObj} (f : High F) (x) {y} : y ∈ A.over f.toArrow →
    A.mark f.toArrow (x * y / x) = classAct f.base (A.proj f x) (A.mark f.toArrow y)

structure Target : Prop extends A.Full, A.Rich where
  surj {F : GObj} (f : High F) (c) : ∃ x ∈ A.over f.toArrow, A.mark f.toArrow x = c
  separates (x) : (∀ {F : GObj} (f : High F),
    x ∈ A.over f.toArrow ∧ A.mark f.toArrow x = 1) → x = 1
  proper : IsProperMap (A.mark base.toArrow)

/-- Matching in target, on all powers falling into a requested subgroup. -/
@[expose] def Good (x : D) : Prop :=
  ∃ w : W, B.gal w = A.gal x ∧
    ∀ {F : GObj} (i : Posn F), A.wants i → ∀ n : ℕ, x ^ n ∈ A.over i →
      A.mark i (x ^ n) = B.mark i (w ^ n)

/-- Good elements generate topologically: no proper open subgroup
contains them all, at each requested level. -/
@[expose] def Plenty : Prop :=
  ∀ {F : GObj} {i : Posn F}, A.wants i → ∀ H : Subgroup D, IsOpen (H : Set D) →
    (∀ x ∈ A.over i, A.Good B x → x ∈ H) → A.over i ≤ H

/-- A morphism respects Galois and the logs requested in the source. -/
structure Respects (u : D → W) : Prop where
  gal (x) : B.gal (u x) = A.gal x
  mark {F : GObj} {i : Posn F} : A.wants i → ∀ x ∈ A.over i,
    B.mark i (u x) = A.mark i x

variable {A B}

@[expose] def Rich.rel (h : A.Rich) (f : High F) : Relative (A.proj f) (classAct f.base) where
  surj := h.onto f
  ψ := A.mark f.toArrow
  mul hx hy := A.mul ((A.one_iff ..).mp hx) ((A.one_iff ..).mp hy)
  conj x _ hy := h.conj f x ((A.one_iff ..).mp hy)

theorem Target.onto_rel (h : A.Target) (f : High F) : (h.rel f).Onto := by
  intro c
  obtain ⟨x,hx,e⟩ := h.surj f c
  exact ⟨x,(A.one_iff ..).mpr hx,e⟩

end OAI.NumberTheory.Langlands.GlobalAssembly.Ledger
