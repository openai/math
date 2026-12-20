module

public import OAI.NumberTheory.RankCircuits.Scene
public import OAI.NumberTheory.RankCircuits.Spectrum.Cell

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set Scene
open scoped RealInnerProductSpace Pointwise

structure Frame (S : Scene) where
  E : Type
  [nag : NormedAddCommGroup E]
  [ips : InnerProductSpace ℝ E]
  [fd : FiniteDimensional ℝ E]
  [ms : MeasurableSpace E]
  [bs : BorelSpace E]
  apt : S.Apt E

attribute [instance] Frame.nag Frame.ips Frame.fd Frame.ms Frame.bs

variable {S : Scene}

def Frame.ofApt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (a : S.Apt E) : Frame S where
  E := E
  apt := a

instance : Nonempty (Frame S) := ⟨Frame.ofApt (Classical.ofNonempty : S.Apt ℝ)⟩

abbrev Frame.M (F : Frame S) := FloorSpace F.E
abbrev Frame.H (F : Frame S) : F.M := Scene.up F.E
abbrev Frame.site (F : Frame S) (x : F.M) := F.apt.site x

/-- Cut regularity witness. -/
structure IsCut {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Set E) (x : E) (b : ℝ) : Prop where
  cell : IsCell U
  dir : x ≠ 0
  allowed : 0 ∈ U → b ≠ 0

namespace IsCut

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set E} {x : E} {b : ℝ}

lemma left (h : IsCut U x b) : IsCell (U ∩ half x b) :=
  h.cell.cut _ _ h.dir h.allowed

lemma flip (h : IsCut U x b) : IsCut U (-x) (-b) :=
  ⟨h.cell, neg_ne_zero.mpr h.dir, fun h0 => neg_ne_zero.mpr (h.allowed h0)⟩

lemma smul (h : IsCut U x b) {t : ℝ} (ht : 0 < t) : IsCut (t • U) x (t * b) := by
  refine ⟨h.cell.smul ht, h.dir, fun h0 => mul_ne_zero ht.ne' (h.allowed ?_)⟩
  rw [← smul_mem_smul_set_iff₀ ht.ne', smul_zero]
  exact h0

end IsCut

/-- Cells obtained by cutting in tandem, matching one-sided rays,
or both directions when `both` is true. -/
inductive Tandem (both : Bool) (F G : Frame S) :
    Set F.M → Set G.M → Prop
| univ : Tandem both F G univ univ
| cut {U V} (h : Tandem both F G U V) {x y b}
    (lx : IsCut U x b) (ly : IsCut V y b)
    (e : F.site x = G.site y)
    (e' : both = true → F.site (-x) = G.site (-y)) :
    Tandem both F G (U ∩ half x b) (V ∩ half y b)

namespace Tandem

variable {both : Bool} {F G : Frame S} {U : Set F.M} {V : Set G.M}

lemma symm (h : Tandem both F G U V) : Tandem both G F V U := by
  induction h with
  | univ => exact .univ
  | cut _ hx hy e e' ih => exact ih.cut hy hx e.symm (fun b => (e' b).symm)

lemma cell (h : Tandem both F G U V) : IsCell U := by
  cases h with
  | univ => exact .univ
  | cut _ hx => exact hx.left

lemma oneSided (h : Tandem both F G U V) : Tandem false F G U V := by
  induction h with
  | univ => exact .univ
  | cut _ hx hy e _ ih => exact ih.cut hx hy e (by simp)

lemma smul (h : Tandem both F G U V) {t : ℝ} (ht : 0 < t) :
    Tandem both F G (t • U) (t • V) := by
  induction h with
  | univ => rw [smul_set_univ₀ ht.ne', smul_set_univ₀ ht.ne']; exact .univ
  | cut _ hx hy e e' ih =>
    rw [smul_set_inter₀ ht.ne', smul_set_inter₀ ht.ne',
        half_smul _ _ ht, half_smul _ _ ht]
    exact ih.cut (hx.smul ht) (hy.smul ht) e e'

end Tandem

/-- Algebraic projection laws on regular cells. -/
structure Action (S : Scene) (K : Type*) (A : Type*) [CommRing K] [CommRing A] [Algebra K A] where
  /-- Projection to irregular cells can be set to zero; not constrained. -/
  e (F : Frame S) (U : Set F.M) : A →ₗ[K] A
  univ (F : Frame S) (a) : e F univ a = a
  empty (F : Frame S) (a) : e F ∅ a = 0
  cut (F : Frame S) {U : Set F.M} {x b} (h : IsCut U x b) (a) :
    e F (U ∩ half x b) a + e F (U ∩ half (-x) (-b)) a = e F U a
  inter (F : Frame S) {U V : Set F.M} (hU : IsCell U) (hV : IsCell V) (a) :
    e F U (e F V a) = e F (U ∩ V) a
  one (F : Frame S) {U : Set F.M} (hU : IsCell U) (h0 : 0 ∈ U) : e F U 1 = 1
  one_zero (F : Frame S) {U : Set F.M} (hU : IsCell U) (h0 : 0 ∉ U) : e F U 1 = 0
  mul (F : Frame S) {U V W : Set F.M} (hU : IsCell U) (hV : IsCell V)
      (hW : IsCell W) (h : U + V ⊆ W)
      {a b} (ha : e F U a = a) (hb : e F V b = b) :
    e F W (a*b) = a*b
  cross {F G : Frame S} {U : Set F.M} {V : Set G.M} (h : Tandem false F G U V)
      {a} (ha : e F U a = a) : e G V a = a

namespace Action

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
  (p : Action S K A) (F : Frame S) {U V : Set F.M}

lemma idempotent (h : IsCell U) (a) : p.e F U (p.e F U a) = p.e F U a := by
  rw [p.inter F h h, inter_self]

lemma disjoint_range (hU : IsCell U) (hV : IsCell V)
    (h : Disjoint U V) {a : A} (ha : p.e F V a = a) :
    p.e F U a = 0 := by
  rw [← ha, p.inter F hU hV, disjoint_iff_inter_eq_empty.mp h, p.empty]

lemma cross_eq {F G : Frame S} {U : Set F.M} {V : Set G.M}
    (h : Tandem true F G U V) (a) : p.e F U a = p.e G V a := by
  induction h with
  | univ => rw [p.univ, p.univ]
  | @cut U V h x y b hx hy e e' ih =>
    have h1 := (h.cut hx hy e e').oneSided
    have h2 := h.oneSided.cut hx.flip hy.flip (e' rfl) (by simp)
    have aux : p.e F (U ∩ half x b) a = p.e F (U ∩ half x b) (p.e F U a) := by
      rw [p.inter F hx.left hx.cell, inter_eq_left.mpr inter_subset_left]
    rw [aux, ih, ← p.cut G hy, map_add, p.cross h1.symm (p.idempotent G hy.left a)]
    have hd : Disjoint (U ∩ half x b) (U ∩ half (-x) (-b)) :=
      disjoint_left.mpr (by simp; exact fun _ _ h _ => h.le)
    rw [p.disjoint_range F hx.left hx.flip.left hd (p.cross h2.symm (p.idempotent G hy.flip.left a)),
        add_zero]

end Action
end OAI.NumberTheory.RankCircuits.Spectrum
