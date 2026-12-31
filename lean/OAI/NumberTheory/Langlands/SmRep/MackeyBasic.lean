module

public import OAI.NumberTheory.Langlands.SmRep.InductionBasic
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Setup for Mackey restriction
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open Set Topology

variable {L M : Type} [Group L] [TopologicalSpace L] [Group M] [TopologicalSpace M]
variable {f : H →ₜ* G} {j : L →ₜ* G} {x : G} {i : M →ₜ* H} {k : M →ₜ* L}
variable {π : SmRep H} {U V : Set G}

/-- Double coset `f(H)xj(L)`. -/
def doubleCoset (f : H →ₜ* G) (x : G) (j : L →ₜ* G) : Set G :=
  {g | ∃ h l, g = f h * x * j l}

lemma mem_doubleCoset {g : G} :
    g ∈ doubleCoset f x j ↔ ∃ h l, g = f h * x * j l := Iff.rfl

@[simp] lemma mem_doubleCoset_self (f : H →ₜ* G) (x : G) (j : L →ₜ* G) :
    x ∈ doubleCoset f x j := ⟨1,1,by simp⟩

lemma doubleCoset_left (a : H) {g : G} (hg : g ∈ doubleCoset f x j) :
    f a * g ∈ doubleCoset f x j := by
  obtain ⟨h,l,rfl⟩ := hg
  exact ⟨a*h,l,by simp [mul_assoc]⟩

lemma doubleCoset_right {g : G} (hg : g ∈ doubleCoset f x j) (b : L) :
    g * j b ∈ doubleCoset f x j := by
  obtain ⟨h,l,rfl⟩ := hg
  exact ⟨h,l*b,by simp [mul_assoc]⟩

/-- (Weak) fiber product square at `x`. -/
structure MackeySquare (f : H →ₜ* G) (j : L →ₜ* G) (x : G)
    (i : M →ₜ* H) (k : M →ₜ* L) : Prop where
  comm (m : M) : f (i m) * x = x * j (k m)
  onto (h : H) (l : L) : f h * x = x * j l → ∃ m, i m = h ∧ k m = l

/-- Stable open set. -/
structure MackeyPatch (f : H →ₜ* G) (j : L →ₜ* G) (U : Set G) : Prop where
  isOpen : IsOpen U
  left (h : H) (g : G) : g ∈ U → f h * g ∈ U
  right (l : L) (g : G) : g ∈ U → g * j l ∈ U

namespace MackeyPatch

lemma empty (f : H →ₜ* G) (j : L →ₜ* G) : MackeyPatch f j ∅ :=
  ⟨isOpen_empty, fun _ _ => id, fun _ _ => id⟩

lemma univ (f : H →ₜ* G) (j : L →ₜ* G) : MackeyPatch f j Set.univ :=
  ⟨isOpen_univ, fun _ _ _ => mem_univ _, fun _ _ _ => mem_univ _⟩

variable (p : MackeyPatch f j U)
include p

lemma doubleCoset_subset (hx : x ∈ U) : doubleCoset f x j ⊆ U := by
  rintro _ ⟨h,l,rfl⟩
  exact p.right _ _ (p.left _ _ hx)

lemma diff (h : IsOpen (U \ doubleCoset f x j)) : MackeyPatch f j (U \ doubleCoset f x j) where
  isOpen := h
  left a g hg := ⟨p.left a g hg.1, fun e => hg.2 (by simpa using doubleCoset_left a⁻¹ e)⟩
  right b g hg := ⟨p.right b g hg.1, fun e => hg.2 (by simpa using doubleCoset_right e b⁻¹)⟩

lemma orbit_locallyClosed (hx : x ∈ U) (h : IsOpen (U \ doubleCoset f x j)) :
    IsLocallyClosed (doubleCoset f x j) := by
  refine ⟨U,(U \ doubleCoset f x j)ᶜ,p.isOpen,h.isClosed_compl,?_⟩
  have := p.doubleCoset_subset hx
  ext g
  constructor
  · intro hg
    exact ⟨this hg,fun hn => hn.2 hg⟩
  · rintro ⟨hg,hn⟩
    by_contra e
    exact hn ⟨hg,e⟩

variable [IsTopologicalGroup G]

def sub (π : SmRep H) : ((π.cind f).pull j).Sub where
  toSubmodule :=
    { carrier := {v | ∀ g, g ∉ U → π.evalCind f g v = 0}
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun ha hb g hg => by rw [map_add, ha g hg, hb g hg, add_zero]
      smul_mem' := fun _ _ ha g hg => by rw [map_smul, ha g hg, smul_zero] }
  stable l v hv g hg := hv (g * j l) fun h => hg (by simpa using p.right l⁻¹ _ h)

def rep (π : SmRep H) : SmRep L := ((π.cind f).pull j).sub (p.sub π)

lemma mem_sub (v : π.cind f) :
    v ∈ p.sub π ↔ ∀ g, g ∉ U → π.evalCind f g v = 0 := Iff.rfl

def incl (π : SmRep H) : (p.rep π).Hom ((π.cind f).pull j) := (p.sub π).incl

def inclusion (q : MackeyPatch f j V) (h : U ⊆ V) (π : SmRep H) :
    (p.rep π).Hom (q.rep π) where
  toFun v := ⟨v.val, fun g hg => v.property g (mt (@h g) hg)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  comm' _ _ := rfl

lemma rep_empty (h : U = ∅) (π : SmRep H) : Subsingleton (p.rep π) :=
  ⟨fun v w => Subtype.ext (π.ext_cind f fun g => by
    rw [v.property g (by simp [h]), w.property g (by simp [h])])⟩

def repUniv (h : U = Set.univ) (π : SmRep H) :
    (p.rep π).Iso ((π.cind f).pull j) :=
  (p.incl π).ofBijective ⟨fun _ _ => Subtype.ext, fun v => ⟨⟨v,(p.mem_sub v).mpr
    (by simp [h])⟩, rfl⟩⟩

lemma incl_repUniv_symm (h : U = Set.univ) (v : π.cind f) :
    p.incl π ((p.repUniv h π).symm v) = v :=
  (p.repUniv h π).apply_symm_apply v

end MackeyPatch

def orbitParam (f : H →ₜ* G) (x : G) (j : L →ₜ* G) :
    H × L → doubleCoset f x j :=
  fun z => ⟨f z.1 * x * j z.2, _, _, rfl⟩

lemma orbitParam_surjective : Function.Surjective (orbitParam f x j) := by
  rintro ⟨_,h,l,rfl⟩
  exact ⟨(h,l),rfl⟩

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [IsTopologicalGroup H] [IsTopologicalGroup L] [SigmaCompactSpace H] [SigmaCompactSpace L]

lemma orbitParam_isOpenMap (hc : IsLocallyClosed (doubleCoset f x j)) :
    IsOpenMap (orbitParam f x j) := by
  have := hc.locallyCompactSpace
  let : MulAction (H × L) (doubleCoset f x j) :=
    { smul := fun z y => ⟨f z.1 * y.val * j z.2⁻¹,
        doubleCoset_right (doubleCoset_left _ y.property) _⟩
      one_smul := fun y => Subtype.ext (by
        change f 1 * y.val * j (1 : L)⁻¹ = y.val
        simp)
      mul_smul := fun a b y => Subtype.ext (by
        change f (a.1 * b.1) * y.val * j (a.2 * b.2)⁻¹ =
          f a.1 * (f b.1 * y.val * j b.2⁻¹) * j a.2⁻¹
        simp [mul_assoc]) }
  have : ContinuousSMul (H × L) (doubleCoset f x j) := by
    constructor
    exact (show Continuous (fun p : (H × L) × doubleCoset f x j =>
      f p.1.1 * p.2.val * j p.1.2⁻¹) by fun_prop).subtype_mk _
  let e := (Homeomorph.refl H).prodCongr (Homeomorph.inv L)
  let x₀ : doubleCoset f x j := ⟨x,mem_doubleCoset_self ..⟩
  have eq (z) : orbitParam f x j z = (e z) • x₀ := Subtype.ext (by
    change f z.1 * x * j z.2 = f z.1 * x * j z.2⁻¹⁻¹
    rw [inv_inv])
  have : MulAction.IsPretransitive (H × L) (doubleCoset f x j) := by
    constructor
    intro a b
    obtain ⟨z,rfl⟩ := orbitParam_surjective a
    obtain ⟨w,rfl⟩ := orbitParam_surjective b
    rw [eq, eq]
    exact ⟨e w * (e z)⁻¹, by rw [mul_smul, inv_smul_smul]⟩
  rw [funext eq]
  exact (isOpenMap_smul_of_sigmaCompact x₀).comp e.isOpenMap

lemma compact_cover_of_openMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace X] {p : X → Y} (hp : IsOpenMap p) (hs : Function.Surjective p)
    {C : Set Y} (hc : IsCompact C) :
    ∃ D, IsCompact D ∧ C ⊆ p '' D := by
  have (y : Y) : ∃ D, IsCompact D ∧ p '' D ∈ 𝓝 y := by
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨D,hD,h⟩ := exists_compact_mem_nhds x
    exact ⟨D,hD,hp.image_mem_nhds h⟩
  choose D hD hn using this
  obtain ⟨s,_,h⟩ := hc.elim_nhds_subcover _ (fun y _ => hn y)
  refine ⟨⋃ y ∈ s, D y, s.finite_toSet.isCompact_biUnion (fun y _ => hD y), ?_⟩
  simp only [image_iUnion]
  exact h

lemma doubleCoset_compact [LocallyCompactSpace H] [LocallyCompactSpace L]
    (ho : IsLocallyClosed (doubleCoset f x j)) {C : Set G} (hc : IsCompact C)
    (h : C ⊆ doubleCoset f x j) :
    ∃ D : Set L, IsCompact D ∧ ∀ g ∈ C, ∃ h, ∃ l ∈ D, g = f h * x * j l := by
  have := isCompact_iff_compactSpace.mp hc
  obtain ⟨E,hE,hcov⟩ := compact_cover_of_openMap (orbitParam_isOpenMap ho) orbitParam_surjective
    (isCompact_range (continuous_subtype_val.subtype_mk (fun a : C => h a.property)))
  refine ⟨_, hE.image continuous_snd, ?_⟩
  intro g hg
  obtain ⟨z,hz,e⟩ := hcov ⟨⟨g,hg⟩,rfl⟩
  exact ⟨z.1,z.2,⟨z,hz,rfl⟩,congrArg Subtype.val e.symm⟩

end OAI.NumberTheory.Langlands.SmRep
