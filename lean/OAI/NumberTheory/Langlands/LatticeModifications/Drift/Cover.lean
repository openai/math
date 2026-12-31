module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Tray
import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Patchwork
import OAI.NumberTheory.Langlands.GeoOne

/-! # Spaced large collections of footprints -/

noncomputable section

open Set Topology Filter MeasureTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Drift
open FieldSetup Wall Plaque MGL

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {B : Shape (l.roster Unit)}

section
variable {A : Finset B.Coast} {N : A → ℕ}
  (u : ∀ y : A, Option (Fin (N y)) → l.geometry.Foot)

def collection : Tray l B where
  ι := Σ y : A, Option (Fin (N y))
  root i := i.1.val
  foot i := u i.1 i.2

lemma labels (y : A) :
    (collection u).labels y.val =
      {lab | lab () ∈ ⋃ i, tube y.val (u y i)} := by
  ext lab
  constructor
  · intro h
    obtain ⟨⟨z,i⟩,e,x⟩ := mem_iUnion₂.mp h
    obtain rfl : z = y := Subtype.ext e
    exact mem_iUnion.mpr ⟨i,x⟩
  · rintro h
    obtain ⟨i,x⟩ := mem_iUnion.mp h
    exact mem_iUnion₂.mpr ⟨⟨y,i⟩,rfl,x⟩

variable [HaveLocale] {K : A → Set (FinGL S.n F)} {δ H : ℝ}
  (h : ∀ y : A, Stack y.val (K y) δ H (u y))

include h

lemma loss (y : A) : (collection u).loss y.val ≤ H ^ (-δ) := by
  let := l.action; have ok := l.geometry_OK
  unfold Tray.loss
  rw [labels]
  exact (ok.one_mass (⋃ i, tube y.val (u y i))ᶜ).le.trans
    ((ok.matches.μ _).le.trans (h y).loss)

lemma spaced : ∃ V, (collection u).Spaced A V := by
  refine (collection u).spaced_of (fun i => (h i.1).read i.2) ?_ (fun i => i.1.property)
  rintro ⟨y,i⟩ ⟨z,j⟩ ne e
  obtain rfl : y = z := Subtype.ext e
  exact (h y).disj (fun n : i = j => ne (by cases n; rfl))

omit [HaveLocale] in
lemma roof : (collection u).Roof (⋃ y, K y) H := by
  intro w lab x
  obtain ⟨⟨y,i⟩,rfl,t⟩ := mem_iUnion₂.mp x
  exact S.roof_mono (subset_iUnion K y) le_rfl ((h y).sub i t)

end

public theorem covers [HaveLocale] [ReductionTheory] (l : S.Scope p) (laws : S.RoofLaws) :
    Covers l := by
  obtain ⟨δ,pos,c⟩ := canopy l laws
  refine ⟨δ,pos,fun B A => ?_⟩
  choose N pat using fun y : A => patchwork y.val laws c
  refine ⟨Fintype.card (Σ y, Option (Fin (N y))) + 1, Nat.succ_pos _, fun mark r => ?_⟩
  choose K k covers using fun y : A => pat y (mark y.val) (r y.val y.property)
  refine ⟨_,isCompact_iUnion k,?_⟩
  filter_upwards [eventually_all.mpr covers] with H cov
  choose u h m using cov
  obtain ⟨V,s⟩ := spaced u h
  refine ⟨collection u,V,s,Nat.le_succ _,roof u h,?_⟩
  intro y hy
  exact ⟨fun a ha => ⟨⟨⟨y,hy⟩,none⟩,rfl,m _ a ha⟩,loss u h ⟨y,hy⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Drift
