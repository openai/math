module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Shine
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Hush
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.DescendDiv

/-!
# Comparison on the quotient through grade two
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Lens

open Harmonic CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k]
variable {G : Ground} {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}
  {X : (A.D P).Test} {Y : (A.D Q).Test} {Z : (A.D R).Test}

variable [G.DivPull] [HaveOmega k]

open CompactlySupported

variable {d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ} {d : C_c(G.Pt, ℂ) →ₗ[ℂ] ℂ}


variable {Γ : Type} [Group Γ] (L : A.Lens)
  (r : A.Dance P Γ) (E : Twist Γ) (N : Cutoff)

def place : A.trio.Place L.band where
  power P := (L.slot P).cycle
  natural := L.pull_cycle
  high P := (L.slot P).echo.two

lemma echo_down :
    (L.band.inner r).Echo (L.place.entry r) where
  two _ := (L.slot P).echo.two _
  inj _ := (L.slot P).echo.inj _
  low := (L.slot P).echo.low
  range := (L.slot P).echo.range

lemma echo_stack :
    (L.band.internal r E).Echo (L.place.entryE r E) :=
  (L.echo_down r).twist _ _

def emberE {S : Sys ℂ r.site.Test} :
    ExtOne r.site.J S (r.deck.tags.sys E (r.sys A.kerC)) →ₗ[ℂ]
      Hyper.H r.site.J S (L.band.field r E) :=
  ExtOne.into (L.place.entryE r E)

theorem emberE_injective {S : Sys ℂ r.site.Test} :
    Function.Injective (L.emberE r E (S := S)) :=
  (L.echo_stack r E).into_injective

/-- Comparison on the stack. -/
def glitter : r.Total N E →ₗ[ℂ] L.band.total r E :=
  (L.compare N).post r E

lemma slice_glitter (x l) :
    L.band.slice r E l (L.glitter r E N x) = L.shine N P (r.hear N E l x) :=
  (L.compare N).slice_post r E _ _

lemma glitter_c₁ (p : A.Powers d₀) (v) :
    L.glitter r E N (r.c₁ N E p v) = L.emberE r E
      ((A.trio.downE r E).boundary (r.send E (r.ch E v))) :=
  p.unmask.mark r E (p.gradeTwo N) L.place (L.compare N) (fun _ => L.compare_entry N)
    (r.send E (r.ch E v))

lemma abs_emberE_hush (p : A.Powers d₀) {U : Off r.site.Test} (v : r.calm E U) :
    Hyper.H.pre U.abs (L.emberE r E (r.hush E U v)) =
      L.glitter r E N (r.c₁ N E p v.val) := by
  rw [glitter_c₁,← r.abs_hush]
  exact Hyper.H.pre_post ..

lemma hear_top {i x} (hx : x ∈ r.top N E i) (l) :
    r.hear N E l x ∈ (A.score N P).top (A.D P).J i :=
  (r.res_top_iff N E _ _).mp
    (((A.band N).high r E).pull_top r.incl.lifts hx) l

variable (p : A.Plays d₀ d) [SplitResult]

include p

theorem glitter_top {i} (hi : i ≤ 2) :
    Set.InjOn (L.glitter r E N) (r.top N E i) := by
  intro x hx y hy e
  have hall (l) : r.hear N E l x = r.hear N E l y :=
    L.inj_top N p.toPowers (p.whole P) hi (hear_top r E N hx _) (hear_top r E N hy _)
      (by rw [← L.slice_glitter,← L.slice_glitter,e])
  obtain ⟨x,rfl⟩ := (r.top_iff N E p i x).mp hx
  obtain ⟨y,rfl⟩ := (r.top_iff N E p i y).mp hy
  congr 1
  refine Subtype.ext (PTensor.leftSlice_ext fun l =>
    ((p.recital P).realizes N).injective ?_)
  exact (r.hear_swing N E p _ _ l).symm.trans
    ((hall l).trans (r.hear_swing N E p _ _ l))

lemma glitter_match (v) {x} (hx : x ∈ r.top N E 2)
    (e : L.glitter r E N (r.c₁ N E p.toPowers v) = L.glitter r E N x) :
    r.c₁ N E p.toPowers v = x := by
  obtain ⟨y,rfl⟩ := (r.top_iff N E p _ _).mp hx
  apply (r.detect N E p v y).mp
  refine (r.res_eq_iff ..).mpr (fun l => ?_)
  have t := top_diag N (hear_top r E N hx l)
  refine L.inj_two N p.toPowers ?_ t.1 ?_ t.2 (by rw [← L.slice_glitter,← L.slice_glitter,e])
  · rw [r.hear_c₁]
    exact (H.palette G.Pt P N).diagonal_mark _ _
  · rw [r.hear_c₁]
    exact (H.palette G.Pt P N).homog_mark _ _

/-- cart:stack absolute comparison. -/
theorem glitter_span : Set.InjOn (L.glitter r E N)
    (r.top N E 2 ⊔ (r.c₁ N E p.toPowers).range : Submodule ℂ _) := by
  intro x hx y hy e
  have hz : x-y ∈ (r.top N E 2 ⊔ (r.c₁ N E p.toPowers).range : Submodule ℂ _) :=
    sub_mem hx hy
  obtain ⟨w,hw,_,⟨v,rfl⟩,eq⟩ := Submodule.mem_sup.mp hz
  rw [← sub_eq_zero,← eq,add_eq_zero_iff_neg_eq]
  symm
  apply L.glitter_match r E N p v (neg_mem hw)
  rw [map_neg,eq_neg_iff_add_eq_zero,add_comm,← map_add,eq,map_sub,e,sub_self]

omit p [SplitResult]

lemma glitter_degree :
    (Hyper.H.gr _ _ _).Degree (Hyper.H.gr _ _ _) 0 (L.glitter r E N) :=
  Hyper.H.degree_post _

lemma glitter_diag {x} (hx : ((A.band N).internal r E).Diag x) :
    (L.band.internal r E).Diag (L.glitter r E N x) :=
  ((L.compare N).internal r E).diag hx

end OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Lens
