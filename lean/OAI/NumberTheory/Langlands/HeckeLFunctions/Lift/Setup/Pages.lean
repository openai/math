module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Germs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Functions

/-!
# Sheaf property of the meromorphic ring

Paper 3 §25. Compatibility on a finite covering is compatibility
on a common tail after a common deletion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open CategoryTheory FundamentalCurve Sites Forms Filter Topology

variable {k : Type} [Field k] {D : Display k} {P : Type}
  (U : Setup D P) [AddCommGroup P] [Module ℝ P] [Lattice P] [U.Good]


variable {U} {X : D.Test} {s : U.ord.S}

/-- Upgrade one comparison at sufficiently large deletions. -/
lemma reel_eventually {x y} (e : U.reel X s x = U.reel X s y) :
    ∀ᶠ t in atTop, ∀ h : s ≤ t,
      thread (U.ord.res h X) x =ᶠ[atTop] thread (U.ord.res h X) y := by
  obtain ⟨u,a,_,e⟩ := (reel_eq ..).mp e
  filter_upwards [eventually_ge_atTop u] with t b h
  rw [← U.ord.res_res a b, thread_comp, thread_comp]
  exact e.mono fun _ e => congrArg (U.ord.res b X) e

/-- Choose a common deletion for finitely many sections. -/
lemma reels {I : Type} [Finite I] {Y : I → D.Test} (x : ∀ i, U.N (Y i)) :
    ∃ s, ∃ y : ∀ i, U.WireSeq (Y i) s, ∀ i, U.reel (Y i) s (y i) = x i := by
  choose t z e using fun i => via_reel (x i)
  obtain ⟨s,h⟩ := Set.finite_range t |>.bddAbove
  exact ⟨s, _, fun i => (reel_res (h (Set.mem_range_self i)) _).trans (e i)⟩


lemma reel_test {I : Type} [Finite I] {Y : I → D.Test}
    {x y : ∀ i, U.WireSeq (Y i) s}
    (e : ∀ i, U.reel (Y i) s (x i) = U.reel (Y i) s (y i)) :
    ∃ t, ∃ h : s ≤ t, ∀ᶠ n in atTop, ∀ i,
      thread (U.ord.res h _) (x i) n = thread (U.ord.res h _) (y i) n := by
  obtain ⟨t,h,a⟩ := ((eventually_ge_atTop s).and
    (eventually_all.mpr (fun i => reel_eventually (e i)))).exists
  exact ⟨t,h,eventually_all.mpr (fun i => a i h)⟩

variable [IsSite D]

lemma np_ext (c : BasicCover X) {x y : U.N X}
    (h : ∀ i, U.np (c.f i) x = U.np (c.f i) y) : x = y := by
  obtain ⟨s,a,b,rfl,rfl⟩ := reel_two x y
  simp only [np_reel] at h
  obtain ⟨t,h',e⟩ := reel_test h
  refine (reel_eq ..).mpr ⟨t,h',h', ?_⟩
  filter_upwards [e] with n en
  refine c.covering.ext (U.ord.patch t).isSheaf_reg fun i => ?_
  specialize en i
  rw [← thread_comp, ← thread_comp, U.ord.pull_res] at en
  exact en


lemma page_matching (c : BasicCover X) (x : ∀ i, U.N (c.Y i))
    (hx : Matching U.pages c.f x) :
    ∃ t, ∃ y : ∀ i, U.WireSeq (c.Y i) t,
      (∀ i, U.reel _ t (y i) = x i) ∧
      ∀ᶠ n in atTop, Matching (U.ord.patch t).reg c.f (fun i => y i n) := by
  obtain ⟨s,y,ey⟩ := reels x
  choose Q a b _ sq _ using fun p : c.ι × c.ι => (c.vflat p.2).exists_square (c.f p.1)
  have hh p : U.np (a p) (U.reel _ s (y p.1)) = U.np (b p) (U.reel _ s (y p.2)) := by
    rw [ey,ey]
    exact hx _ _ _ _ _ (sq p).w
  simp only [np_reel] at hh
  obtain ⟨t,h,e⟩ := reel_test hh
  refine ⟨t,_,fun i => (reel_res h _).trans (ey i), ?_⟩
  filter_upwards [e] with n en
  refine .of_squares fun i j => ⟨_,_,_,sq (i,j), ?_⟩
  specialize en (i,j)
  rw [← thread_comp, ← thread_comp, U.ord.pull_res, U.ord.pull_res] at en
  exact en


variable (U)

/-- Meromorphic sequences form a sheaf. -/
lemma pages_isSheaf : Presheaf.IsSheaf D.J U.pages := by
  rw [isSheaf_iff_basic]
  intro X c x hx
  obtain ⟨s,y,e,m⟩ := page_matching c x hx
  have g : ∀ᶠ n in atTop, ∃ z : U.ord.O s X, ∀ i, U.ord.pull s (c.f i) z = y i n :=
    m.mono fun _ hh => (c.covering.glues (U.ord.patch s).isSheaf_reg _ hh).exists
  obtain ⟨N,g⟩ := eventually_atTop.mp g
  choose! z ez using g
  have r (i) : U.np (c.f i) (U.reel X s z) = x i := by
    rw [np_reel]
    refine Eq.trans (reel_tail ?_) (e i)
    exact (eventually_ge_atTop N).mono fun n hn => ez n hn i
  exact ⟨_, r, fun _ h => np_ext c (fun i => (h i).trans (r i).symm)⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

