module

public import OAI.NumberTheory.Langlands.LatticeModifications.SceneLight
public import OAI.NumberTheory.Langlands.LatticeModifications.At
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-! # Comparing via a beam of probe lights -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Filter DG Probe

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}
  {C D : DGCat.{0}} [Stable C] [Stable D]
  {G : Graph} {M N : Metal}

/-- Existence of a light reading the stated generators on a board.
The stencil is fixed, but no cover hypothesis here. -/
def ProbeBeam (L : Lab ι) (s : Lab.Stencil σ ι)
    (R : Roll G (Line ℚ d) M.C.Obj)
    (p : (ι → ℂ) → Price C.triCat) (g : G.Rep C.Obj) (a : ℝ) : Prop :=
  ∃ j : Light C M d, Light.Shines j L s p a ∧ Light.Draws j R g

namespace ProbeBeam

variable {L : Lab ι} {s : Lab.Stencil σ ι} {R R' : Roll G (Line ℚ d) M.C.Obj}
  {p : (ι → ℂ) → Price C.triCat} {g : G.Rep C.Obj} {a b : ℝ}

theorem post [ComparisonAPI] (h : ProbeBeam L s R p g a) (m : M.Good)
    {F : M.C ⟶ N.C} (f : F.Shows M.price N.price b) :
    ProbeBeam L s (R.post F.h) p g (a * b) := by
  obtain ⟨_,v,w⟩ := h
  exact ⟨_,v.post m f, Light.draws_post w F⟩

theorem restrict (h : ProbeBeam L s R p g a) (r : R.Match R') :
    ProbeBeam L s R' p g a := by
  obtain ⟨_,v,w⟩ := h
  exact ⟨_,v,⟨w.some.restrict r⟩⟩

theorem pre (h : ProbeBeam L s R p g a) {G' : Graph} (f : Graph.Map G' G) :
    ProbeBeam L s (R.pre f) p (g.pre f) a := by
  obtain ⟨_,v,w⟩ := h
  exact ⟨_,v,⟨w.some.pre f⟩⟩

theorem comp {q : (ι → ℂ) → Price D.triCat} {x : G.Rep D.Obj}
    (h : ProbeBeam L s R p g a)
    {F : D ⟶ C} (f : ∀ ⦃z⦄, z ∈ L.tube → F.Shows (q z) (p z) b)
    (e : Nonempty (x.post F.h ≅ g)) :
    ProbeBeam L s R q x (b * a) := by
  obtain ⟨_,v,w⟩ := h
  exact ⟨_,v.comp f, Light.draws_comp w e⟩

end ProbeBeam

namespace Scene

variable {L : Lab ι} {s : Lab.Stencil σ ι} {A : Scene L}
  {p : (ι → ℂ) → Price D.triCat} {g : A.seed.Rep D.Obj} {a r : ℝ}
  [PricingAPI] [PrismLaw]

theorem match_beam (c : s.Covers L) (mode : Seal.Mode)
    (m : M.Good) {R : Roll A.seed (Line ℚ d) M.C.Obj}
    (u : (M.portrait d).Positive R)
    (x : ProbeBeam L s R A.house.P.price A.eval (r * a))
    (y : ProbeBeam L s R p g a) :
    A.Match mode p g r := by
  classical
  obtain ⟨j,v,w⟩ := x
  obtain ⟨k,v',w'⟩ := y
  have h (z : ι → ℂ) :
      ∃ t, z ∈ L.tube → t ∈ (Lab.orthant σ).tube ∧ s.route t = z := by
    by_cases hz : z ∈ L.tube
    · obtain ⟨t,a,b⟩ := c hz
      exact ⟨t,fun _ => ⟨a,b⟩⟩
    · exact ⟨0, fun he => (hz he).elim⟩
  choose t ht using h
  refine ⟨_, inferInstance, fun z => M.tariff m d (t z), j,k,a,
    ?_, (PrismLaw.clean d m).unique u w w', ?_, ?_⟩
  · intro z _
    have e := Probe.complete d ⟨M.price,m.complete⟩ (t z)
    exact ⟨fun _ => e.direct, fun _ => e.inverse⟩
  · intro z hz
    obtain ⟨a,b⟩ := ht z hz
    have e := (v a (b.symm ▸ hz)).shows m
    rw [b] at e
    exact e
  · intro z hz
    obtain ⟨a,b⟩ := ht z hz
    have e := (v' a (b.symm ▸ hz)).shows m
    rw [b] at e
    exact e

variable [ComparisonAPI]

theorem match_mint (c : s.Covers L) (mode : Seal.Mode)
    {H : Heart} {X Y : Mint H}
    (x : X.Master) (y : Y.Good (r * a))
    (R : Roll A.seed (Line ℚ d) H.C)
    (hr : ∀ i, ∀ᶠ t in probeHigh d, R.live i t)
    (v : ProbeBeam L s (R.post X.up) A.house.P.price A.eval 1)
    (w : ProbeBeam L s (R.post Y.up) p g a) :
    A.Match mode p g r := by
  obtain ⟨N,n,f,h,hf,hh,⟨e⟩⟩ := x.common y
  have t := v.post x.metal hf
  have u := w.post y.metal hh
  rw [one_mul] at t
  rw [mul_one] at u
  refine match_beam c mode n ?_ t (u.restrict (R.matchPost e.symm))
  refine ⟨hr,fun {i t} _ => ?_⟩
  let a := X.lift (R.obj i t)
  change N.ok (f.obj a.1)
  exact ⟨hf.high a.2.1, hf.low a.2.2⟩

end Scene
end OAI.NumberTheory.Langlands.LatticeModifications
