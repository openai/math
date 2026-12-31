module

public import OAI.NumberTheory.Langlands.LatticeModifications.Feeds
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryPoints

/-! # Lifting from probe beams to section arrows -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

open Lab DG Probe _root_.CategoryTheory

variable {ι κ σ : Type} {L : Lab ι} {K : Lab κ}
  [Fintype σ] {d : σ → ℕ} {s : Stencil σ ι} {t : Stencil σ κ}
  {M : Metal} {r x y : ℝ}
  {A : Scene L} {m : Seal.Mode} {D : DGCat.{0}} [Stable D]

namespace Scene.Ready

variable [SealLaw] [PricingAPI] [PrismLaw]
  {q : (ι → ℂ) → Price D.triCat} {g : A.seed.Rep D.Obj}
  (a : A.Ready)
  (hq : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (q z))
  (c : s.Covers L)
  (e : M.Good)
include a hq c e

theorem lift_light {R : Roll A.seed (Line ℚ d) M.C.Obj}
    (u : (M.portrait d).Positive R)
    {j} (v : Light.Shines j L s (A.sec m).P.price (r*y))
    (w : Light.Draws j R (A.gen m))
    {k} (v' : Light.Shines k L s q y)
    (w' : Light.Draws k R g) :
    A.At m q g r (A.go m q g) ∧ A.go m q g ≫ k = j := by
  classical
  have h (z : ι → ℂ) :
      ∃ t, z ∈ L.tube → t ∈ (Lab.orthant σ).tube ∧ s.route t = z := by
    by_cases hz : z ∈ L.tube
    · obtain ⟨t,a,b⟩ := c hz
      exact ⟨t,fun _ => ⟨a,b⟩⟩
    · exact ⟨0, fun he => (hz he).elim⟩
  choose t ht using h
  refine a.lift hq (q := fun z => M.tariff e d (t z)) (s := y) ?_ ?_
    ⟨(PrismLaw.clean d e).unique u w w', ?_⟩
  · intro z _
    exact m.complete (Probe.complete d ⟨M.price,e.complete⟩ (t z))
  · intro z hz
    obtain ⟨a,b⟩ := ht z hz
    have i := (v' a (b.symm ▸ hz)).shows e
    rw [b] at i
    exact i
  · intro z hz
    obtain ⟨a,b⟩ := ht z hz
    have i := (v a (b.symm ▸ hz)).shows e
    rw [b] at i
    exact i

theorem lift_beam {R : Roll A.seed (Line ℚ d) M.C.Obj}
    (u : (M.portrait d).Positive R) (p : 0 < y)
    (v : ProbeBeam L s R (A.sec m).P.price (A.gen m) x)
    (w : ProbeBeam L s R q g y) :
    A.At m q g (x/y) (A.go m q g) := by
  obtain ⟨j,v,v'⟩ := v
  obtain ⟨k,w,w'⟩ := w
  exact (a.lift_light hq c e u ((div_mul_cancel₀ x p.ne').symm ▸ v) v' w w').1

end Scene.Ready

variable {V : Venue K} {p : Route ι κ} {H : Heart} {b b' : ℕ}

theorem Light.Softly.shines_new {j : Light V.C M d}
    (h : Light.Softly V j t r) (v : V.P.Bench b)
    (e : V.P.Admits L p) (u : ∀ w, t.route w = p (s.route w)) :
    Light.Shines j L s (V.newPrice p) r := by
  intro w hw hz
  have f := h ((Stencil.soft hw hz).map e.safe u)
  rw [u] at f
  refine Light.Pays.glows ?_ v (e.spec hz).mem
  refine ⟨f.pos,fun m X => ?_⟩
  rw [← (e.spec hz).fare]
  exact f.fare m X

omit [Fintype σ] in
theorem Roll.High.positive {G : Graph} {R : Roll G (Line ℚ d) H.C}
    (h : R.High) (Y : Mint H) :
    (Y.metal.portrait d).Positive (R.post Y.up) :=
  ⟨h, fun {i t} _ => (Y.lift (R.obj i t)).2⟩

namespace Scene.Ready

variable [SealLaw] [PricingAPI] [PrismLaw]
    {R : Roll A.seed (Line ℚ d) H.C}
    (a : A.Ready) (ab : (A.sec m).P.Bench b)
    (c : s.Covers L) (u : R.High)
    (h : (A.sec m).Feeds (A.gen m) s R x)
include a ab c u h

/-- Feed to any through beam using any good mint. -/
theorem lift_fed {q : (ι → ℂ) → Price D.triCat} {g : A.seed.Rep D.Obj}
    (hq : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (q z))
    {Y : Mint H} (e : Y.Good 1)
    (p : 0 < y)
    (w : ProbeBeam L s (R.post Y.up) q g y) :
    A.At m q g (x/y) (A.go m q g) :=
  a.lift_beam hq c e.metal (u.positive Y) p (h.beam ab e) w

variable [Finite ι] (v : V.P.Bench b') (k : V.Seated m)
    (e : V.P.Admits L p) {g : A.seed.Rep V.C.Obj}
include v k e

theorem points_fed {Y : Mint H} (i : Y.Good 1)
    (p0 : 0 < y)
    (w : ProbeBeam L s (R.post Y.up) (V.newPrice p) g y) :
    A.Points m V p g (x/y) (A.enter m V p g) :=
  Points.of_new ab v e (a.lift_fed ab c u h (fun _ hz => k (e.spec hz).mem) i p0 w)

theorem points_feeds [MintLaw]
    (j : ∀ w, t.route w = p (s.route w))
    (f : V.Feeds g t R y) :
    A.Points m V p g (x/y) (A.enter m V p g) := by
  have y := H.master.toGood
  obtain ⟨_,w,i⟩ := f.feeds_one y
  exact a.points_fed ab c u h v k e y f.pos ⟨_, w.shines_new v e j, i⟩

end Scene.Ready
end OAI.NumberTheory.Langlands.LatticeModifications
