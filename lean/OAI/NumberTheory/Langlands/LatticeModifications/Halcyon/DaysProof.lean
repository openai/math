module

public import OAI.NumberTheory.Langlands.LatticeModifications.Halcyon.Shift.Days
public import OAI.NumberTheory.Langlands.LatticeModifications.Halcyon.Lift
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Density
import OAI.NumberTheory.Langlands.LatticeModifications.Certify
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Conditional proof of `Shift`: upgrade day-entry equivalence to full mode
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Halcyon

open _root_.CategoryTheory DG Price

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open Lab Seal.Mode

/-! ## Thrift transfer -/

section

open Pair Lab _root_.Filter

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
   {A : L.Venue} {B : M.Venue}
   {p : Route ι κ}
   {f : A.C ⟶ B.C}
   {d e n : ℕ}
   {ψ : B.C.triCat → ℝ}

/-- Transfer thrift along a passport at rate one, at an entry iso.
Suffices to budget the new mass on a translated ray (even at the boundary). -/
theorem transit [Price.InitialAPI] [IsIso f]
    (a : A.P.Bench d) (b : B.P.Bench e)
    (pass : A.Passport B p 1 f)
    (i : ∀ {X Y}, (X ≅ Y) → ψ X = ψ Y)
    (th : Thrift A.P n (ψ ∘ f.obj)) :
    Thrift B.P n ψ := by
  obtain ⟨z,hz⟩ := Scene.tube_nonempty L
  obtain ⟨C,hC,budget⟩ := th {z} isCompact_singleton (Set.singleton_subset_iff.mpr hz)
  let line (s : ℝ) := s • p 0 + p.lin z
  have cont : Continuous line := by unfold line; fun_prop
  apply thrift_of_dyadic_fare b
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).image cont) hC
  refine Eventually.of_forall fun k => ?_
  let t : ℝ := 2^k
  have one : 1 ≤ t := one_le_pow₀ (by norm_num)
  have tp : 0 < t := zero_lt_one.trans_le one
  have ok : t • z ∈ L.tube := by
    rw [mem_tube, map_smul]
    exact (mem_tube.mp hz).smul tp
  refine ⟨line t⁻¹, ⟨_, ⟨inv_nonneg.mpr tp.le, inv_le_one_of_one_le₀ one⟩, rfl⟩, ?_⟩

  have eq : (2 ^ k : ℝ) • line t⁻¹ = p (t • z) := by
    change t • (t⁻¹ • p 0 + p.lin z) = _
    rw [smul_add, smul_inv_smul₀ tp.ne']
    have map : p.lin (t • z) = t • p.lin z := (p.lin.restrictScalars ℝ).map_smul _ _
    simpa only [map, zero_add] using (p.move 0 (t • z)).symm
  rw [eq]
  refine ⟨pass.safe.maps_closed (L.tube_subset_ctube ok), fun Y => ?_⟩
  let X := (inv f).obj Y
  let j : f.obj X ≅ Y := f.hCounit.app Y
  rw [← i j, ← B.P.fare_iso _ j, (pass.open_quotes ok).mass X, a.fare_eq ok, Price.fare_m,
    one_mul]
  exact budget z rfl t one X

end

/-! ## Iso across two scenes -/

section

variable {ι κ : Type} {L : Lab ι} {M : Lab κ} {p : Route ι κ}
    {A : Scene L} {B : Scene M}
    [SealLaw]

private theorem nesting [BUP.Law] (a : A.Ready) (v : (A.sec full).Staffed) :
    Nest A direct := by
  have j : A.Joined full := fun _ _ => v.bench.linked
  obtain ⟨z,hz⟩ := Scene.tube_nonempty L
  refine ⟨z,hz,(a.density j hz (le_full direct)).mono ?_⟩
  rintro _ ⟨X,rfl⟩
  exact ⟨X,⟨Iso.refl _⟩⟩

/-- Two ready scenes; entry from A to B, on generators given by a map of seeds,
with passport along a route, admitting (prices redeeming in B).
Entry at direct mode is known to be iso (once we have admission there).
Then it's also iso at full mode. -/
private theorem upgrade [BUP.Law] [Price.Deformation]
    {g : DG.Graph.Map A.seed B.seed}
    {n : (A.sec full).C ⟶ (B.sec full).C}
    (a : A.Ready) (b : B.Ready)
    (v : ∀ c, (A.sec c).Staffed) (w : ∀ c, (B.sec c).Staffed)
    (ok : (B.sec full).P.Admits L p)
    (eBottom : A.Points full (B.sec full) p ((B.gen full).pre g) 1 n)
    (low : (B.sec direct).P.Admits L p →
      ∃ e, A.Points direct (B.sec direct) p ((B.gen direct).pre g) 1 e ∧ IsIso e) :
    IsIso n := by
  have nest := nesting a (v full)
  have src := (v full).bench
  have dst := (w full).bench
  have le := le_full direct
  have weather : Weather n := by
    intro z hz
    obtain ⟨y,hy⟩ := ok.exists_redeems hz
    exact ⟨y,hy.mem,1,eBottom.toPassport.shows src dst hz hy⟩

  -- Admission pulls back along vertical growth.
  have := (w direct).finite
  have vertical :
      (B.sec direct).Passport (B.sec full) (.id κ) 1 (B.grow direct full) :=
    Venue.Passport.of_shows (w direct).bench dst (Route.enters_id _)
      fun _ hz => (b.grow le).shows hz
  obtain ⟨e,eTop,iso⟩ := low (ok.pull fun _ hz => vertical.quotes hz)

  refine Halcyon.up a b dst.cont nest weather ?_ iso

  -- The square commutes by uniqueness.
  have sw := eBottom.at_new src dst ok
  have ne := (eTop.post vertical).of_iso (Graph.Rep.isoPre (b.grow le).gen.some g)
  exact a.unique
    (fun _ _ => (b.complete full ((B.sec full).P.redeem_mem _)).mono le)
    (a.restrict le sw) (ne.at_new (v direct).bench dst ok)

end

/-! ## Application to day-entry -/

open Supply Emission

variable [DayLaw] [DayPlusLaw] [BookLaw] [SealLaw] [BUP.Law] [Price.Deformation]

private theorem entry
    [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ}
    {d : Deck U} {m : T.Records} {F G : Face}
    (h : x.Age U p s d F m) (k : x.Age U p s d G m)
    (sub : F ⊆ G) (slots : F.slots = G.slots)
    {c : Seal.Mode} (up : c.up) (a : (x.stage U).Admits c F G m) :
    IsIso (x.next U c F m G m) := by
  cases c with
  | finite => exact up.elim
  | direct => exact h.enter_iso k sub slots a
  | full =>
    have n : (x.stage U).Admission full F m G m 1 :=
      ⟨h.sale _ k (.self m sub slots), a⟩

    refine upgrade n.source.ready n.target.ready
      (fun _ => (h.lights _).staffed) (fun _ => (k.lights _).staffed)
      a ⟨n.points.toPassport,n.gen⟩ ?_

    intro ok
    have e : (x.stage U).Admission direct F m G m 1 :=
      ⟨h.sale _ k (.self m sub slots), ok⟩
    exact ⟨_,⟨e.points.toPassport,e.gen⟩,h.enter_iso k sub slots ok⟩

theorem across [Price.InitialAPI] : Shift where
  iso := entry
  thrift h k sub slots _ up a _ _ i t := by
    have n : (Years.stage _ _).Admission _ _ _ _ _ 1 :=
      ⟨h.sale _ k (.self _ sub slots), a⟩
    have := entry h k sub slots up a
    exact transit n.source.staffed.bench n.target.staffed.bench n.points.toPassport i t

end OAI.NumberTheory.Langlands.LatticeModifications.Halcyon
