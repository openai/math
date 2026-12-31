module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal.LaunchRep
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneBeam
import OAI.NumberTheory.Langlands.LatticeModifications.Narrow

/-!
# Emission via lights

To specialize sections, produce a fraction signal, two lights drawing rolls
which are positive on tails, and match the rolls along the signal.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal
open _root_.CategoryTheory Filter DG Probe

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}
variable {L : Lab ι} {s : Lab.Stencil σ ι}
variable [PricingAPI] [PrismLaw]
variable {D : DGCat.{0}} [Stable D] {p : (ι → ℂ) → Price D.triCat}
variable {M : Metal}
variable {G H : Graph} {S : Signal G H}
variable {X : Roll G (Line ℚ d) M.C.Obj}
  {Y : Roll H (Line ℚ d) M.C.Obj}

-- Composites of reps with the lights then positive film tests
set_option backward.isDefEq.lazyProjDelta false

section
variable {t : H.Rep D.Obj} {k : Light D M d} {b : ℝ}

/-- Construct an assignment through the signal, matching the source in light.
The legs in this match are given by the yoke, on the **whole common domain**.
(One applies `Clean.agree` or `Clean.unique` to get an actual iso on the probe.) -/
theorem assign (hs : S.Full) (m : M.Good) (cover : s.Covers L)
    (hX : (M.portrait d).Positive X)
    (hY : (M.portrait d).Positive Y)
    (hk : Light.Shines k L s p b) (β : Y.Frame (t.post (k.h ⋙ (M.portrait d).view)))
    (y : S.Yoke X Y) :
    ∃ (q : G.Rep D.Obj) (c : S.Carry q t)
      (α : (S.overlap X Y).Frame (q.post (k.h ⋙ (M.portrait d).view))),
      ∀ i v h, ((α.vertex i).iso v h).hom =
        ((k.h ⋙ (M.portrait d).view).map (c.iso i).hom).app v ≫ (y.leg β i v h).hom := by
  have lit (i) : k.Lit (t.obj i) :=
    (PrismLaw.clean d m).lit hY (β.vertex i)
  exact launch_rep y β hs (probeHigh d)
    (fun i => (hX.live i).and (hY.live _))
    (fun i l _ _ h => hk.detect m cover (lit i) (lit l) h)
    (fun i _ h => hk.iso m cover (lit i) (lit i) _ h)

omit [PricingAPI] [PrismLaw] [Fintype σ] in
theorem positive (S : Signal G H) (hX : (M.portrait d).Positive X)
    (hY : (M.portrait d).Positive Y) :
    (M.portrait d).Positive (S.overlap X Y) :=
  ⟨fun i => (hX.live i).and (hY.live _),fun h => hX.ok h.1⟩

end

/-- Transfer along a signal. Beams at the section category itself suffice. -/
theorem launch [SealLaw] {A : Scene L} {m : Seal.Mode} {r b : ℝ}
    {S : Signal A.seed H} {X : Roll A.seed (Line ℚ d) M.C.Obj} {t : H.Rep D.Obj}
    (hs : S.Full) (good : M.Good) (cover : s.Covers L)
    (hX : (M.portrait d).Positive X)
    (hY : (M.portrait d).Positive Y)
    (ready : A.Ready)
    (src : ProbeBeam L s X (A.sec m).P.price (A.gen m) (r * b))
    (cp : ∀ ⦃z⦄, z ∈ L.tube → m.Complete (p z))
    (tgt : ProbeBeam L s Y p t b)
    (y : S.Yoke X Y) :
    ∃ F : (A.sec m).C ⟶ D,
      A.Runs m p r F ∧ Nonempty (S.Carry ((A.gen m).post F.h) t) := by
  obtain ⟨j,hj,⟨e⟩⟩ := src
  obtain ⟨k,hk,⟨β⟩⟩ := tgt
  obtain ⟨q,c,α,-⟩ := assign hs good cover hX hY hk β y
  have cmp : Nonempty ((A.gen m).post j.h ≅ q.post k.h) :=
    (PrismLaw.clean d good).unique (positive S hX hY)
      ⟨e.restrict (X.matchTrim _)⟩ ⟨α⟩
  -- Choose preimages as in `Scene.match_beam`.
  classical
  have h (z : ι → ℂ) : ∃ v, z ∈ L.tube →
      v ∈ (Lab.orthant σ).tube ∧ s.route v = z := by
    by_cases hz : z ∈ L.tube
    · obtain ⟨v,hv⟩ := cover hz
      exact ⟨v,fun _ => hv⟩
    · exact ⟨0,fun h => (hz h).elim⟩
  choose v hv using h
  let p' := fun z => M.tariff good d (v z)
  have jAt : A.At m p' (q.post k.h) (r * b) j := by
    refine ⟨cmp,?_⟩
    intro z hz
    obtain ⟨a,t⟩ := hv z hz
    have w := (hj a (t.symm ▸ hz)).shows good
    rw [t] at w
    exact w
  have kRuns : ∀ ⦃z⦄, z ∈ L.tube → k.Shows (p z) (p' z) b := by
    intro z hz
    obtain ⟨a,t⟩ := hv z hz
    have w := (hk a (t.symm ▸ hz)).shows good
    rw [t] at w
    exact w
  obtain ⟨lift,-⟩ := ready.lift cp
    (fun z _ => m.complete (Probe.complete d ⟨_,good.complete⟩ (v z))) kRuns jAt
  exact ⟨_,lift.runs,⟨c.left lift.gen.some⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal
