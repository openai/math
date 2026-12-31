module

import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Theatre
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Voiced

/-!
# From performance to audition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open CategoryTheory Sites Forms Global Via Songbook Shape Filter Topology

variable {k : Type} [Field k] [Points k]
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

variable {C : Canvas k}

namespace Theatre

open Hall.Music

variable {U : C.Scorebook} {T : Theatre U} {b : C.Baton}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : T.hall.Music H} {i j : Shape}

variable (s : M.Performance b)




abbrev costar (ρ : C.Role j ι) : C.Co ⟨j⟩ ι := Voiced.frame ρ

theorem sweep_unitary (T : Theatre U) (ac : T.hall.Active)
    (ρ : C.Role j ι) (f : C.Arrow i j) p :
    sweep U b.phases (costar ρ) f p = T.hall.showAt b ρ f p := by
  rw [T.sweep_eq ac]; rfl

variable {S : Cof} (ρ : C.Role (right S) ι)

local notation "σ" => costar ρ
local notation "q" => lower U b.phases.card σ
local notation "takeR" => seeds U b.phases σ

theorem inv_iff (T : Theatre U) (ac : T.hall.Active) y :
    Invariant T.row (rowGauge b ρ) y ↔ ∃ x, takeR x = y := by
  have e r : sweep U b.phases σ _ (C.now r) y =
      mv₂ (stepAct _) ((rowGauge b ρ) r).val (cols (T.row r).good.omap y) := by
    rw [T.sweep_eq ac]
    have ee : T.jump _ (C.now r) = (T.row r).toTransfer := ac.now r
    -- expose dependent proof
    change warp (T.jump _ (C.now r)).good _ _ = _
    rw [ee]; rfl
  constructor
  · exact fun h => seeds_lift _ _ _ _ (fun r => (e r).trans (h r)) (fun _ => Or.inl rfl)
  · rintro ⟨x,rfl⟩ r
    exact (e r).symm.trans (sweep_now ..)

variable [Recovery] {p : C.Plan (C.lane S)} (r : Ramp p)

abbrev guest (s : M.Performance b) :
    Sections U b.phases.card (low σ) ≃ₗ[ℂ] M.target ρ :=
  entry s (i := mid S) trivial (low σ)

theorem identifies {x : M.target ρ} {y}
    (k : Represents (T.X (right S)) ((s.theta ρ r).adjoint x) (takeR y)) :
    guest ρ s (q y) = x := by
  have e : seeds U b.phases (low σ) (q y) = T.hall.showAt b ρ _ p (takeR y) := by
    exact (sweep_seeds U b.phases σ (C.lane S) p (liftEcho σ) y).trans
      (DFunLike.congr_fun (T.sweep_unitary s.active ρ _ p) _)
  refine Subtype.ext (PiLp.ext (fun l => s.note_injective
    (solfege s (i := mid S) trivial (low σ) (q y) l) ?_))
  rw [e]
  exact s.lane_represents ρ r k l

theorem represents y :
    Represents (T.X (right S)) ((s.theta ρ r).adjoint (guest ρ s (q y))) (takeR y) := by
  have v := (T.inv_iff ρ s.active _).mpr ⟨y,rfl⟩
  obtain ⟨x,h⟩ := ((s.recovery ρ r).lift v).exists
  rw [identifies s ρ r h]
  exact h

include s r
theorem balanced_role [HaveOmega k] : Balanced U b.phases.card σ := by
  refine ⟨⟨fun y z e => ?_,fun z => ?_⟩,fun y h => ?_⟩
  · have a := represents s ρ r y
    rw [e] at a
    apply seeds_injective U b.phases σ
    exact PiLp.ext fun l => (a l).choose_spec.symm.trans (represents s ρ r z l).choose_spec
  · obtain ⟨x,h⟩ := (s.recovery ρ r).log (guest ρ s z)
    obtain ⟨y,rfl⟩ := (T.inv_iff ρ s.active _).mp ((s.recovery ρ r).saves h)
    exact ⟨y,(guest ρ s).injective (identifies s ρ r h)⟩
  · exact (seeds_small U b.phases σ y).mpr
      (((s.recovery ρ r).small (fun n => represents s ρ r (y n))).mp
        (tendsto_subtype_rng.mpr
          ((entry_small s (i := mid S) trivial (low σ) _).mp h)))

omit r
variable [HaveOmega k]

theorem balanced_stage (w : C.Co ⟨right S⟩ ι) : Balanced U b.phases.card w := by
  have : CompactSpace (C.Band (right S)) :=
    inferInstanceAs (CompactSpace (C.GroupAt S))
  obtain ⟨n,v,_,_,a,c,e⟩ := Voiced.calibrateAux w
    (FRep.IsContinuous.unitary (Voiced.cont _ (Units.continuous_val.comp w.continuous)))
  obtain ⟨_,r⟩ := C.ramp_exists S
  exact (balanced_role s v r).retract a c e

theorem balanced {l : Timed} (w : C.Co l ι) : Balanced U b.phases.card w := by
  obtain ⟨(_|_|_)⟩ := l
  · exact .bare trivial
  · exact .bare trivial
  · exact balanced_stage s w

/-- Comparison on the whole span. -/
def concert (s : M.Performance b) :
    Audition U b.phases.card M.pull :=
  (rehearsal s).audition (fun w => balanced s w)

theorem concert_bare (hi : Bare i) (w : C.Co ⟨i⟩ ι) x :
    (concert s).forms w x = entry s hi w x :=
  (rehearsal s).audition_bare (fun v => balanced s v) hi w x

theorem concert_note (hi : Bare i) (w : C.Co ⟨i⟩ ι) x l :
    M.Note hi (((concert s).forms w x).val l) (seeds U b.phases w x l) := by
  rw [concert_bare s hi]; exact solfege ..

end Theatre
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
