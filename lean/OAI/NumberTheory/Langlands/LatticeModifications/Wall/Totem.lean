module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RainBeacon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Polaris
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FogLamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Spell
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.PortLaw
import OAI.NumberTheory.Langlands.AG.BranchBasic

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG

variable {R : Roster} {S : Shape R}


namespace Eon.Valid

open Space Shape
variable {a : ℕ} {q : Eon} (h : q.Valid S a)

abbrev totem : h.sign ⟶ S.atlas q.l := pb.snd ..
abbrev totemAct : (S.gd q.l).Action h.totem := S.deliver h.fits h.sign_safe

lemma totem_branch [S.PortLaw] : Branch h.totem := by
  apply PortLaw.lease h.safe (S.withinCores_incl _)
  change Branch (S.coreRaise le_rfl)
  rw [S.coreRaise_refl]
  exact .of_isIso _

lemma totem_point {A : R.Alg} [PerfectRing A R.p] (b : Badge S A) (hb : S.PoleBound b.pole a) :
    ∃ z : h.sign A, b.Seals z :=
  ⟨_, b.seals_stamper hb.lift hb.coreIncl_lift.symm⟩

variable [S.EchoLaw] [MarkerAPI R.p R.k R.n R.E] [LocalMarkerAPI R.p R.k R.n R.E]

abbrev totemD : Detect h.totemAct (R.keystone q.t) :=
  S.fogLamp h.fits h.sign_safe

end Eon.Valid

open Filter _root_.Topology

lemma Roster.high_keystone [R.Valid] {V : Set R.JAll} (hV : V ∈ 𝓝 1) :
    ∀ᶠ q : Eon in Eon.high, ↑(R.keystone q.t) ⊆ V := by
  rw [nhds_pi,Filter.mem_pi'] at hV
  obtain ⟨I,t,h,hsub⟩ := hV
  have e : ∀ᶠ q : Eon in Eon.high, ∀ i, ↑(J.congruence R.p R.k R.n R.σ q.t) ⊆ t i := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨s,_,hs⟩ := (J.hasBasis_congruence R.p R.k R.n R.σ).mem_iff.mp (h i)
    exact (Eon.high_large s).mono fun q hq _ hj => hs (J.congruence_anti hq.1 hj)
  exact e.mono fun q hq _ hj => hsub fun i _ => hq i ((R.mem_keystone _).mp hj i)

theorem rainBeacon [R.Valid] [S.PortLaw] [S.EchoLaw]
    [MarkerAPI R.p R.k R.n R.E] [LocalMarkerAPI R.p R.k R.n R.E] :
    Beacon S := by
  intro b V hV
  obtain ⟨a, ha⟩ := S.exists_poleBound b.pole
  obtain ⟨q,h,k⟩ := ((Eon.high_valid S a).and (Roster.high_keystone hV)).exists
  exact ⟨q.l,_,h.totem,h.totemAct,_,h.totemD,k,h.totem_branch,h.totem_point b ha⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

