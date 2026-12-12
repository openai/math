module

public import OAI.NumberTheory.Transcendence.GeometricPeriods.GroupDrop.Drop
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.PointSheets
import OAI.NumberTheory.Transcendence.GeometricPeriods.GermGeometry.GermClosure
import OAI.NumberTheory.Transcendence.Geo.An.SolDense
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.LiftDegree

/-!
# Marks on the fine disk

Uses/adapts project throughout. Especially:
* Portal and ReturnBounds to lift: here `etched_iff_etale`, `exists_portal`
  with `colored`. As in Cord studying propagation through a Port;
  here need to hit prescribed dense sets rather than
  algebraic density. Compare the *Arithmetic estimates* open-sheet
  backing (here working directly in markings and using preexisting
  portal result upstairs).
* density: e.g. `dense_loc_injective`, `Air.dense`;
  here also the dense-base-sol result (Density over qbar).
  Compare Land and Disjoint.
* Calendar: as in GermGeometry.Skytrail `meet`, here also with
  `Steady.desk` for locations algebraic. See also
  PeriodBounds.ReturnBounds.PacketCount (algebraic range), PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths (density),
  HeaveProof (moving to algebraic point);
  and MarkedSystems.Desk for tensor domain.
-/

namespace OAI.NumberTheory.Transcendence.GeometricPeriods.GroupDrop

open PeriodBounds.MarkedSystems PeriodLift
open Filter _root_.Topology

variable {W : Hall} (D : Track W)

-- One of the two densities.
public lemma alg : Dense {z : W.Mark | ∀ a, W.loc z a ∈ qbar} := by
  let := GermGeometry.GermClosure.alg W
  have op : IsOpenMap (@GermGeometry.GermClosure.light W) :=
    (GermGeometry.GermClosure.points W).isOpenMap.comp W.covering.isOpenMap
  let := W.geometric qbar
  have : IsDomain (GermGeometry.GermClosure.Bar W) :=
    (Algebra.TensorProduct.comm W.E qbar W.A).injective.isDomain _
  refine ((Sol.dense_base_sol _).preimage op).mono ?_
  rintro z ⟨y,hy⟩ a
  have h := GermGeometry.GermClosure.light_tmul z 1 a
  rw [hy, show ((1 : qbar) : ℂ) = 1 from rfl, one_mul] at h
  rw [← h]
  exact (y _).property

private lemma pebble (t : ℕ) (B : Set (D.Z t).Mark) (d : Dense B) :
    ∃ z : (D.Z t).Mark, (D.pass t).lift z ∈ D.S t ∧ z ∈ B := by
  let s := D.fine t
  let b : D.σ → (D.Z t).A := (D.c t).b ∘ D.idx
  let z := s.mark s.center
  have center : s.center ∈ s.disk := Metric.mem_ball_self s.pos
  have nbhd : s.disk ∈ 𝓝 s.center := Metric.isOpen_ball.mem_nhds center
  have read {u} (hu : u ∈ s.disk) : view b (s.mark u) = u :=
    (D.c t).fine_on u hu
  have et : Etched b := (etched_iff_etale b).mpr (D.c t).base.2.colored.1
  obtain ⟨p,h,r⟩ := et.exists_portal z
  have move : Tendsto (view b) (𝓝 z) (𝓝 s.center) := by
    have : view b z = s.center := read center
    exact this ▸ (continuous_view b).tendsto z
  have rt : ∀ᶠ y in 𝓝 z, p (view b y) = y := r ▸ h.target
  obtain ⟨y, hy, ok, e, e'⟩ := ((mem_closure_iff_frequently.mp (d z)).and_eventually
    ((move.eventually (eventually_mem_set.mpr nbhd)).and
      (rt.and (move.eventually ((s.continuous.continuousAt nbhd).eventually rt))))).exists
  rw [read ok, e] at e'
  exact ⟨y, ⟨view b y, ok, congrArg _ e'.symm⟩, hy⟩

public lemma generic [Air] (t : ℕ) :
    ∃ z : (D.Z t).Mark, (D.pass t).lift z ∈ D.S t ∧ Generic z :=
  pebble D t _ (Air.dense _)

public lemma algebraic [PeriodBounds.MarkedSystems.Calendar] [Tin] (s : PeriodBounds.ArithmeticOrbits.Steady) (t : ℕ) :
    ∃ (J : Hall) (g : Course J W), g.here.lift J.zero ∈ D.S t ∧
      Function.Surjective g.ψ ∧ Function.Surjective (algebraMap J.E J.A) ∧
      Generic J.zero := by
  obtain ⟨z,hz,m⟩ := pebble D t _ alg
  let b := (D.pass t).lift z
  let S := (W.loc b).toRingHom.toRatAlgHom.range
  have salg : S.IsAlgebraic := by
    rintro _ ⟨a,rfl⟩
    change IsAlgebraic ℚ (W.loc ((D.pass t).lift z) a)
    rw [Pass.loc_lift]
    exact mem_algebraicClosure_iff.mp (m _)
  let K := salg.toIntermediateField
  have : Algebra.IsAlgebraic ℚ K := S.isAlgebraic_iff.mp salg
  obtain ⟨j⟩ := (Calendar.nonempty K).mpr (by rw [trdeg_eq_zero]; exact Cardinal.aleph0_pos)
  obtain ⟨i,-,p,h⟩ := Calendar.through j W b (fun a => ⟨a,rfl⟩)
  obtain ⟨g,rfl⟩ := Course.extend p
  refine ⟨i,g,h.symm ▸ hz,fun x => ?_,s.desk _,?_⟩
  · obtain ⟨a,eq⟩ := (i.val x).2
    refine ⟨a,i.generic ?_⟩
    change W.loc b a = _ at eq
    rw [i.eq, ← h, Pass.loc_lift, Hall.loc_zero] at eq
    exact eq
  · change Function.Injective (i.loc i.zero)
    rw [i.loc_zero]
    exact i.generic

-- Compare also the other direction (e.g. FlagTests).
public lemma changes {f : W.A} (hf : Transcendental ℚ (W.a f)) : GermGeometry.Nonconstant f := by
  rintro ⟨z,h⟩
  change ∀ b, W.loc b f = z at h
  have : Nonempty W.Mark := ⟨W.zero⟩
  obtain ⟨x,q⟩ := (alg (W := W)).nonempty
  apply hf
  rw [← W.loc_zero, h, ← h x]
  exact mem_algebraicClosure_iff.mp (q f)

end OAI.NumberTheory.Transcendence.GeometricPeriods.GroupDrop
