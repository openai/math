module

public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxCourt
public import OAI.NumberTheory.Langlands.LatticeModifications.Remark
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# Uniform song bounds on Court and remarked allows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chisel
open Filter _root_.Topology MGL FieldSetup
set_option autoImplicit false

universe u

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type u} {U : UFrame I}
  {r : Station I l y} {A : Badges}

lemma ordered (hr : r.Valid U A) :
    ∀ᶠ i in U.f, ∀ b ∈ A,
      Ordered p (y b.slot) ((r.s i).side b.col) ((r.s i).color b.col) := by
  rw [eventually_all_finset]
  intro b hb
  have c := hr.s.color b hb
  have h := hr.strict b hb
  filter_upwards [hr.s.side b hb,c.eventually h.1.eventually,c.eventually h.2.eventually]
    with i hi h1 h2
  rw [hi]
  exact ⟨h1,h2⟩

lemma colorBound (hr : r.Valid U A) :
    ∃ K, ∀ᶠ i in U.f, ∀ b ∈ A, ‖(r.s i).color b.col‖ ≤ K := by
  obtain ⟨K,hK⟩ := (A.finite_toSet.image (fun b => ‖r.s0.color b.col‖)).bddAbove
  refine ⟨K+1, (eventually_all_finset _).mpr (fun b hb => ?_)⟩
  exact (hr.s.color b hb).norm.eventually (ge_mem_nhds
    ((hK (Set.mem_image_of_mem _ hb)).trans_lt (by linarith)))

variable [HaveTrajectory]

lemma admitCourt (hr : r.Valid U A) (n : ℕ) :
    ∃ m, n ≤ m ∧ ∀ᶠ i in U.f, ∀ P, r.Allows A n i P → r.Court A m i P := by
  obtain ⟨K,hK,h⟩ := exists_compact_mem_nhds (1 : Offset S.n F)
  obtain ⟨m,t⟩ := l.tier_offset n hK
  refine ⟨max n m, le_max_left .., ?_⟩
  have hoff : ∀ᶠ i in U.f, ∀ b ∈ A,
      ∀ g ∈ (S.chartAt (r.x b).style).cube ((r.x b).side (r.micro i b)), g ∈ K :=
    (eventually_all_finset _).mpr (fun b hb =>
      (tendsto_nhds_of_tendsto_nhdsWithin ((hr.flight.big b hb).side_small _)).eventually
        ((S.okLie.chartAt_ok (r.x b).style).toLocal.near_cube (eventually_mem_set.mpr h)))
  filter_upwards [hoff] with i hi P hp
  refine ⟨fun k => (hp.tier.mono (le_max_left ..) k).bound, fun b hb => ?_⟩
  exact ((t _ (hp.tier _) _ (hi b hb _ (hp.inside b hb))).mono (le_max_right ..)).label

lemma remarkOffset {q : l.Quake} (x : q.Pair) (j : l.J) (g : Offset S.n F) (s d b h) :
    (((x.remark j).site s).offset g |>.path d b h).Fully
      (((x.site s).offset g).path d b h) 1 := by
  have e : (x.remark j).site s = (x.site s).window (1,j⁻¹,1) := by
    let := l.action
    refine Scope.Quake.Site.ext ?_ ?_
    · exact congrArg (q.shift · _) (inv_inv _).symm
    · change MulOpposite.op j⁻¹ • x.label =
        ((1 : MGL S.n (Adele F))⁻¹) •
          (MulOpposite.op j⁻¹ • ((Offset.adel 1)⁻¹ • x.label))
      simp
  have hh := l.detection.window (x.site s) (1,j⁻¹,1) d b h
  rw [← e] at hh
  have z := ((l.kinematics.offset _ g d b h).symm.trans hh.symm).trans
    (l.kinematics.offset _ g d b h)
  simpa using z

lemma songBound (hr : r.Valid U A) (N : ℕ) :
    ∃ C, ∀ᶠ i in U.f, ∀ b, ∀ hb : b ∈ A, ∀ P : r.poses A i,
      r.AllowsMark A N i P ∨ r.Court A N i P → ∀ m j a,
      (P.songs (r.s i) b (Finset.mem_image_of_mem _ hb) m j a).Bounded C := by
  obtain ⟨B,hB⟩ := colorBound hr
  obtain ⟨M,hm,hM⟩ := admitCourt hr N
  obtain ⟨C,_,hc⟩ := l.heights.site_bound B M (S.levels.isCompact M)
  refine ⟨C,?_⟩
  filter_upwards [hB,hM] with i hi hi' b hb P h m j a
  obtain ⟨g,hg⟩ : ∃ g, r.Court A M i (P.remark g) := by
    rcases h with ⟨g,h⟩|h
    · exact ⟨g,hi' _ h⟩
    · exact ⟨1,by simpa using h.mono hm⟩
  let x := P.site (r.s i) b (Finset.mem_image_of_mem _ hb)
  let y := (P.remark g).site (r.s i) b (Finset.mem_image_of_mem _ hb)
  have full (d s v) : (y.path d s v).Fully (x.path d s v) 1 :=
    remarkOffset _ _ _ _ _ _ _
  apply (full _ _ _ 1).bounded_one (by norm_num) (l.kinematics.step x.plate ..)
  exact hc y (hg.bound ..) (hg.level b hb) (hi b hb) _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Chisel
