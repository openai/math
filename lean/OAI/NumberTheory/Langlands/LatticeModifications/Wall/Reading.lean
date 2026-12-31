module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReadingVoltage
public import OAI.NumberTheory.Langlands.LatticeModifications.MerCharge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Amplify

/-!
# Exact readings exist
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AlgebraicGeometry.Langlands

open Shape Scene Filter _root_.OAI.NumberTheory.Langlands.Witt
open scoped Witt.Bounded.SupNorm

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {D : CFF.FunctionField R.k} {T U : Finset D.Places}
  {A : Type} [NormedCommRing A] [NormedAlgebra F.K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]

namespace Backdrop

variable (b : Backdrop S D T)

private def Budget (c : ℝ) : Prop :=
  0 < c ∧
  (∀ i, (b.main.close i).Charge c) ∧
  (∀ i j, (Gauge.laurent ((b.main i).data.before j)).Charge c) ∧
  (∀ i, (Gauge.laurent (b.main i).data.last).Charge c)

private lemma budget : ∃ c, b.Budget c := by
  apply Eventually.exists (f := atTop)
  refine (eventually_gt_atTop 0).and (Eventually.and ?_ (Eventually.and ?_ ?_))
  · exact eventually_all.mpr fun i => Gauge.eventually_charge (b.temper.close i)
  · refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have : Finite ((S.profile i).Factors j) := by
      cases j <;> unfold Profile.Factors <;> dsimp <;> infer_instance
    apply Gauge.eventually_charge
    rw [← Gauge.laurent_map]
    exact b.temper.before i j
  · refine eventually_all.mpr fun i => Gauge.eventually_charge ?_
    rw [← Gauge.laurent_map]
    exact b.temper.last i

private lemma read {c : ℝ} (hc : b.Budget c) (Γ : CFF.Frame F.K U A) (h : T ⊆ U)
    {r} (hr : 0 ≤ r) (hb : LegsBound Γ T r) :
    ∃ u, b.Reading Γ h u ∧ u.Size (S.boost * c * r) := by
  obtain ⟨hc, hg, hd, hl⟩ := hc
  choose g eg pg using fun i => (hg i).eval hc.le Γ h hr hb
  choose d ed pd using fun i j => (hd i j).evalWB hc.le Γ h hr hb
  choose l el pl using fun i => (hl i).evalWB hc.le Γ h hr hb
  let v : S.Matrices (F.perf A).WB := fun i => (d i,l i)
  let x := b.main.map (F.evalReg D Γ h).toRingHom
  have e : Matrices.map WB.witt v = x.data :=
    funext fun i => Profile.VertexData.ext (ed i) (el i)
  obtain ⟨y,hy,ey,gy⟩ := Folio.score_lift x v e g eg
  refine ⟨y.mer, ?_, ?_⟩
  · change y.mer.Reads x; rw [← hy]; exact y.reads
  · rw [mul_assoc,mul_comm c r]
    refine MerTune.size_boost (by rw [ey]; exact ⟨pd,pl⟩) (fun i => ?_) (mul_nonneg hr hc.le)
    have k : (y i).close.Pole (r*c) := by rw [gy]; exact pg i
    exact k.map MF.ofBounded (fun _ => (MF.norm_ofBounded _).le)

end Backdrop

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A] in
lemma exists_legsBound (Γ : CFF.Frame F.K U A) (T : Finset D.Places) :
    ∃ r, 0 ≤ r ∧ LegsBound Γ T r := by
  apply Eventually.exists (f := atTop)
  refine (eventually_ge_atTop 0).and ?_
  suffices ∀ᶠ r in atTop, ∀ w : T, ∀ z, Γ.leg w z ≤ r from
    this.mono (fun _ e w hw => e ⟨w,hw⟩)
  apply eventually_all.mpr
  intro w
  obtain ⟨a,ha⟩ := (isCompact_range (Γ.continuous_leg w)).bddAbove
  exact (eventually_ge_atTop a).mono (fun _ e z => (ha (Set.mem_range_self z)).trans e)

theorem readingAPI : ReadingAPI where
  path := by
    intro R S F D T U b _ _ _ _ _ _ _ Γ h
    obtain ⟨_,hc⟩ := b.budget
    obtain ⟨_,hr,hb⟩ := exists_legsBound (F := F) (D := D) Γ T
    obtain ⟨_,hx,-⟩ := b.read hc Γ h hr hb
    exact ⟨hx.path,hx,fun _ => rfl,hx.voltage⟩
  bound := by
    intro R S F D T b
    obtain ⟨c,hc⟩ := b.budget
    refine ⟨S.boost*c,mul_pos (by linarith [S.boost_ge]) hc.1,?_⟩
    intro _ h _ _ _ _ _ _ _ Γ _ hr hb _ hu
    obtain ⟨_,hx,px⟩ := b.read hc Γ h hr hb
    rwa [hu.unique hx]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
