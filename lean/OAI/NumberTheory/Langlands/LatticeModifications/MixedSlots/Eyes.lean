module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Piece
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Setting

/-!
# Keeping the same Lie coordinates across shapes
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

open FieldSetup _root_.MeasureTheory _root_.Topology

private lemma density {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {n : ℕ} {C D : CubeChart G n} {μ : Measure G} (h : C.OK μ) (k : D.OK μ)
    (eq : C.coord = D.coord) : C.c = D.c := by
  have sub (C D : CubeChart G n) (h : C.Local) (k : D.Local) (e : C.coord = D.coord) :
      ∀ᶠ t in 𝓝[>] 0, C.cube t ⊆ D.cube t := by
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [h.bound, h.near_cube k.test] with t b p g hg
    exact p g hg t (e ▸ b g hg)
  apply tendsto_nhds_unique h.calibrated
  apply k.calibrated.congr'
  filter_upwards [sub C D h.toLocal k.toLocal eq,
    sub D C k.toLocal h.toLocal eq.symm] with t h k
  rw [h.antisymm k]

/-- Across a change of shape: preserve representation,
level, and marking convention. With a valid eye request:
also preserve selected coordinates (and thus Haar factor). -/
theorem Key.harmony (k : Key) (l : S.Scope p) :
    (k.setup S).W = S.W ∧ (k.setup S).b = S.b ∧
    (k.scope l).localize = l.localize ∧
    ∀ a : S.LieChoice, a.OK → a.requested →
      (k.setup S).lie.src = S.lie.src ∧ (k.setup S).lie.dst = S.lie.dst ∧
      (k.setup S).chart.coord = S.chart.coord ∧ (k.setup S).chart.c = S.chart.c := by

  refine ⟨rfl,rfl,rfl,?_⟩
  intro a ok req
  let b : (k.setup S).LieChoice := { a with }
  have valid : b.OK := ⟨ok.chart_ok,ok.embedding,ok.bound⟩
  obtain ⟨x,y⟩ := OculusRows.mk.inj <| Option.some.inj <|
    ((k.setup S).lie_requested ⟨b,valid,req⟩).symm.trans
    (S.lie_requested ⟨a,ok,req⟩)
  have eq : (k.setup S).chart.coord = S.chart.coord := by
    funext g i
    simp only [chart, LieChoice.cubeChart, x, y]
    rfl
  exact ⟨x,y,eq,density ((k.setup S).okLie_of_exists ⟨b,valid⟩).chart_ok
    (S.okLie_of_exists ⟨a,ok⟩).chart_ok eq⟩

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
