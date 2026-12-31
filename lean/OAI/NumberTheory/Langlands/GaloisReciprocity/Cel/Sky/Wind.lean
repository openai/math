module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Cloud
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky.Calm
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Station.WordUL
import OAI.NumberTheory.Langlands.RankUL.IsHeightUL.PaysUL

/-! Clouds transfer to a station ultrapower. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

open MeasureTheory Filter Topology Multiplicative
open scoped Classical NNReal ENNReal

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
open TimeGroup ArithmeticIntersections.Packet Elementary

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
  [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K] [SecondCountableTopology K]
  {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [CompactSpace C] [T2Space C] [SecondCountableTopology C]
  {ι : Type} [LinearOrder ι] {M : WordKit}
  {l : Label K C} {D : Ports C} {A : Amp} {I : Finset ℤ} {n : ℕ} {X : Station K ℤ M} {L : WordKit}
  {P : Station.Plan ι} {Z : Station K ι L} (R : X.Run P Z)

lemma cls_single (i : ι) (n : ℕ) (f : Profile K) :
    (R.atWord (stationWord n)).cls (fun k => single X (P.pos k i) n f) =
    single Z i n f := by
  unfold single; rw [← R.slot]
  simp

include R in
lemma Clouds.run (h : Clouds l D X I A n) : Clouds l D Z I A n := by
  obtain ⟨H,c⟩ := h
  refine ⟨H, fun i => ?_⟩
  choose W m cm sm using fun k => c (P.pos k i)
  choose V sv uv using fun v => R.toWordUL.exists_window (fun k => W k v)
    (s := H v) (tendsto_const_nhds.congr fun k => (sm k v).symm)
  have tape (v : D.Place) : ∃ t, Tendsto (fun k => m k v) P.u.f (𝓝 t) :=
    exists_weak P.u.ultra (fun k => m k v)
  choose t ht using tape
  refine ⟨V,t,⟨?_,?_⟩,sv⟩
  · intro s x
    exact (R.gauge i x).pays (w := fun _ (v : s) => D.wt v)
      (W := fun k v => W k v x)
      (fun v => (uv v x).some) (fun _ => tendsto_const_nhds)
      (.of_forall fun k => (cm k).pays s x)
  · intro v ha
    have span := Eventually.of_forall (f := P.u.f) fun k => ((cm k).law v ha).1
    refine ⟨spans_limit (ht v) span, ?_⟩
    intro f g hf hg rf rg
    apply tendsto_nhds_unique _ (toll_limit (ht v) span)
    suffices Tendsto (fun k => bill X (P.pos k i) n (W k v) f g) P.u.f
        (𝓝 (bill Z i n (V v) f g)) from
      this.congr fun k => ((cm k).law v ha).2 f g hf hg rf rg
    unfold bill
    rw [← cls_single R, ← cls_single R]
    exact ((uv v _).some.tendsto_bonus _ _).const_mul _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Sky
