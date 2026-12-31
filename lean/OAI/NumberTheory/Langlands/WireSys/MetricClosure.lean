module

public import OAI.NumberTheory.Langlands.WireSys.Image
import OAI.NumberTheory.Langlands.WireSys.Continuity
import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Metric closure of subsystems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] {S T : WireSys C} {X : C}

namespace Sub

/-- Cut set at each wire. -/
def cuts (U : S.Sub) (X : C) : Set (S.pred X) := {p | U.mem p}

@[simp] theorem mem_cuts (U : S.Sub) (p : S.pred X) : p ∈ U.cuts X ↔ U.mem p := Iff.rfl

/-- Metric closedness. -/
def MetricClosed (U : S.Sub) : Prop := ∀ X, IsClosed (U.cuts X)

/-- Metric closure. -/
def metricClosure (U : S.Sub) : S.Sub where
  mem {X} p := p ∈ closure (U.cuts X)
  top := by exact subset_closure U.top
  bot := by exact subset_closure U.bot
  inf := by
    intro X p q hp hq
    have h : Set.MapsTo (fun t => t.1 ⊓ t.2) (U.cuts X ×ˢ U.cuts X) (U.cuts X) :=
      fun _ ht => U.inf ht.1 ht.2
    let := RankMetric.topologicalLattice (S.pred X)
    apply h.closure continuous_inf (x := (p, q))
    rw [closure_prod_eq]
    exact ⟨hp, hq⟩
  sup := by
    intro X p q hp hq
    have h : Set.MapsTo (fun t => t.1 ⊔ t.2) (U.cuts X ×ˢ U.cuts X) (U.cuts X) :=
      fun _ ht => U.sup ht.1 ht.2
    let := RankMetric.topologicalLattice (S.pred X)
    apply h.closure continuous_sup (x := (p, q))
    rw [closure_prod_eq]
    exact ⟨hp, hq⟩
  map f _ hp := by
    exact Set.MapsTo.closure (fun _ => U.map f) (S.continuous_map f) hp
  pre f _ hp := by
    exact Set.MapsTo.closure (fun _ => U.pre f) (S.continuous_pre f) hp
  cyl Y _ _ hp := by
    exact Set.MapsTo.closure (fun _ => U.cyl Y) (S.continuous_cyl Y) hp

variable {U V : S.Sub}

theorem mem_metricClosure {p : S.pred X} :
    U.metricClosure.mem p ↔ ∀ ε > 0, ∃ q, U.mem q ∧ dist p q < ε :=
  Metric.mem_closure_iff

theorem le_metricClosure (U : S.Sub) : U ≤ U.metricClosure :=
  fun _ _ h => subset_closure h

theorem metricClosed_metricClosure (U : S.Sub) : U.metricClosure.MetricClosed :=
  fun _ => isClosed_closure

theorem metricClosure_le (h : U ≤ V) (hv : V.MetricClosed) : U.metricClosure ≤ V :=
  fun X => closure_minimal (fun _ hp => h hp) (hv X)

theorem metricClosure_mono (h : U ≤ V) : U.metricClosure ≤ V.metricClosure :=
  metricClosure_le (h.trans V.le_metricClosure) V.metricClosed_metricClosure

theorem metricClosure_eq : U.metricClosure = U ↔ U.MetricClosed :=
  ⟨fun h => h ▸ U.metricClosed_metricClosure,
   fun h => le_antisymm (metricClosure_le le_rfl h) U.le_metricClosure⟩

@[simp] theorem metricClosure_metricClosure (U : S.Sub) :
    U.metricClosure.metricClosure = U.metricClosure :=
  metricClosure_eq.mpr U.metricClosed_metricClosure

theorem metricClosed_top : (⊤ : S.Sub).MetricClosed := fun _ => isClosed_univ

end Sub

namespace Emb

variable (f : S.Emb T)

theorem cuts_range : f.range.cuts X = Set.range f.app := rfl

theorem cuts_image (U : S.Sub) : (f.image U).cuts X = f.app '' U.cuts X := rfl

theorem cuts_comap (V : T.Sub) : (f.comap V).cuts X = f.app ⁻¹' V.cuts X := rfl

theorem metricClosed_range [S.Complete] : f.range.MetricClosed :=
  fun _ => f.isometry.isClosedEmbedding.isClosed_range

theorem complete [T.Complete] (hf : f.range.MetricClosed) : S.Complete :=
  ⟨fun X => f.isometry.isUniformInducing.completeSpace (hf X).isComplete⟩

theorem metricClosed_comap {V : T.Sub} (h : V.MetricClosed) :
    (f.comap V).MetricClosed :=
  fun X => (h X).preimage f.continuous

theorem metricClosed_image [S.Complete] {U : S.Sub} (h : U.MetricClosed) :
    (f.image U).MetricClosed :=
  fun X => f.isometry.isClosedEmbedding.isClosedMap _ (h X)

theorem metricClosed_eqLocus (g : S.Emb T) : (f.eqLocus g).MetricClosed :=
  fun _ => isClosed_eq f.continuous g.continuous

theorem image_metricClosure_le (U : S.Sub) :
    f.image U.metricClosure ≤ (f.image U).metricClosure :=
  image_le_iff.mpr <| Sub.metricClosure_le
    (image_le_iff.mp (f.image U).le_metricClosure)
    (f.metricClosed_comap (f.image U).metricClosed_metricClosure)

theorem image_metricClosure [S.Complete] (U : S.Sub) :
    f.image U.metricClosure = (f.image U).metricClosure := by
  refine le_antisymm (f.image_metricClosure_le U) (Sub.metricClosure_le ?_
    (f.metricClosed_image U.metricClosed_metricClosure))
  rw [image_le_iff, comap_image]
  exact U.le_metricClosure

end Emb

namespace Sub

theorem MetricClosed.complete [S.Complete] {U : S.Sub} (h : U.MetricClosed) :
    U.sys.Complete :=
  U.incl.complete (by rwa [Emb.range_incl])

theorem metricClosed_of_complete (U : S.Sub) [U.sys.Complete] : U.MetricClosed := by
  rw [← Emb.range_incl U]
  exact U.incl.metricClosed_range

instance [S.Complete] (U : S.Sub) : U.metricClosure.sys.Complete :=
  U.metricClosed_metricClosure.complete

end Sub
end OAI.NumberTheory.Langlands.WireSys
