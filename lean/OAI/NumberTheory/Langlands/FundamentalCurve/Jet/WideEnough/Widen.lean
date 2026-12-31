module

public import OAI.NumberTheory.Langlands.PortAPI
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.OpenBar

/-!
# Criterion for thickness density
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}

theorem WideEnough.of_pool (box : ∀ B : Box L, Firm l B.profile)
    (pool : Dense {f | Firm l f ∧ LowerSemicontinuous f.toFun ∧
      ∀ B : Box L, Firm l (f ⊓ B.profile)}) :
    WideEnough l := by
  have brep (B : Box L) : ∃ g : Profile G, dist B.profile g = 0 ∧ LowerSemicontinuous g.toFun :=
    ⟨B.openBar MeasurableSet.univ, (Profile.dist_eq_zero_iff ..).mpr
      (B.openBar_ae_eq _).symm, B.openBar_lsc _ isOpen_univ⟩
  refine ⟨fun B _ => ⟨box B,le_rfl,brep B⟩, ?_⟩
  intro p u f hu hm hp
  let S := {g | Firm l g ∧ LowerSemicontinuous g.toFun ∧
    ∀ B : Box L, Firm l (g ⊓ B.profile)}
  have hcl : f ∈ closure ({g | g.mass < u} ∩ S) := by
    rw [mem_closure_iff]
    intro W hw fw
    have o : IsOpen {g : Profile G | g.mass < u} := isOpen_lt Profile.continuous_mass continuous_const
    have ht : Tendsto (fun c : NNReal => c • f) (𝓝[<] 1) (𝓝 f) := by
      simpa using! (tendsto_nhdsWithin_of_tendsto_nhds ((continuous_id.smul
        (continuous_const (y := f))).tendsto (1 : NNReal)) (s := Set.Iio 1))
    have : (𝓝[<] (1 : NNReal)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, one_pos⟩
    obtain ⟨c,w,hc⟩ := ((ht.eventually (hw.mem_nhds fw)).and self_mem_nhdsWithin).exists
    rw [← Set.inter_assoc]
    refine pool.inter_open_nonempty _ (hw.inter o) ⟨c • f,w,?_⟩
    change (c • f).mass < u
    rw [Profile.mass_smul]
    exact (mul_le_mul_of_nonneg_left hm c.coe_nonneg).trans_lt (mul_lt_of_lt_one_left hu hc)
  obtain ⟨g, hg, lim⟩ := mem_closure_iff_seq_limit.mp hcl
  cases p with
  | tape =>
    exact ⟨g,lim,fun n => ⟨(hg n).1, (hg n).2.1, (hg n).1, g n, dist_self _, (hg n).2.2.1⟩⟩
  | slot B =>
    refine ⟨fun n => g n ⊓ B.profile, ?_, fun n => ?_⟩
    · simpa only [inf_eq_left.mpr (show f ≤ B.profile from hp)] using
        lim.inf_nhds (tendsto_const_nhds (x := B.profile))
    obtain ⟨sm, _, ls, clipped⟩ := hg n
    obtain ⟨b,e,lb⟩ := brep B
    refine ⟨lt_of_le_of_lt (Profile.mass_le_mass inf_le_left) sm, clipped B, inf_le_right,
      g n ⊓ b, ?_, ls.inf lb⟩
    exact (Profile.dist_eq_zero_iff ..).mpr
      (EventuallyEq.rfl.inf ((Profile.dist_eq_zero_iff ..).mp e))

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
