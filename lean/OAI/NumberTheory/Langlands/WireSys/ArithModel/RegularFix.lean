module

public import OAI.NumberTheory.Langlands.ResolutionRegular
public import OAI.NumberTheory.Langlands.WireSys.Act
import OAI.NumberTheory.Langlands.WireSys.ArithModel.Optimal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.WireSys.RightAct.ActClosed

/-!
# Regularity of fixed subsystems

Internal greatest optimizers for wire tilt problems in the fixed
subsystem already lie in that subsystem. Therefore the optimized
condition descends. This also implies density via inherited visibility.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel

open ArithmeticIntersections.Arith

variable {C : Ac.{0}} [Tensor C] {S T : WireSys C}

@[expose, instance_reducible]
def pre (M : S.ArithModel) (i : T.Emb S) : T.ArithModel :=
  ⟨M.R, M.F, M.emb.comp i⟩

abbrev restrict (M : S.ArithModel) (U : S.Sub) : U.sys.ArithModel :=
  M.pre U.incl

namespace Regular

variable {M : S.ArithModel} {G : Type*} [Monoid G]

theorem visible (h : M.Regular) {X : C} (p : S.pred X) :
    (M.bundle X).Visible (M.cut p) := by
  have hc : Continuous (M.cut (X := X)) :=
    (isometry_iff_dist_eq.mpr M.dist_cut).continuous
  exact (show Set.MapsTo M.cut {q : S.pred X | M.d q ≠ ⊥}
    {q | (M.bundle X).Rational q} from fun _ hq => Bundle.d_ne_bot.mp hq).closure hc
    (h.dense X p)

theorem pre_of_fix (h : M.Regular) (i : T.Emb S)
    (a : S.RightAct G) (s : Set G)
    (hd : ∀ g ∈ s, ∀ ⦃X⦄ (p : S.pred X), M.d (a.act g p) = M.d p)
    (hr : ∀ ⦃X⦄ (p : S.pred X), (a.fix s).mem p ↔ ∃ q, i q = p) :
    (M.pre i).Regular := by
  let := h.coherent
  let := h.complete
  have : (M.pre i).R.Coherent := h.coherent
  have ho : (M.pre i).Optimized := by
    apply optimized_of_dominates
    intro X J x p
    let K := J.map fun p => (p.1, i p.2)
    have e : (M.pre i).tilt J = M.tilt K := by
      simp only [tilt, K, List.map_map]
      rfl
    have hm : (a.fix s).mem (M.optimal K x) := by
      intro g hg
      refine M.optimal_fix K x _ (fun p => hd g hg p) ?_
      intro q hq
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
      exact (hr (i r.2)).mpr ⟨_, rfl⟩ g hg
    obtain ⟨q, hq⟩ := (hr _).mp hm
    refine ⟨q, ?_⟩
    rw [e]
    change (M.bundle X).payoff (M.tilt K) x p ≤
      (M.bundle X).payoff (M.tilt K) x (M.cut (i q))
    rw [hq, ← M.tiltSup_optimal, ← h.optimized]
    exact le_iSup_of_le p le_rfl
  have ht : T.Complete := by
    apply i.complete
    have e : i.range = a.fix s := Sub.ext fun _ => (hr _).symm
    rw [e]
    exact Sub.metricClosed_of_complete _
  exact ⟨h.coherent, ht, fun X => ho.dense (fun p => h.visible (i p)), ho⟩

theorem restrict_fix (h : M.Regular)
    (a : S.RightAct G) (s : Set G)
    (hd : ∀ g ∈ s, ∀ ⦃X⦄ (p : S.pred X), M.d (a.act g p) = M.d p) :
    (M.restrict (a.fix s)).Regular := by
  apply h.pre_of_fix _ a s hd
  intro X p
  refine ⟨fun hp => ⟨⟨p, hp⟩, rfl⟩, ?_⟩
  rintro ⟨q, rfl⟩
  exact (a.fix s).incl_mem q

end Regular
end OAI.NumberTheory.Langlands.WireSys.ArithModel
