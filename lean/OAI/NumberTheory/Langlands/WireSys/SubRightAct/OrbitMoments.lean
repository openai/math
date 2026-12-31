module

public import OAI.NumberTheory.Langlands.WireSys.OrbitTag
import OAI.NumberTheory.Langlands.WireSys.MaxProbe
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.RegularLabel.RegularLaw

/-!
# Orbit distance from invariant tags and moments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open scoped Ac


variable {C : Ac} [Tensor C] {R S T : WireSys C} {X Y : C}
  {G : Type*} [Group G]
  {i : R.Emb S} {j : S.Emb T} {f : R.Emb T}
  {a : S.SubRightAct G}

open _root_.MeasureTheory
open scoped RankMetric

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
  [S.Independent] [T.Independent] [a.sub.sys.Complete]
  {m : S.Label Y G}
  (ha : a.IsContinuous) (hl : a.RegularLabel m)
  (h : a.fix Set.univ ≤ i.image ((j.comp i).eqLocus f))

include ha hl h

private theorem first (x : R.pred X) (y : a.sub.sys.pred X) :
    (∫ g, rk (j (a.sub.incl (a.action.act g y)) ⊓ j (i x)) ∂m.measure) =
    ∫ g, rk (j (a.sub.incl (a.action.act g y)) ⊓ f x) ∂m.measure := by
  obtain ⟨m,rfl⟩ := hl.hasLabel.exists_lift
  let u := a.action.orbitTag m y
  have hu : (a.action.fix Set.univ).mem u :=
    RightAct.IsContinuous.fixed ha ((regularLabel_iff m).mp hl) y
  obtain ⟨v,hv,eq⟩ := h (p := a.sub.incl u) ⟨u,hu,rfl⟩
  change (j.comp i) v = f v at hv
  have fix (r : R.Emb T) (hr : (j.comp i) v = r v) :
      rk (v ⊓ R.ten.lcyl Y x) =
      (∫ g, rk (j (a.sub.incl (a.action.act g y)) ⊓ r x) ∂(a.sub.incl.label m).measure) := by
    rw [← r.rk_app, r.app_inf, r.app_lcyl, ← hr, Emb.comp_app, eq,
      ← j.measure_label (a.sub.incl.label m)]

    have tag := ((RightAct.IsContinuous.isTag m ha y).emb a.sub.incl).emb j
    exact (tag.inf (Meter.isTag_const _ _ (r x))).rk_eq T.rk_bot
  exact (fix (j.comp i) rfl).symm.trans (fix f hv)

private theorem all_moments (x : R.pred X) (y : a.sub.sys.pred X) (n : ℕ) :
    (∫ g, rk (j (a.sub.incl (a.action.act g y)) ⊓ j (i x)) ^ n ∂m.measure) =
    ∫ g, rk (j (a.sub.incl (a.action.act g y)) ⊓ f x) ^ n ∂m.measure := by
  have amplify : ∃ (Z : C) (b : R.pred Z) (c : a.sub.sys.pred Z),
      ∀ (r : R.Emb T) (g : G),
        rk (j (a.sub.incl (a.action.act g c)) ⊓ r b) =
          rk (j (a.sub.incl (a.action.act g y)) ⊓ r x) ^ n := by
    induction n with
    | zero =>
      exact ⟨tUnit C, ⊤, ⊤, fun _ _ => by
        simp only [RawPP.Hom.app_top, inf_top_eq, rk_top, mass_unit, pow_zero]⟩
    | succ n ih =>
      obtain ⟨Z,b,c,e⟩ := ih
      refine ⟨_,R.ten.rect b x,a.sub.sys.ten.rect c y,fun _ _ => ?_⟩
      simp only [Emb.app_rect]
      rw [← TensorPP.rect_inf_inf, rk_rect, e, pow_succ]
  obtain ⟨_,b,c,e⟩ := amplify
  have e' := e (j.comp i)
  simp only [Emb.comp_app] at e'
  simp only [← e', ← e f]
  exact first ha hl h b c

theorem match_regular (mass : S.mass Y = 1) (x : R.pred X) {z : S.pred X}
    (hz : a.sub.mem z) :
    ∃ g, dist (j (a.eval g z)) (f x) ≤ dist z (i x) := by
  obtain ⟨y,rfl⟩ : ∃ y, a.sub.incl y = z := ⟨⟨z,hz⟩,rfl⟩
  have cont (b : T.pred X) :
      Continuous fun g => rk (j (a.sub.incl (a.action.act g y)) ⊓ b) := by
    have iso := isometry_iff_dist_eq.mpr ((j.comp a.sub.incl).dist_app (X := X))
    exact continuous_rk.comp ((iso.continuous.comp (ha y)).inf continuous_const)
  have meas := m.smul_law
  rw [Meter.measure_univ, rk_top, mass, S.rk_bot, sub_zero, ENNReal.ofReal_one,
    one_smul, hl.haar_law] at meas
  have hm := all_moments ha hl h x y
  rw [← meas] at hm
  obtain ⟨g,hg⟩ := exists_le_of_moments (cont _) (cont _) (fun _ => T.rk_nonneg _)
    (fun _ => T.rk_nonneg _) hm 1
  rw [RightAct.act_one_app, ← j.app_inf, j.rk_app] at hg
  use g
  simp only [eval_incl, dist_eq_rdist, rdist, gap, Emb.rk_app]
  rw [inf_comm (f x), inf_comm (i x)]
  linarith

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
