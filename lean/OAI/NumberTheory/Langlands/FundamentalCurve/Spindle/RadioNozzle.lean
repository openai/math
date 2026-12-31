module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.SpindleNozzle
import OAI.NumberTheory.Langlands.RankedInterval
import OAI.NumberTheory.Langlands.RankLimit.RelaxExists
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular

/-!
# Nozzle degree via bounded relaxation
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Filter Topology


variable {I : Type} {U : UFrame I} [U.CI]

private lemma add_fin {F : Filter I} {f : I → EReal} {g : I → ℝ} {a : EReal} {b : ℝ}
    (hf : Tendsto f F (𝓝 a)) (hg : Tendsto g F (𝓝 b)) :
    Tendsto (fun i => f i + ↑(g i)) F (𝓝 (a + ↑b)) :=
  (EReal.continuousAt_add (p := (a, b)) (by simp) (by simp)).tendsto.comp
    (hf.prodMk_nhds (EReal.tendsto_coe.mpr hg))

private lemma drop_eps {a b : EReal} (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε) : a ≤ b := by
  have : a ≤ b + ↑(0 : ℝ) := ge_of_tendsto
    (add_fin tendsto_const_nhds (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))
    ((eventually_mem_nhdsWithin (s := Set.Ioi 0)).mono h)
  simpa using this

private lemma relax {L : I → Type} {M : Type}
    [∀ i, Lattice (L i)] [∀ i, BoundedOrder (L i)] [∀ i, Ranked (L i)]
    [Lattice M] [BoundedOrder M] [Ranked M]
    (rb : rk (⊥ : M) = 0)
    (T : RankLimit U L 1 M) (st : Function.Surjective T)
    (d : ∀ i, L i → EReal)
    (bot : ∀ i, d i ⊥ = 0)
    (mod : ∀ i, Supermodular (d i))
    (up : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, ∀ᶠ i in U.f,
      ∀ x, d i x ≤ (t * rk x + ε : ℝ))
    (lo : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, ∀ᶠ i in U.f,
      ∀ x, d i x ≤ d i ⊤ + ((t * (rk (⊤ : L i) - rk x) + ε : ℝ) : EReal)) :
    (∃ E : Degree M, E.toFun = T.relax d) ∧
      Tendsto (fun i => d i ⊤) U.f (𝓝 (T.relax d ⊤)) := by
  let e := T.relax d
  let v := T.val d
  have vr := T.relaxes_relax d
  have tl (x) : Tendsto (fun i => d i (x i)) U.f (𝓝 (v x)) := by
    simpa using T.tendsto_val d x
  have tr (x) : Tendsto (fun i => rk (x i)) U.f (𝓝 (rk (T x))) := by
    simpa using T.tendsto_rk x
  have attain (y) : ∃ x, T x = y ∧ v x = e y := by
    obtain ⟨x,rfl,h⟩ := T.relax_attain d (st y)
    exact ⟨_,rfl,tendsto_nhds_unique (T.tendsto_val d x) h⟩
  have upp (ε : ℝ) (h : 0 < ε) : ∃ t : ℝ, ∀ y, e y ≤ (t * rk y + ε : ℝ) := by
    obtain ⟨t,g⟩ := up ε h
    use t
    intro y
    obtain ⟨x,rfl,ex⟩ := attain y
    rw [← ex]
    exact le_of_tendsto_of_tendsto (tl x) (EReal.tendsto_coe.mpr (((tr x).const_mul t).add_const ε))
      (g.mono fun i h => h _)
  have low (ε : ℝ) (h : 0 < ε) : ∃ t : ℝ, ∀ y,
      e y ≤ v ⊤ + ((t * (rk (⊤ : M) - rk y) + ε : ℝ) : EReal) := by
    obtain ⟨t,g⟩ := lo ε h
    use t
    intro y
    obtain ⟨x,rfl,ex⟩ := attain y
    rw [← ex, ← TopHomClass.map_top T]
    exact le_of_tendsto_of_tendsto (tl x)
      (add_fin (tl ⊤) ((((tr ⊤).sub (tr x)).const_mul t).add_const ε))
      (g.mono fun i h => h _)
  have bd : ∃ C : ℝ, ∀ y, e y ≤ C := by
    obtain ⟨t,h⟩ := upp 1 one_pos
    exact ⟨|t| * rk (⊤ : M) + 1, fun y => (h y).trans (EReal.coe_le_coe_iff.mpr
      (by gcongr; exacts [rb ▸ rk_mono bot_le, le_abs_self _, rk_mono le_top]))⟩
  have vb : v ⊥ = 0 := tendsto_nhds_unique (tl ⊥) (by simp [bot])
  have eb : e ⊥ = 0 := by
    apply le_antisymm
    · apply drop_eps
      intro ε h
      obtain ⟨_,g⟩ := upp ε h
      simpa [rb] using g ⊥
    rw [← vb, ← BotHomClass.map_bot T]
    exact vr.le ⊥
  have et : e ⊤ = v ⊤ := by
    apply le_antisymm
    · apply drop_eps
      intro ε h
      obtain ⟨_,g⟩ := low ε h
      simpa using g ⊤
    rw [← TopHomClass.map_top T]
    exact vr.le ⊤
  have ne : e ⊤ ≠ ⊥ := by
    obtain ⟨_,g⟩ := low 1 one_pos
    intro h
    specialize g ⊥
    rw [eb, ← et, h] at g
    simp at g
  have nb (x) : e x ≠ ⊤ := ((bd.choose_spec x).trans_lt (EReal.coe_lt_top _)).ne
  refine ⟨⟨⟨e, eb, ne, bd, vr.supermodular nb (.of_forall mod), ?_⟩, rfl⟩, ?_⟩
  · let := Ranked.metricSpace M
    exact T.usc_relax d
  · rw [show T.relax d ⊤ = _ from et]
    exact tl ⊤

theorem nozzleAPI : NozzleAPI where
  good {I U} _ {R} _ _ _ _ _ {X} n h := by
    let A := amber U R X
    let C := fun _ : I => R.G
    let P := rawPlan U R
    let M i := RankIcc (bot_le (a := n.cut i))
    let S i (x : M i) := n.score i x.val
    have rm (i) (x : M i) : rk x = R.rank x.val.obj := by
      rw [RankIcc.rk_eq, Sb.rk_bot, sub_zero]
      rfl
    let T : RankLimit U M 1 (Sb A) := {
      toFun := fun x => P.sub A fun i => (x i).val
      map_top' := h.full
      map_bot' := P.sub_bot A
      map_inf' := fun _ _ => P.sub_inf ..
      map_sup' := fun _ _ => P.sub_sup ..
      nonneg := .of_forall fun _ => zero_le_one
      tendsto_rk' := fun x => by
        simp only [Pi.one_apply, one_mul, rm]
        exact (U.ranked_transfers C).sb A _
    }
    have st : Function.Surjective T := by
      intro K
      obtain ⟨s,rfl⟩ := P.sub_surjective A K
      refine ⟨fun i => ⟨s i ⊓ _, bot_le, inf_le_right⟩, ?_⟩
      exact (P.sub_inf A s n.cut).trans (by rw [show P.sub A n.cut = _ from h.full, inf_top_eq])
    have eq (K) : n.d K = T.relax S K := by
      apply le_antisymm
      · apply iSup_le
        intro s
        apply iSup_le
        intro le
        apply iSup_le
        intro eq
        subst K
        let x i : M i := ⟨_,bot_le,le i⟩
        have tl : Tendsto (fun i => n.score i (s i)) U.f (𝓝 (T.val S x)) := by
          simpa [S, x] using T.tendsto_val S x
        rw [tl.limsup_eq]
        exact (T.relaxes_relax S).le x
      apply T.relax_le
      rintro x rfl z tz
      unfold Nozzle.d
      refine le_iSup_of_le (fun i => (x i).val) (le_iSup_of_le (fun i => (x i).upper)
        (le_iSup_of_le rfl ?_))
      simpa [S] using tz.limsup_eq.ge
    have g := relax (Sb.rk_bot _) T st S
    have sc (i) (x : M i) :
        S i x = (R.ofN (X.rep i)).d x.val + ((n.c i * rk x : ℝ) : EReal) := by
      rw [rm]; rfl
    have bm (i) : rk (⊥ : M i) = 0 := by rw [RankIcc.rk_eq, RankIcc.val_bot, sub_self]
    obtain ⟨⟨E,e⟩,t⟩ := g
      (fun i => by rw [sc, RankIcc.val_bot, Arith.Bundle.d_bot, bm]; simp)
      (fun i x y => by
        rw [sc, sc, sc, sc, RankIcc.val_sup, RankIcc.val_inf]
        rw [add_add_add_comm]
        conv_rhs => rw [add_add_add_comm]
        refine add_le_add ((R.ofN _).d_add_d_le _ _) ?_
        rw [← EReal.coe_add, ← EReal.coe_add, ← mul_add, ← mul_add, rk_sup_add_rk_inf])
      (fun ε p => (h.upper ε p).imp fun _ b => b.mono fun i f x => by
        rw [rm]
        exact f x.val x.upper)
      (fun ε p => (h.lower ε p).imp fun _ b => b.mono fun i f x => by
        rw [rm, rm]
        exact f x.val x.upper)
    refine ⟨⟨E, fun K => (congrFun e K).trans (eq K).symm⟩, ?_, ?_⟩
    · rw [eq]; exact t
    intro K
    obtain ⟨x,rfl,tx⟩ := T.relax_attain S (st K)
    refine ⟨fun i => (x i).val, fun i => (x i).upper, rfl, ?_⟩
    rw [eq]
    simpa [S] using tx

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
