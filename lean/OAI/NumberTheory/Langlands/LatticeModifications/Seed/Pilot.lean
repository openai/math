module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Port.Layout
public import OAI.NumberTheory.Langlands.LatticeModifications.Strict
import OAI.NumberTheory.Langlands.LatticeModifications.Quota

/-! # Uniform weather bounds for stations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

open CategoryTheory.Langlands

open Filter FieldSetup Pin Real
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color} {m : Micro} {u : ℝ}

open _root_.Topology ArchGrid

variable {ι : Type*} {y : ℕ → S.QuakeShape}
  {U : UFrame ι} {r : Station ι l y} {A : Badges}
variable (hr : r.Valid U A)

include hr

lemma landed (b : A) : Tendsto (fun i => r.micro i b) U.f Micro.growing :=
  tendsto_comap_iff.mpr (hr.flight.big b b.2)

lemma lot {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in U.f, ∀ W, (1-δ)*r.quota W A i ≤ r.lot W A i := by
  let good i W := (1-δ)*r.quota W A i ≤ r.lot W A i
  have pick i : ∃ W, good i W → ∀ W, good i W := by
    by_cases h : ∀ W, good i W
    · exact ⟨⊤, fun _ => h⟩
    · obtain ⟨W,h⟩ := not_forall.mp h
      exact ⟨W, fun g => False.elim (h g)⟩
  choose W hw using pick
  have lim : Tendsto (fun i => r.lot (W i) A i / r.quota (W i) A i) U.f (𝓝 1) := by
    simp only [Station.lot, Station.quota, ← Finset.prod_div_distrib]
    rw [← show ∏ _b : A, (1:ℝ) = 1 by simp]
    exact tendsto_finsetProd _ fun b _ => (hr.flight.big b b.2).lot
      ((hr.s.score b b.2).abs.eventually (ge_mem_nhds (lt_add_one _)))
      (fun i => (W i).bits b)
  filter_upwards [lim.eventually (le_mem_nhds (sub_lt_self _ hd))] with i h
  exact hw i ((le_div_iff₀ (by unfold Station.quota; positivity)).mp h)

private lemma gust (Q : Gears) (b : A) (a : A) :
    ∀ᶠ i in U.f,
      (r.x a).speed (r.micro i a) < (r.x b).speed (r.micro i b) →
      factor Q (r.x a) (r.micro i a) ((r.x a).side (r.micro i a)) ≤
        exp ((r.micro i b).lg ^ 11) := by
  have ha := hr.flight.big a a.2
  have hb := hr.flight.big b b.2
  filter_upwards [ha.speed (r.x a),hb.speed (r.x b),
    (landed hr a).eventually Micro.giant, (landed hr b).eventually Micro.giant,
    (landed hr a).eventually (density Q (r.x a)),
    (landed hr b).eventually (Micro.wrap Q.haar_pos)] with
    i sa sb big bigger d haar fast
  have rel : (r.micro i a).lg ≤ 2 * (r.micro i b).lg := by
    rw [← exp_le_exp,mul_comm,exp_mul,Micro.exp_lg,Micro.exp_lg]
    growth [sa,sb,big,fast]
  have sidepow : (r.x a).side (r.micro i a) ^ Q.g ≤ 1 :=
    pow_le_one₀ (by positivity) (Chip.side_le_one ..)
  rw [factor_side]
  growth unfold [Gears.mu] [rel,big,bigger,d,haar,sidepow,Q.density_pos (r.x a) (r.micro i a)]

lemma tailwind (Q : Gears) (b : A) :
    ∀ᶠ i in U.f, ∀ w : Port r A, w.i = i → w.lead = b →
      w.wind Q ≤ exp ((r.micro i b).lg ^ 18) := by
  filter_upwards [eventually_all.mpr (gust hr Q b),(landed hr b).eventually
    (Micro.le_shoe (Fintype.card {a : A // a ≠ b})),(landed hr b).eventually Micro.giant]
    with i gust card big w hi hb
  subst i b
  unfold Port.wind
  calc
    _ ≤ ∏ _a : w.Rest, exp ((r.micro w.i w.lead).lg ^ 11) := by
      refine Finset.prod_le_prod₀ (fun _ _ => (w.fac_pos ..).le) (fun a _ => gust a.val ?_)
      exact w.fastest _ a.val.2 (fun e => a.2 (Subtype.ext e))
    _ ≤ _ := by
      rw [Finset.prod_const,Finset.card_univ,← exp_nat_mul,exp_le_exp]
      change (Fintype.card w.Rest : ℝ) ≤ _ at card
      growth [card,big]

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}

lemma preflight (ok : S.OkLie) (clarity : f.Clarity l) (n : ℕ) :
    ∀ᶠ i in U.f, ∀ a : A,
    ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C},
      f.has D → ∀ x, r.Allows A n i x →
      ∀ j, D.ClearSong (r.x a) (r.joints A i x a j) := by
  refine eventually_all.mpr fun a => ?_
  obtain ⟨c,hc,cmp⟩ := (self_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0) |>
    eventually_mem_set.mpr |>.and
      ((ok.chartAt_ok (r.x a).style).toLocal.compact_cube.filter_mono nhdsWithin_le_nhds)).exists
  change 0 < c at hc
  obtain ⟨n',tier⟩ := l.tier_offset n cmp
  let b := ‖r.s0.color a.val.col‖ + 1
  have side := (hr.flight.big a a.2).side_small (r.x a)
  filter_upwards [(landed hr a).eventually (clarity (r.x a) n' b),hr.keeps_strict,
    (hr.s.color a a.2).norm.eventually (ge_mem_nhds (lt_add_one _)),
    side.eventually (mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hc))]
    with i clear strict norm le C _ _ _ _ _ _ _ D hD x hx
  let z : A.slots := ⟨_, Finset.mem_image_of_mem _ a.property⟩
  have hy := tier _ (hx.tier z) _ ((S.chartAt _).cube_mono le (hx.inside a a.2))
  exact Vox.Clarity.pair (clear hD) hy (subset_closure (strict a a.2)) norm

end OAI.NumberTheory.Langlands.LatticeModifications.Seed
