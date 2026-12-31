module

public import OAI.NumberTheory.Langlands.LatticeModifications.LocalRank.Bouquet

/-!
# Anchoring the domain in the fastest chart

With this verification arrays on the plaque domains only need
budget control. In particular, no anchoring convention in the price
statement will further shrink such domains.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.LocalRank

open Filter FieldSetup MGL _root_.MeasureTheory

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type} {U : UFrame I} {r : Station I l y}
    {A : Badges} {b : Bouquet r}

lemma bounded {q : l.Quake} (x : q.Pair) (n : ℤ) (s₁ s₂ : Bool) :
    (x.string s₁).Bounded n ↔ (x.string s₂).Bounded n := by
  have e := x.compat.2 0 0 (by simp)
  have step (s) : (x.string s).Bounded n ↔ ((x.string s).lat 0).Bounded n :=
    Tags.String.bounded_iff_zero
  rw [step, step]
  cases s₁ <;> cases s₂ <;> simp [e]

lemma expand_level (m : Patch (Offset.Haar S.n F S.b)) (n : ℕ) :
    ∀ᶠ N in atTop, ∀ h ∈ S.levels n, ∀ g ∈ m, (Offset.adel g)⁻¹ • h ∈ S.levels N := by
  have hc : Continuous (fun x : Offset S.n F × AutoSpace S.n F => (Offset.adel x.1)⁻¹ • x.2) :=
    (Offset.continuous_adel.comp continuous_fst).inv.smul continuous_snd
  obtain ⟨N,hN⟩ := S.levels.exists_superset_of_isCompact
    ((m.compact.prod (S.levels.isCompact n)).image hc)
  filter_upwards [eventually_ge_atTop N] with i hi h hh g hg
  exact S.levels.subset hi (hN ⟨(g,h), ⟨subset_closure hg, hh⟩, rfl⟩)

lemma depth_small {d : ℝ} (h : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (n+1 : ℝ)⁻¹ ≤ d := by
  simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds h)

lemma anchored_of_close
    {q : l.Quake} {s : Bool} {x y : q.String s} {d : ℝ} {n : ℕ}
    (hy : y.Anchored d n)
    (h : Tags.String.Box (Tags.depth p (Scope.Quake.Grain p)) (fun _ => d) y x) :
    x.Anchored d n := by
  constructor
  · intro i
    obtain ⟨a,ha,w⟩ := hy.1 i
    exact ⟨a,ha,(h.symm.lat i).trans w⟩
  · intro i
    obtain ⟨a,ha,w⟩ := hy.2 i
    exact ⟨a,ha,(h.symm.aux i).trans w⟩

lemma Bunch.Ready.anchored {k : ℕ} {b : Bunch r k} (hb : b.Ready U A)
    (ahead : ∀ q : l.Quake, q.Ahead) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ i in U.f, ∀ x ∈ b.room t i,
      x.Tier n ∧ (x.string b.side).Anchored (n+1 : ℝ)⁻¹ n := by
  obtain ⟨N,d,hd,h⟩ := hb.centered
  filter_upwards [eventually_ge_atTop N, depth_small hd,
    eventually_all.mpr fun j => depth_small (mul_pos ht (hb.depths.pos j)),
    eventually_all.mpr fun a => expand_level (S := S) (b.mask a) N] with n hn le small level
  filter_upwards [h] with i hi
  rintro x ⟨a,w,hw,shell,g,hg,eq⟩
  obtain ⟨w',hw',tier,anch⟩ := hi a
  have : w' = w := Option.mem_unique hw' hw
  subst w'
  let z : (((r.v i).quake k).profile b.side).BoxIdx → ℝ := fun _ => (n+1 : ℝ)⁻¹
  have nat : Profile.Native (p : ℝ) z :=
    .const (by exact_mod_cast p.prop.one_lt.le) (by positivity)
  have box := ((ahead _).native b.side w x nat).mp (w.antitone_shell small shell)
  refine ⟨⟨?_,?_⟩, anchored_of_close (anch.mono le hn) box⟩
  · rw [← eq]
    exact level _ _ tier.label _ hg
  · intro s
    apply (bounded x n b.side s).mp
    exact (box.bounded_iff nat).mp ((tier.mono hn).bound b.side)

lemma Bouquet.Ready.anchored (hb : b.Ready U A)
    (ahead : ∀ q : l.Quake, q.Ahead) {t : ℝ} (ht : 0 < t) (pin) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ i in U.f, ∀ x ∈ b.domain A t pin i,
      r.Allows A n i x ∧ ∀ k, ((x.pair k).string (b.slot k).side).Anchored (n+1 : ℝ)⁻¹ n := by
  filter_upwards [eventually_all.mpr fun k : A.slots => (hb _ k.2).anchored ahead ht] with n hn
  filter_upwards [eventually_all.mpr hn] with i hi x hx
  exact ⟨⟨fun k => (hi k _ (hx.2 k).1).1, hx.1⟩, fun k => (hi k _ (hx.2 k).1).2⟩

/-! ### Dictionary to native depths

`q.Ahead` (field `native`) identifies `shell` at `outDepth` with the
native box test at the original depths. Here is confirmation that
these repeated depth coordinates always meet our weak inequalities.
For strict inequalities one can also use
`ClockData.Native.spreadAxes`.
-/

open Scope

lemma depths_native {q : l.Quake} {s : Bool} {d : (q.profile s).BoxIdx → ℝ}
    (hd : (q.profile s).Native p d) :
    Depths p (q.shape.order s) (q.outDepth s d) := by
  refine ⟨fun _ => hd.pos _, ?_, ?_⟩
  · intro i j hij u v
    let pos := (q.arr s).legEquiv.symm
    have pw : (q.shape.order s).Pairwise (fun i j => pos i < pos j) :=
      ((q.arr s).order_pairwise _).mpr (fun i j h => by simpa [pos] using h)
    exact hd.antitone (Fin.succ_lt_succ_iff.mpr (hij.apply pw)).le
  · intro i j u v
    refine le_trans ?_ (hd.cut.trans ?_)
    · exact hd.le_zero (((q.arr s).legEquiv.symm j).succ)
    · exact mul_le_mul_of_nonneg_left (hd.last_le (((q.arr s).legEquiv.symm i).succ))
        (by positivity)

end OAI.NumberTheory.Langlands.LatticeModifications.LocalRank
