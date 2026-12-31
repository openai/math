module

public import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.JetLogic
import OAI.NumberTheory.Langlands.Length.WinLength
import OAI.Combinatorics.Langlands.GapSup

/-!
# The sieve

A joint delayed equation in a local generic fiber and through every width.
Its point is the delay excess tends to zero per unit width at each raw index.
-/

open OAI.CategoryTheory.Langlands

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Filter Topology

variable {C : Ac.{0}} [GenericSeed.{0}] [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V W : FB C}

structure Sieve (V : FB C) where
  cut : Sb (gen C V)
  screen : ∀ d, Sb (win d V)
  equation : ∃ (W : FB C) (f : Mor V W), cut = ((gen C).map f).ker ∧
    ∀ d, screen d = ((win d).map f).ker

namespace Sieve

def equationOf (f : Mor V W) : Sieve V where
  cut := ((gen C).map f).ker
  screen d := ((win d).map f).ker
  equation := ⟨_, f, rfl, fun _ => rfl⟩

def closed (K : Sb (gen _ V)) : Sieve V where
  cut := K
  screen d := genRed d K
  equation := by
    obtain ⟨_, _, _, f, hf, rfl⟩ := gen_lift_cut K
    rw [hf.gen.exact.range]
    exact ⟨_, f, rfl, genRed_ker hf.epi⟩

def pull (f : Mor V W) (s : Sieve W) : Sieve V where
  cut := ((gen C).map f).pull s.cut
  screen d := ((win d).map f).pull (s.screen d)
  equation := by
    obtain ⟨_,g,h,h'⟩ := s.equation
    exact ⟨_, f ≫ₐ g, by rw [h, AF.map_seq, Mor.ker_seq],
      fun d => by rw [h' d, AF.map_seq, Mor.ker_seq]⟩

omit [GenericSeed] in
private theorem pair_ker {A B : Ac} [Abel B] (F : AF A B) {X Y Z : A}
    (f : Mor X Y) (g : Mor X Z) :
    (F.map (bip.lift f g)).ker = (F.map f).ker ⊓ (F.map g).ker := by
  ext x
  simp only [Mor.mem_ker, Sb.mem_inf]
  constructor
  · intro h
    constructor
    · rw [← bip.lift_fst f g, AF.map_seq, Mor.seq_apply, h, Mor.map_zero]
    · rw [← bip.lift_snd f g, AF.map_seq, Mor.seq_apply, h, Mor.map_zero]
  · rintro ⟨h,g⟩
    simp only [bip.lift, AF.map_add, AF.map_seq, Mor.add_apply, Mor.seq_apply,
      h, g, Mor.map_zero, add_zero]

def meet (s t : Sieve V) : Sieve V where
  cut := s.cut ⊓ t.cut
  screen d := s.screen d ⊓ t.screen d
  equation := by
    obtain ⟨_, f, hf, hf'⟩ := s.equation
    obtain ⟨_, g, hg, hg'⟩ := t.equation
    exact ⟨_, bip.lift f g, by rw [hf, hg, pair_ker],
      fun d => by rw [hf' d, hg' d, pair_ker]⟩

def joint {ι : Type*} (ss : Finset ι) (s : ι → Sieve V) : Sieve V where
  cut := ss.inf fun i => (s i).cut
  screen d := ss.inf fun i => (s i).screen d
  equation := by
    classical
    induction ss using Finset.induction with
    | empty =>
      rw [Finset.inf_empty]
      obtain ⟨W,f,h,h'⟩ := (closed (⊤ : Sb (gen _ V))).equation
      exact ⟨W,f,h, fun d => by rw [Finset.inf_empty, ← h' d]; exact (genRed_top d).symm⟩
    | @insert i ss _ ih =>
      simp only [Finset.inf_insert]
      exact (meet (s i) ⟨_, _, ih⟩).equation

theorem subsumes (s : Sieve V) (d : ℝ) : genRed d s.cut ≤ s.screen d := by
  obtain ⟨_, f, h, h'⟩ := s.equation
  rw [h, h', ← Mor.pull_bot]
  refine (genRed_le_pull _ _ _).trans ?_
  rw [genRed_bot, Mor.pull_bot]

theorem screen_limit (s : Sieve V) :
    Tendsto (fun d => rk (s.screen d) / d) atTop (𝓝 (rk s.cut)) := by
  obtain ⟨_, f, h, h'⟩ := s.equation
  rw [h, Sb.rk_eq, eq_sub_of_add_eq ((len _).ker_add_rk _)]
  refine (tendsto_const_nhds.sub (tendsto_gen_rank f)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  rw [h' d, Sb.rk_eq, eq_sub_of_add_eq ((len _).ker_add_rk _), len_gen, sub_div,
    Length.win_eq _ _ d, max_eq_left hd.le, mul_div_cancel_left₀ _ hd.ne']

end Sieve
end OAI.NumberTheory.Langlands.LatticeModifications
end
end

/-!
# Two-sided test for a point sieve

`Safe` comes from deep detector fees (and ordinary validity),
`LeanScreen` from shallow masked coupons.
Unlike a one-window kernel comparison, we use *arbitrarily deep* displacements
to pay all delays, yielding specialization to an arithmetic cut with individual
DeepStrong coverage. We also run the *fixed* mask at arbitrarily small scales
(before microscopic speed) on the shallow side.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Topology

section

variable {C : Ac.{0}} [GenericSeed.{0}] [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V W : FB C}

theorem Sieve.limit_gap (s : Sieve V) :
    Tendsto (fun d => gap (s.screen d) (genRed d s.cut) / d) atTop (𝓝 0) := by
  rw [← sub_self (rk s.cut)]
  apply (s.screen_limit.sub tendsto_const_nhds).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with d hd
  rw [gap, inf_eq_right.mpr (s.subsumes d), PointJob.weight s.cut hd.le,
    sub_div, mul_div_cancel_left₀ _ hd.ne']

end

namespace PointJob

open Combinatorics.Langlands

variable {I : Type*} [GenericSeed.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {V : ∀ i, FB (C i)}
variable (P : PointJob C V) (U : UFrame I) (v : ℝ) (s : ∀ i, Sieve (V i))

/-- Deep side (all D bounded below). -/
def Safe : Prop :=
  ∀ b > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in U.f, ∀ D ≥ b, ∀ r ∈ P.box i D,
    gap (genRed (v*D) r) ((s i).screen _) ≤ ε * P.mass i * D

/-- Shallow side, allowing a design-accuracy error (global units). -/
def LeanScreen (η : ℝ) : Prop :=
  ∀ b > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in U.f, ∀ d ≥ b,
    rk ((s i).screen d) ≤ d * ((P.r v + η + ε) * P.unit i)

variable {P U v s}

/-- The deep inequalities alone yield strong coverage, regardless of delays. -/
theorem strong_sieve (s : ∀ i, Sieve (V i)) (p : P.Positive U) (a : 0 < v)
    (h : ∀ ε > (0:ℝ), ∀ᶠ i in U.f, ∀ᶠ D in atTop, ∀ r ∈ P.box i D,
      gap (genRed (v*D) r) ((s i).screen _) ≤ ε * P.mass i * D) :
    P.Strong U v (fun i => (s i).cut) := by
  intro ε hε
  filter_upwards [p, h (ε/2) (by positivity)] with i pi hi
  have m := pi.1
  have r := ((s i).limit_gap.comp (tendsto_id.const_mul_atTop a)).eventually
    (gt_mem_nhds (show 0 < ε/2*P.mass i/v by positivity))
  filter_upwards [eventually_ge_atTop (1:ℝ), r, hi] with D hD hk hx' x hx
  have g := (div_lt_iff₀ (show 0 < v*D by positivity)).mp hk
  refine (gap_triangle ..).trans <| (add_le_add (hx' x hx) g.le).trans_eq ?_
  field_simp; ring

theorem Safe.strong (h : P.Safe U v s) (p : P.Positive U) (a : 0 < v) :
    P.Strong U v (fun i => (s i).cut) :=
  strong_sieve s p a fun ε hε => (h 1 one_pos ε hε).mono fun _ hi =>
    (eventually_ge_atTop _).mono fun D hD => hi D hD

theorem LeanScreen.small {η} (k : P.LeanScreen U v s η) :
    P.Small U v (fun i => (s i).cut) η := by
  intro ε hε
  filter_upwards [k 1 one_pos ε hε] with i hi
  have t := (rk_mono ((s i).subsumes 1)).trans (hi 1 le_rfl)
  rwa [weight _ (by norm_num), one_mul, one_mul] at t

theorem Safe.captures {η} (h : P.Safe U v s) (k : P.LeanScreen U v s η)
    (p : P.Positive U) (a : 0 < v) (f : P.Full U v) :
    P.Captures U v (fun i => (s i).cut) η := by
  intro b hb B hB ε hε
  have j := (h.strong p a).deep
  let δ := ε / 4 / v
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [j.margin j f δ hd, h b hb (ε/2/B) (by positivity),
    k (v*b) (by positivity) δ hd] with i lo safe thin D hD S hS
  rw [gap_self, sub_nonneg] at lo
  have hdD : 0 < D := hb.trans_le hD
  have c : gap (bid (v*D) S) ((s i).screen _) ≤ ε / 2 * P.unit i * D := calc
    _ ≤ ∑ _s ∈ S, ε / 2 / B * P.mass i * D :=
      (gap_sup_left ..).trans (Finset.sum_le_sum fun s hs => safe D hD _ (hS.1 hs))
    _ = (S.card * P.mass i) * (ε/2/B*D) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ B * P.unit i * (ε/2/B*D) := mul_le_mul_of_nonneg_right hS.2 (by positivity)
    _ = _ := by field_simp
  have t := (sub_le_sub (thin _ (mul_le_mul_of_nonneg_left hD a.le))
    (mul_le_mul_of_nonneg_left lo (show 0 ≤ v*D by positivity)))
  rw [← weight _ (by positivity), ← inf_eq_right.mpr ((s i).subsumes _)] at t
  refine (gap_triangle _ ((s i).screen _) _).trans <| (add_le_add c t).trans_eq ?_
  unfold δ
  field_simp; ring

section Delete

variable {W : ∀ i, FB (C i)}

/-- A deletion (after padding the larger register compatibly) delivering offers in the
smaller register via each corresponding larger offer, in sample units. -/
structure Delivers (P : PointJob C V) (Q : PointJob C W) (U : UFrame I) (v : ℝ)
    (g : ∀ i, Mor (V i) (W i)) : Prop where
  mass : P.mass = Q.mass
  unit : P.unit = Q.unit
  r : P.r v = Q.r v
  gives : ∀ b > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in U.f, ∀ D ≥ b, ∀ r ∈ Q.box i D,
    ∃ l ∈ P.box i D, gap (genRed (v*D) r)
      (((win _).map (g i)).push (genRed _ l)) ≤ ε * P.mass i * D

variable {Q : PointJob C W} {g : ∀ i, Mor (V i) (W i)}
  {K : ∀ i, Sb (gen _ (V i))}

private theorem gap_increment {d : ℝ} {i}
    (g : Mor (V i) (W i)) (X : Sb (win d (V i))) (Y : Sb (win d (W i))) (A : Sb (gen _ (V i))) :
    gap Y (genRed d (((gen _).map g).push A)) ≤
      gap Y (((win d).map g).push X) + gap X (genRed d A) :=
  (gap_triangle ..).trans <| add_le_add le_rfl <|
    (gap_anti_right (push_genRed_le d A g) _).trans (Mor.gap_push ..)

theorem Delivers.strong (d : P.Delivers Q U v g) (k : P.Strong U v K) :
    Q.Strong U v (fun i => ((gen _).map (g i)).push (K i)) := by
  intro ε hε
  have hh : 0 < ε/2 := by positivity
  filter_upwards [k _ hh, d.gives 1 one_pos _ hh] with i hk hd
  filter_upwards [hk, eventually_ge_atTop (1:ℝ)] with D hs hD r hr
  obtain ⟨l,hl,he⟩ := hd D hD r hr
  refine (gap_increment ..).trans <| (add_le_add he (hs l hl)).trans_eq ?_
  rw [d.mass]; ring

theorem Delivers.small {η} (d : P.Delivers Q U v g) (k : P.Small U v K η) :
    Q.Small U v (fun i => ((gen _).map (g i)).push (K i)) η := by
  intro ε hε
  filter_upwards [k ε hε] with i hi
  rw [← d.r, ← d.unit]
  exact (Length.sb_push_le (len _) ..).trans hi

theorem Delivers.captures {η} (d : P.Delivers Q U v g) (p : P.Positive U)
    (k : P.Captures U v K η) :
    Q.Captures U v (fun i => ((gen _).map (g i)).push (K i)) η := by
  classical
  intro b hb B hB ε hε
  filter_upwards [p, d.gives b hb (ε/2/B) (by positivity),
    k b hb B hB (ε/2) (by positivity)] with i pi hi hk D hD S hS
  have hbD := hb.trans_le hD
  choose! f hf he using hi D hD
  let T := S.image f
  have hs' := hS.2
  rw [← d.mass, ← d.unit] at hs'
  have t : P.Offers i D B T := by
    constructor
    · intro l hl
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hl
      exact hf _ (hS.1 hr)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le) pi.1.le).trans hs'
  have cost : gap (bid (v*D) S) (((win _).map (g i)).push (bid _ T)) ≤
      ε/2 * P.unit i * D := calc
    _ ≤ ∑ _s ∈ S, ε / 2 / B * P.mass i * D :=
      (gap_sup_left ..).trans <| Finset.sum_le_sum fun s hs =>
        (gap_anti_right (Mor.push_mono _ (Finset.le_sup <| Finset.mem_image_of_mem f hs)) _
        ).trans (he _ (hS.1 hs))
    _ = (S.card * P.mass i) * (ε/2/B*D) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ B * P.unit i * (ε/2/B*D) := mul_le_mul_of_nonneg_right hs' (by positivity)
    _ = _ := by field_simp
  refine (gap_increment ..).trans <| (add_le_add cost (hk D hD T t)).trans_eq ?_
  rw [d.unit]; ring

end Delete

variable {K L : ∀ i, Sb (gen _ (V i))}

theorem Strong.inf (k : P.Strong U v K) (l : P.Strong U v L)
    (p : P.Positive U) (a : 0 < v) :
    P.Strong U v (fun i => K i ⊓ L i) := by
  refine strong_sieve (fun i => (Sieve.closed (K i)).meet (Sieve.closed (L i))) p a ?_
  intro ε hε
  have hh : 0 < ε/2 := by positivity
  filter_upwards [k _ hh,l _ hh] with i hk hl
  filter_upwards [hk,hl] with D kd ld r hr
  exact (gap_inf₂_right ..).trans <| (add_le_add (kd r hr) (ld r hr)).trans_eq (by ring)

theorem Strong.like (k : P.Strong U v K) (a : 0 < v)
    (h : ∀ ε > (0:ℝ), ∀ᶠ i in U.f, gap (K i) (L i) ≤ ε * P.mass i) :
    P.Strong U v L := by
  intro ε hε
  filter_upwards [k (ε/2) (by positivity), h (ε/2/v) (by positivity)] with i hk hd
  filter_upwards [eventually_ge_atTop (0:ℝ), hk] with D hD kd r hr
  have e := mul_nonneg a.le hD
  refine (gap_triangle ..).trans <| (add_le_add (kd r hr)
    ((scaledGap _ _ e).trans (mul_le_mul_of_nonneg_left hd e))).trans_eq ?_
  field_simp; ring

theorem Small.mono {η} (k : P.Small U v K η) (h : ∀ᶠ i in U.f, L i ≤ K i) :
    P.Small U v L η := by
  intro ε hε
  filter_upwards [k ε hε,h] with i hk hl
  exact (rk_mono hl).trans hk
