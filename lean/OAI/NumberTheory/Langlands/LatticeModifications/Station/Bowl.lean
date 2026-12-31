module

public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Polish
public import OAI.NumberTheory.Langlands.LatticeModifications.Flaps

import OAI.NumberTheory.Langlands.LatticeModifications.Strict
import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Port.WingTable
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# Offset samples for a gem

Apply the arch meshes twice: for lower cost the original footprint,
for upper cost the slightly larger rim. Shared through any reserve,
independent of assay and of the tape of extras.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Station

open CategoryTheory.Langlands
open Filter FieldSetup ArchGrid Real

private lemma rim_side (x : Chip) (m : Micro) : Wide x m (x.rim m) := by
  refine ⟨(Seed.Port.chip_side x m).1.trans (Chip.side_le_rim ..), ?_⟩
  exact le_max_of_le_right (mul_le_mul_of_nonneg_right
    (by linarith [x.eta_le_one m]) (x.side_pos m).le)

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {U : UFrame I}
  (f : Fleet R p) (r : Station I l y) (A : Badges)

abbrev bead (q : Gears) (i : I) (b : Badge) :=
  factor q (r.x b) (r.micro i b) (r.sideLen i b)

abbrev glint (P : Reserve) (i : I) (b : Badge) :=
  (P.bits b).quota (r.micro i b) ((r.s i).score b)

abbrev prong {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    (D : Vox R p C) (P : Reserve) (i : I) (x : r.poses A i) (b : A)
    (g : Offset S.n F) :=
  let s := (r.s i).side b.val.col
  let t := (r.s i).color b.val.col
  let y := x.pair ⟨b.val.slot,Finset.mem_image_of_mem _ b.2⟩
  D.chip (r.x b) (P.bits b) (((y.site s).offset g).songs t (r.micro i b)) ((r.s i).score b)

structure Bowl (n : ℕ) (k ε : ℝ) (i : I) (b : A) (ω : Finset (Offset S.n F)) : Prop where
  mem (g) : g ∈ ω → g ∈ (S.chartAt (r.x b).style).cube (r.sideLen i b)
  size : ω.card ≤ k * r.bead (f.gears S.chassis) i b
  both {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C]
      (D : Vox R p C) (hD : f.has D) (P : Reserve)
      (x : r.poses A i) (hx : x.Tier n) :
    let u := r.prong A D P i x b
    let w := r.glint P i b
    let B := r.bead (f.gears S.chassis) i b

    Seed.Fills (fun g : ω => u g.val) ((1-ε) * B * w) ∧
    ∃ z, rk z ≤ (1+ε) * B * w ∧
      ∀ g ∈ (S.chartAt (r.x b).style).cube ((r.x b).rim (r.micro i b)), gap (u g) z ≤ ε * w

open _root_.Topology
omit [GenericKit] in
private lemma rim_overhead {m : I → Micro} (hm : BigMicro U m) (x : Chip)
    (q : Gears) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, (1+ε/2) * factor q x (m i) (x.rim (m i)) ≤
      (1+ε) * factor q x (m i) (x.side (m i)) := by
  have h := ((((hm.eta x).const_add 1).pow q.g).const_mul (1+ε/2))
  filter_upwards [h.eventually (ge_mem_nhds (a := 1+ε) (by simp; linarith))] with i hi
  change (1+ε/2) * _ ≤ _ at hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (factor_pos _ _ _ (x.side_pos _)).le)
  simp only [factor, Chip.rim, mul_pow]
  exact le_of_eq (by ring)

variable {f r A}

private lemma make (hf : f.Flaps l) (hr : r.Valid U A) (b : A)
    {ε : ℝ} (he : 0 < ε) :
    ∃ k, ∀ n, ∀ᶠ i in U.f, ∃ ω, Bowl f r A n k ε i b ω := by
  obtain ⟨k,_,low⟩ := hf (r.x b) ε he
  obtain ⟨_,_,high⟩ := hf (r.x b) (ε/2) (half_pos he)
  obtain ⟨B,hB⟩ := ((hr.s.color b b.2).norm.max (hr.s.score b b.2).abs).isBoundedUnder_le
  have hb := hr.flight.big b b.2
  have hm : Tendsto (fun i => r.micro i b) U.f (comap Micro.M atTop) :=
    tendsto_comap_iff.mpr hb
  refine ⟨k, fun n => ?_⟩
  filter_upwards [hm.eventually (low n B),hm.eventually (high n B),
    rim_overhead hb (r.x b) (f.gears S.chassis) he,
    hr.keeps_strict,hB] with i lo hi bill strict hB
  obtain ⟨ω,mem,size,lw⟩ := lo _ (Seed.Port.chip_side _ _)
  obtain ⟨_,_,_,up⟩ := hi _ (rim_side _ _)
  refine ⟨ω,mem,size,?_⟩
  intro C _ _ _ _ _ _ _ D hD P x hx
  let y := x.pair ⟨b.val.slot, Finset.mem_image_of_mem _ b.2⟩
  change max ‖(r.s i).color b.val.col‖ |(r.s i).score b| ≤ B at hB
  obtain ⟨hb1,hb2⟩ := max_le_iff.mp hB
  constructor
  · intro H hH
    refine le_trans ?_ (congrArg rk (Finset.sup_attach ω
      (fun g => genRed H (r.prong A D P i x b g)))).ge
    exact (lw D hD y (hx _) _ _ (subset_closure (strict b b.2)) hb1 _ hb2).chip
      (P.bits b) rfl hH
  · obtain ⟨z,hz,fine⟩ :=
      (up D hD y (hx _) _ _ (subset_closure (strict b b.2)) hb1 _ hb2).cover (P.bits b) rfl
    have h0 := (TrimBits.quota_pos (P.bits b) (r.micro i b) ((r.s i).score b)).le
    exact ⟨z,hz.trans (mul_le_mul_of_nonneg_right bill h0),fun g hg => (fine g hg).trans
      (mul_le_mul_of_nonneg_right (half_le_self he.le) h0)⟩

variable (f r A U)

structure Settings (δ : ℝ) where
  ε : ℝ
  pos : 0 < ε
  lt : ε < 1
  over : (1+ε) ^ A.card ≤ 1+δ
  under : 1-δ ≤ (1-ε) ^ A.card
  total : ε * A.card ≤ δ
  k : A → ℝ
  ω : I → A → Finset (Offset S.n F)
  good (n : ℕ) : ∀ᶠ i in U.f, ∀ b : A, Bowl f r A n (k b) ε i b (ω i b)

variable {f r A U}

theorem set_up [U.CI] (hf : f.Flaps l) (hr : r.Valid U A) {δ : ℝ} (hd : 0 < δ) :
    Nonempty (Settings U f r A δ) := by
  let g : ℝ → ℝ × ℝ × ℝ := fun x => ((1+x)^A.card,(1-x)^A.card,x*A.card)
  have hg : Continuous g := by unfold g; fun_prop
  have e : ∀ᶠ x in 𝓝[>] (0:ℝ), (g x).1 ≤ 1+δ ∧ 1-δ ≤ (g x).2.1 ∧ (g x).2.2 ≤ δ :=
    (hg.fst.continuousWithinAt.eventually (ge_mem_nhds (by simp [g,hd]))).and
      ((hg.snd.fst.continuousWithinAt.eventually (le_mem_nhds (by simp [g,hd]))).and
      (hg.snd.snd.continuousWithinAt.eventually (ge_mem_nhds (by simp [g,hd]))))

  obtain ⟨ε,⟨he0,he1⟩,ho,hu,ht⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and e).exists
  choose k hk using fun b => make hf hr b he0
  obtain ⟨t,ht',h⟩ := U.diagonal (fun n => eventually_all.mpr (fun b => hk b n))
  refine ⟨ε,he0,he1,ho,hu,ht,k,fun i b =>
    Classical.epsilon (Bowl f r A (t i) (k b) ε i b),fun n => ?_⟩
  filter_upwards [ht'.eventually (eventually_ge_atTop n),h] with i hi hm b
  have high := Classical.epsilon_spec (hm _ le_rfl b)
  exact ⟨high.mem,high.size,fun D hD P x hx => high.both D hD P x (hx.mono hi)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Station
