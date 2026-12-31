module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Fair
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Shell

/-!
# A supply of shell samplers at the plaque roots

This assembles finite sampler stocks with shell-wise budgets. To run them at
a given wall Booth one must supply conditions `Ready` at the chosen widths:
they include putting a native detector on each shell, and
(on finding the potential low at a shell node) being able to probe the
potential through this point over the whole shell.

See `Stock.sold`. Quantifier order is important for scaling statements.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Filter Topology Set Shell

variable {J D : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
  {P : Plaques J D}
  {K : Type} [NontriviallyNormedField K] {r : ℕ}
  {R : Type} [Fintype R]

/-- The shell stock indexed by templates. -/
structure Stock (P : Plaques J D) (R : Type)
    (K : Type) [NontriviallyNormedField K] (r : ℕ) where
  plaque : R → PlaqueRoot P
  S : R → Shell r K
  /-- Deperfection order for the slice variables. -/
  p : R → ℕ
  /-- Common slope. -/
  q : ℝ

namespace Stock

variable (A : Stock P R K r)

/-- Calibrated bill. -/
def cost (wt : PlaqueRoot P → ℝ) : ℝ :=
  ∑ i, (A.S i).degree * (A.q / A.p i) ^ r * wt (A.plaque i)

variable (curve : Shell r K → (Node r K → ℝ) → Prop)

structure Fresh (fees : Tolls P) (ε ratio : ℝ) : Prop where
  q_pos : 0 < A.q
  weight {wt I} : fees wt I → ∀ i, 0 ≤ wt (A.plaque i)
  pay {wt I} : fees wt I → A.cost wt ≤ I
  supply : ∀ i, (A.S i).Supplies ε ratio (curve (A.S i))

section

omit [Fintype R]

/-- Calibrated detector. The scale is the detector probe polynomial order
relative to the native depth unit, typically a high power of p. -/
structure Detect (K : Type) (r : ℕ) extends Detector r K where
  scale : ℕ

variable (t : Vec r ℝ) (c d : ℝ) (T : R → Detect K r)

structure Runs (ratio : ℝ) : Prop where
  works (i) : (T i).Works (A.S i) t
  gap (i) : (T i).d - (T i).c = (T i).scale * (d - c)
  ratio' (i) : ratio * (T i).c < (T i).d
  dep (i) : (T i).n = A.p i * (T i).scale


variable {X : Type} [SMul J X] (B : Booth P X)
  (seat : R → Node r K → X)

/-- Profile and probing conditions at a label. -/
structure Charts (ξ : ℝ) (a : P.Stone) (u : X → ℝ) (F : Vec r ℝ → ℝ) : Prop where
  bounded : BddBelow (range u)
  shallow : F t ≤ (⨅ x, u x) + ξ / 2
  support (i) (y) (hy : y ∈ (A.S i).Ω) :
    ∀ b ≤ 0, (∀ k, t k + b ≤ y k) → A.q * b ≤ F y - F t
  access (e : R → Set J) (he : ∀ i, (A.plaque i).Meets a (e i)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ i, ∃ g ∈ e i, g ∈ (A.plaque i).occ a ∧ ∃ x, (A.S i).At t x ∧
      ∃ s ∈ B.ball (g • seat i x) d, u s < F t + δ
  read (i) (g) (hg : g ∈ (A.plaque i).occ a) (x) (hx : (A.S i).Has x) :
    ∀ s ∈ B.ball (g • seat i x) c, F (heights x.y) ≤ u s
  probe (i) (g) (hg : g ∈ (A.plaque i).occ a) (x) (hx : (A.S i).At t x)
      (s : X) (hs : s ∈ B.ball (g • seat i x) d) :
    ∃ f : Node r K → X, f x = s ∧
      (∀ z, (A.S i).Has z → f z ∈ B.ball (g • seat i z) d) ∧
      curve (A.S i) (fun z => u (f z) - F t)


structure Ready (ξ : ℝ) : Prop where
  nest : ∀ s, B.ball s d ⊆ B.ball s c
  close (i) (g : J) (x y) (hx : (A.S i).At t x) (hy : (A.S i).At t y) :
    (T i).Close x y → B.ball (g • seat i x) d = B.ball (g • seat i y) d
  safe (i a) : ∀ g ∈ (A.plaque i).occ a, ∀ x, (A.S i).At t x → B.safe a (g • seat i x) c
  profile : ∀ a b u, B.tape a b u → (∃ x, u x + ξ < b) →
    ∃ F, A.Charts curve t c d B seat ξ a u F

end

private structure Reserve (t : Vec r ℝ) (T : R → Detect K r)
    (ε j c d δ : ℝ) (i : R) (ps : List (Node r K)) : Prop where
  at' : ∀ x ∈ ps, (A.S i).At t x
  bound : j ^ r * ps.length ≤ (1 + ε) * (A.S i).degree * (A.q / A.p i)^r
  hit : ∀ x, (A.S i).At t x → ∃ y, (A.S i).At t y ∧ (T i).Close x y ∧
    ∀ v, curve (A.S i) v → (A.S i).Supports A.q t v → v y < δ →
      ∃ p ∈ ps, ∃ z, (A.S i).At t z ∧ (T i).Close p z ∧ v z < j * (d - c)

variable {A curve} {fees : Tolls P} {ε ratio ξ j : ℝ}
  {t : Vec r ℝ} {c d : ℝ} {T : R → Detect K r}

omit [Fintype R] in
private lemma Runs.scale_pos (hr : A.Runs t c d T ratio) (i : R) :
    (0 : ℝ) < (T i).scale := by
  have := (hr.works i).pos
  rw [hr.dep] at this
  have : 0 < (T i).scale := Nat.pos_of_ne_zero fun h => by simp [h] at this
  exact_mod_cast this

private def Stocked (A : Stock P R K r) (curve : Shell r K → (Node r K → ℝ) → Prop)
    (t : Vec r ℝ) (T : R → Detect K r) (ε j c d : ℝ) : Prop :=
  ∀ i, ∃ δ > 0, ∃ ps, A.Reserve curve t T ε j c d δ i ps

omit [Fintype R] in
private lemma stocked (hr : A.Runs t c d T ratio)
    (hl : ∀ i, (T i).HasList (A.S i) t ε (j / (T i).scale) A.q
      (fun v => curve (A.S i) v ∧ (A.S i).Supports A.q t v)) :
    A.Stocked curve t T ε j c d := by
  intro i
  have h := hr.scale_pos i
  obtain ⟨ps,hps,hb,δ,hδ,hh⟩ := hl i
  refine ⟨δ,hδ,ps,hps,?_,?_⟩
  · rw [hr.dep, Nat.cast_mul, div_mul_eq_div_div,
      div_pow,div_pow _ ((T i).scale : ℝ),
      div_mul_eq_mul_div,mul_div_assoc',div_le_div_iff_of_pos_right (pow_pos h r)] at hb
    exact hb
  intro x hx
  obtain ⟨y,hy,hxy,hy'⟩ := hh x hx
  refine ⟨_,hy,hxy,fun v hv hv' hv'' => ?_⟩
  simpa only [hr.gap, ← mul_assoc,div_mul_cancel₀ _ h.ne'] using hy' v ⟨hv,hv'⟩ hv''

/-- Team covers the stock, at least at the chosen testing widths. -/
structure Spaced (A : Stock P R K r) (t : Vec r ℝ) (ε : ℝ)
    {X : Type} (B : Booth P X) (seat : R → Node r K → X)
    (E : PatrolTeam P X) : Prop where
  roots (i) : A.plaque i ∈ E.roots
  feet (i) (x) : (A.S i).At t x → ∃ y ∈ E.feet, seat i x ∈ B.ball y E.depth
  budget : (1 + ε) * A.cost (fun _ => 1) ≤ E.budget

section Run

variable {X : Type} [SMul J X] {B : Booth P X} {seat : R → Node r K → X}

omit [Fintype R] in
private lemma find (hr : A.Ready curve t c d T B seat ξ)
    {a : P.Stone} {u : X → ℝ} {F : Vec r ℝ → ℝ}
    (h : A.Charts curve t c d B seat ξ a u F)
    {i : R} {δ : ℝ} {ps : List (Node r K)} (hs : A.Reserve curve t T ε j c d δ i ps)
    (hj : j * (d-c) < ξ / 2)
    {g : J} (hg : g ∈ (A.plaque i).occ a)
    {x} (hx : (A.S i).At t x)
    {s} (hm : s ∈ B.ball (g • seat i x) d) (hv : u s < F t + δ) :
    ∃ p ∈ ps,
      let v l := sInf (u '' B.ball (g • seat i p) l)
      v d < (⨅ x, u x) + ξ ∧ v d - v c < j * (d-c) := by
  obtain ⟨y,hy,hxy,hh⟩ := hs.hit _ hx
  rw [hr.close _ _ _ _ hx hy hxy] at hm
  obtain ⟨f,he,hf,hc⟩ := h.probe _ _ hg _ hy _ hm
  have hsupp : (A.S i).Supports A.q t (fun z => u (f z) - F t) :=
    fun z hz b hb hb' => (h.support _ _ hz.1.2 _ hb hb').trans
      (sub_le_sub (h.read _ _ hg _ hz _ (hr.nest _ (hf _ hz))) le_rfl)
  obtain ⟨p,hp,z,hz,hpz,hz'⟩ := hh _ hc hsupp (by rw [he]; linarith only [hv])
  refine ⟨p,hp,?_⟩
  have hp' := hs.at' _ hp
  have hzmem : f z ∈ B.ball (g • seat i p) d := by
    rw [hr.close _ _ _ _ hp' hz hpz]
    exact hf z hz.1
  intro v
  have hd : v d ≤ u (f z) :=
    csInf_le (h.bounded.mono (image_subset_range ..)) ⟨_,hzmem,rfl⟩
  have hcl : F t ≤ v c := by
    refine le_csInf ⟨_,_,hr.nest _ hzmem,rfl⟩ ?_
    rintro _ ⟨s,hs,rfl⟩
    exact hp'.2 ▸ (h.read _ _ hg _ hp'.1 s hs)
  constructor <;> linarith only [hd,hz',hcl,h.shallow,hj]

private lemma sell (hA : A.Fresh curve fees ε ratio)
    (hε : 0 < ε) (hs : A.Stocked curve t T ε j c d)
    (hj0 : 0 < j) (hj : j * (d-c) < ξ / 2)
    (hr : A.Ready curve t c d T B seat ξ)
    (E : PatrolTeam P X) (he : A.Spaced t ε B seat E) :
    B.Market E fees r ξ ε c d j := by
  classical
  choose δ hδ ps hs using hs
  let l i := ((ps i).map (seat i)).toFinset
  let L : Patrol P X := ⟨R,A.plaque,l⟩
  have count (w : PlaqueRoot P → ℝ) (hw : ∀ i, 0 ≤ w (A.plaque i)) :
      j ^ r * L.total w ≤ (1 + ε) * A.cost w := by
    change _ * ∑ i, (l i).card * w (A.plaque i) ≤ _
    rw [cost,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc (1+ε)]
    apply mul_le_mul_of_nonneg_right _ (hw _)
    refine le_trans ?_ (hs i).bound
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hj0.le r)
    have h : (l i).card ≤ (ps i).length := by
      simpa only [List.length_map] using List.toFinset_card_le ((ps i).map (seat i))
    exact_mod_cast h
  refine ⟨L,⟨he.roots,?_,(count _ (fun _ => zero_le_one)).trans he.budget⟩,
    (fun wt _ f => (count wt (hA.weight f)).trans (mul_le_mul_of_nonneg_left (hA.pay f) (by linarith))),
    ?_,?_⟩
  · intro i x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact he.feet _ _ ((hs i).at' y hy)
  · intro a i x hx g hg
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact hr.safe _ _ _ hg _ ((hs i).at' y hy)
  intro a b u hu hlo e he
  obtain ⟨F,hF⟩ := hr.profile _ _ _ hu hlo
  have small : ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ i, q < δ i :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hδ i))
  obtain ⟨q,hq,hq'⟩ := (small.and self_mem_nhdsWithin).exists
  obtain ⟨i,g,hg,hg',x,hx,s,hm,hv⟩ := hF.access e he q hq'
  obtain ⟨p,hp,hit⟩ := find hr hF (hs i) hj hg' hx hm (hv.trans (by gcongr; exact hq i))
  exact ⟨i,g,hg,hg',_,List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hp,rfl⟩),hit⟩

end Run

private lemma shrink {Z : Type} [TopologicalSpace Z]
    (U : Set Z) (hU : IsOpen U) (hne : U.Nonempty) (goal : R → Z → Prop)
    (step : ∀ i, ∀ V ⊆ U, IsOpen V → V.Nonempty →
      ∃ W ⊆ V, IsOpen W ∧ W.Nonempty ∧ ∀ z ∈ W, goal i z) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∀ i, ∀ z ∈ V, goal i z := by
  classical
  suffices h : ∀ s : Finset R,
      ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ ∀ i ∈ s, ∀ z ∈ V, goal i z by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,Subset.rfl,hU,hne,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨V,h,hV,hne,hg⟩ := ih
    obtain ⟨W,h',hW,hne',hg'⟩ := step i V h hV hne
    refine ⟨_,h'.trans h,hW,hne',?_⟩
    intro i' hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hg'
    exact fun _ hz => hg i' hi _ (h' hz)

private lemma tendsto_div {a : ℝ} (ha : 0 < a) :
    Tendsto (· / a) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).div_const a
  exact mem_of_superset self_mem_nhdsWithin fun _ h => div_pos h ha

/-- Assembly theorem for a stock. Choose sampling widths. Then choose detectors
(possibly based on some instance of world data). For every sufficiently small
slope test and *any* Booth where Ready and Spaced are met, there's a list serving the
whole Booth within budget. One application is for choosing sampler parameters
before knowing the precise tags on a scaled wall. -/
theorem sold (hA : A.Fresh curve fees ε ratio) (hε : 0 < ε) (hξ : 0 < ξ)
    (dense : Dense {t : Vec r ℝ | ∀ i, vg K (t i)})
    (U : Set (Vec r ℝ)) (hU : IsOpen U) (hne : U.Nonempty) (hΩ : ∀ i, U ⊆ (A.S i).Ω) :
    ∃ t ∈ U, (∀ i, vg K (t i)) ∧
      ∀ c d T, ∀ᶠ j in 𝓝[>] (0 : ℝ),
        A.Runs t c d T ratio →
        ∀ {X : Type} [SMul J X] (B : Booth P X) seat, A.Ready curve t c d T B seat ξ →
          ∀ E, A.Spaced t ε B seat E → B.Market E fees r ξ ε c d j := by
  obtain ⟨V,h,hV,hne',hg⟩ := shrink U hU hne
    (fun i t => (∀ k, vg K (t k)) →
      ∀ (D : Detector r K), D.Works (A.S i) t → ratio * D.c < D.d →
        ∀ q > 0, ∀ᶠ j in 𝓝[>] (0 : ℝ), D.HasList (A.S i) t ε j q
          (fun v => curve (A.S i) v ∧ (A.S i).Supports q t v))
    (fun i W h => hA.supply i W (h.trans (hΩ i)))
  obtain ⟨t,ht',ht⟩ := dense.inter_open_nonempty V hV hne'
  refine ⟨t,h ht',ht,?_⟩
  intro c d T
  by_cases hr : A.Runs t c d T ratio
  case neg => exact Eventually.of_forall fun _ h => (hr h).elim
  have small : ∀ᶠ j in 𝓝[>] (0 : ℝ), j * (d-c) < ξ / 2 :=
    mem_nhdsWithin_of_mem_nhds ((continuous_id'.mul continuous_const).continuousAt
      (gt_mem_nhds (by simpa using half_pos hξ)))
  have hs : ∀ᶠ j in 𝓝[>] (0 : ℝ), A.Stocked curve t T ε j c d :=
    Eventually.mono (eventually_all.mpr fun i => (tendsto_div (hr.scale_pos i)).eventually
      (hg i t ht' ht _ (hr.works i) (hr.ratio' i) _ hA.q_pos)) (fun _ => stocked hr)
  filter_upwards [hs,small,self_mem_nhdsWithin] with j hs hj hj0 _ X m B seat hB
  exact sell hA hε hs hj0 hj hB

end Stock
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
