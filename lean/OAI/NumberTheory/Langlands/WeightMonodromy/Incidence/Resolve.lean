module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Edge
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.SquareBasic
import OAI.NumberTheory.Langlands.RankAdapters
import OAI.NumberTheory.Langlands.BandGrid
/-!
# Resolving an incidence square

* Fine grid. Criterion by total rank for the square and age compatibility.
* Coarsening. Preserve the tolerance on the nose. This is useful in
  sparse applications, where we want coefficient one on a detection loss.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Finset Function Restr

section

variable {V A G L ι κ : Type}
  {W : World V A G} {lab : G → L}
  {Q : Meshed L ι} {U : Meshed L κ} {p : Q.Vert → U.Vert}

/-- All vertex masks short. -/
def Short (W : World V A G) (lab : G → L) (U : Meshed L κ) : Prop :=
  ∀ z, W.Short (mask lab U z)

lemma UniformLabels.short (h : UniformLabels lab) (hu : U.Good) (hf : U.Fine W.span) :
    Short W lab U := fun z =>
  (h.span_mask hu z).trans_le (hf.seg_span z)

namespace Meshed.Refines

variable (h : Q.Refines U p)
include h

lemma lowOrd (d : ℝ) : Q.lowOrd d = U.lowOrd d := by rw [h.side]

lemma highOrd (H : ℝ) : Q.highOrd H = U.highOrd H := by rw [h.side]

lemma mask_le (z : Q.Vert) :
    mask lab Q z ≤ mask lab U (p z) :=
  mask_mono (h.le z) (h.label z)

lemma group_mask [Fintype ι] [DecidableEq U.Vert] (lab : G → L) (z : U.Vert) :
    ({i | p i = z} : Finset Q.Vert).sup (mask lab Q) = mask lab U z := by
  apply le_antisymm (Finset.sup_le fun i hi => (mem_filter.mp hi).2 ▸ h.mask_le i)
  rintro ⟨s,g⟩ ⟨hs, hg⟩
  obtain ⟨l, rfl, hl⟩ := h.cover hs
  exact Band.mem_finset_sup.mpr ⟨l, by simp, hl, hg.trans (h.label l).symm⟩

variable [Fintype V] [Fintype A]
  {C : Ac} [Abel C] [Measured C]
  {D : Diagram C V A G} (hd : D.Valid W)
  {x : A → ℝ} {a t : V → ℝ} (hx : 0 ≤ width x)
  (hu : Short W lab U) {w : ℝ} (hw : 0 ≤ w)
include hd hx hu hw

lemma vertex_le (z : Q.Vert) :
    vertex D W x a lab w Q t z ≤ vertex D W x a lab w U t (p z) :=
  hd.row_mono hx hw le_rfl (h.mask_le _) (hu _) le_rfl

lemma vertex_group_le [Fintype ι] :
    groupSup p (vertex D W x a lab w Q t) ≤ vertex D W x a lab w U t :=
  fun _ => (groupSup_le_iff ..).mpr fun i hi => hi ▸ h.vertex_le hd hx hu hw i

lemma vertex_group [Fintype ι] (ht : ∀ v, 0 < t v → v ∈ W.ordinary) :
    groupSup p (vertex D W x a lab w Q t) = vertex D W x a lab w U t := by
  classical
  apply le_antisymm (h.vertex_group_le hd hx hu hw)
  intro z
  apply hd.row_le hx
  intro v hv
  have he := h.group_mask lab z
  refine hd.ray_cover_le (ht _ hv) hx hw (hu z) he.ge
    (fun i _ => shorter (hu _) (h.mask_le _)) ?_
  intro i hi
  rw [← (mem_filter.mp hi).2]
  exact (ray_le_row ..).trans (le_groupSup p (vertex D W x a lab w Q t) i)

lemma vertex_sup [Fintype ι] [Fintype κ] (ht : ∀ v, 0 < t v → v ∈ W.ordinary) :
    univ.sup (vertex D W x a lab w Q t) = univ.sup (vertex D W x a lab w U t) := by
  rw [← h.vertex_group hd hx hu hw ht, univ_sup_groupSup]

end Meshed.Refines
end

variable {V A G L : Type} [Fintype V] [Fintype A] {C : Ac} [Abel C] [Measured C]
variable (D : Diagram C V A G) (W : World V A G) (lab : G → L)
variable (P : Route V L) (x : A → ℝ) (a t b : V → ℝ)
variable {ι κ : Type} [Fintype ι] [Fintype κ] (Q : Meshed L ι) (U : Meshed L κ)

/-- RR marginal estimates. -/
structure Margins (e : ℝ) : Prop where
  left (s) : rk (s.sup ((atlas D W lab P x a t b).low Q)) ≤
    ∑ z ∈ s, Q.lowMass P.vol z + e
  right (s) : rk (s.sup ((atlas D W lab P x a t b).high U)) ≤
    ∑ z ∈ s, U.highMass P.vol z + e
  age {r : ℝ} : r ∈ Set.Icc (0 : ℝ) 1 →
    rk (univ.sup (vertex D W x a lab (r * U.highOrd P.H) U b)) ≤ r * P.vol + e
/-- Bright edges: low total weight, high total rank. -/
structure Bright (δ e : ℝ) : Prop where
  total : ∑ z, uncurry (P.weight Q U) z ≤ P.vol + e
  detect : P.vol - δ ≤ rk (univ.sup (uncurry (edge D W x a lab P Q U)))

variable {D W lab P x a t b Q U} {δ ε e : ℝ}

namespace Contact

variable [Finite G] [Finite L] (c : Contact D W x lab P Q U)
include c

lemma square
    (vol : (len C).sb (⊤ : Sb (D.box x a)) = P.vol)
    (ht : 0 ≤ t)
    (ht' : P.Covers Q.toSide U.toSide t)
    (hb : P.Covers Q.toSide U.toSide b)
    (hm : Margins D W lab P x a t b Q U e)
    (hr : Bright D W lab P x a Q U δ e) (he : δ + e ≤ ε) :
    let A := atlas D W lab P x a t b
    Square (len C).sb (A.low Q) (Q.lowMass P.vol) (A.high U) (U.highMass P.vol)
      (A.edge Q U) (P.weight Q U) ε :=
  Square.of_upper_bound (len C).isRank
    (fun z => (c.low.lowMass_pos c.vol_pos z).le)
    (fun h => (c.high.highMass_pos c.vol_pos h).le)
    (by rw [c.low.sum_lowMass, vol]) (by rw [c.high.sum_highMass, vol])
    hm.left hm.right c.edge_rank (c.edge_left ht' ht) (c.edge_right hb)
    (by rw [vol]; exact hr.total) (by rw [vol]; exact hr.detect) he

private lemma cut_detect (hr : Bright D W lab P x a Q U δ e)
    (he : 0 ≤ e) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    r * P.vol - (δ + e) ≤
      rk (univ.sup (uncurry (cutEdge D W x a lab P Q U r))) := by
  let X := uncurry (edge D W x a lab P Q U)
  let Y := uncurry (cutEdge D W x a lab P Q U r)
  have hg : gap (univ.sup X) (univ.sup Y) ≤ (1-r) * (P.vol + e) := by
    refine (gap_finset_sup_sup_le ..).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_left hr.total (sub_nonneg.mpr hr₁)))
    rw [mul_sum]
    exact sum_le_sum fun z _ => c.cut_gap hr₀ hr₁ z.1 z.2
  change _ ≤ rk (univ.sup Y)
  rw [gap] at hg
  linarith only [hg, show P.vol - δ ≤ rk (univ.sup X) from hr.detect,
    show rk (univ.sup X ⊓ univ.sup Y) ≤ rk (univ.sup Y) from
      (len C).isRank.mono inf_le_right,
    mul_nonneg hr₀ he]

lemma growing
    (vol : (len C).sb (⊤ : Sb (D.box x a)) = P.vol)
    (cut : P.LowCut Q U)
    (ht : 0 ≤ t)
    (ht' : P.Covers Q.toSide U.toSide t)
    (hb : P.Covers Q.toSide U.toSide b)
    (hm : Margins D W lab P x a t b Q U e)
    (hr : Bright D W lab P x a Q U δ e)
    (he : δ + e + Q.lowOrd P.d / U.highOrd P.H * P.vol ≤ ε) :
    GrowingSquare D W lab P x a t b Q U ε := by
  let ρ := Q.lowOrd P.d / U.highOrd P.H
  have hu := c.high.highOrd_pos c.H_pos
  have hρ : 0 ≤ ρ := (div_pos c.ord_pos hu).le
  have he₀ : 0 ≤ e := by
    have g := hm.left ∅
    simpa only [sup_empty, Sb.rk_bot, sum_empty, zero_add] using g
  have hδε : δ + e ≤ ε := le_trans (le_add_of_nonneg_right
    (mul_nonneg hρ c.vol_pos.le)) he
  have heε : e ≤ ε := by
    have hp : P.vol - δ ≤ P.vol := hr.detect.trans ((len C).isRank.mono le_top |>.trans_eq vol)
    linarith only [hp, hδε]
  refine ⟨edge D W x a lab P Q U, ?_, ?_⟩
  · rw [cut.overlapWeight c.low]
    exact c.square vol ht ht' hb hm hr hδε
  intro s hs
  refine ⟨(hm.age hs).trans (by gcongr), ?_⟩
  let r := max 0 (s - ρ)
  have hr₀ : 0 ≤ r := le_max_left ..
  have hrs : s - ρ ≤ r := le_max_right ..
  have hr₁ : r ≤ 1 := max_le zero_le_one ((sub_le_self _ hρ).trans hs.2)
  have g (hr' : 0 < r) : r * (U.highOrd P.H - Q.lowOrd P.d) ≤
      s * U.highOrd P.H - Q.lowOrd P.d := by
    have heq : r = s - ρ := ((max_choice _ _).resolve_left hr'.ne')
    calc
      _ ≤ r * U.highOrd P.H := mul_le_mul_of_nonneg_left (sub_le_self _ c.ord_pos.le) hr₀
      _ = _ := by rw [heq, sub_mul, show ρ * _ = _ from div_mul_cancel₀ _ hu.ne']
  have k : s * P.vol - ε ≤ r * P.vol - (δ + e) := by
    change δ + e + ρ * P.vol ≤ ε at he
    linarith only [he, mul_le_mul_of_nonneg_right hrs c.vol_pos.le]
  refine (k.trans (c.cut_detect hr he₀ hr₀ hr₁)).trans ((len C).isRank.mono ?_)
  exact Finset.sup_le fun z _ =>
    le_sup_of_le (mem_univ z.2) (le_sup_of_le (mem_univ z.1) (le_inf
      (c.cut_le hr₁ z.1 z.2) (c.cut_right hb hr₀ hr₁ g z.1 z.2)))

end Contact

omit [Fintype A] in
lemma GrowingSquare.coarseSquare (h : GrowingSquare D W lab P x a t b Q U ε) :
    (atlas D W lab P x a t b).CoarseSquare P (len C).sb Q U ε :=
  let ⟨E, hE, _⟩ := h
  ⟨E, hE⟩

lemma Balanced.inflate {S I : Type*} [Lattice S] [BoundedOrder S] [Fintype I]
    {r : S → ℝ} {V V' : I → S} {m : I → ℝ} (h : Balanced r V m ε)
    (hr : IsRank r) (hle : V ≤ V')
    (hu : ∀ s : Finset I, r (s.sup V') ≤ ∑ i ∈ s, m i + ε) :
    Balanced r V' m ε where
  nonneg := h.nonneg
  total := h.total
  error s := by
    have he := (abs_le.mp (h.error s)).1
    have hl : r (s.sup V) ≤ r (s.sup V') := hr.mono (sup_mono_fun fun i _ => hle i)
    rw [abs_le]
    constructor <;> linarith only [he, hl, hu s]

lemma GrowingSquare.coarsen {ι' κ' : Type} [Fintype ι'] [Fintype κ']
    {Q' : Meshed L ι'} {U' : Meshed L κ'}
    {p : Q.Vert → Q'.Vert} {q : U.Vert → U'.Vert}
    (h : GrowingSquare D W lab P x a t b Q U ε)
    (hd : D.Valid W) (hx : 0 ≤ width x)
    (hp : Q.Refines Q' p) (hq : U.Refines U' q)
    (sl : Short W lab Q') (sh : Short W lab U')
    (hw : 0 ≤ Q'.lowOrd P.d) (hu : 0 ≤ U'.highOrd P.H)
    (hm : Margins D W lab P x a t b Q' U' ε) :
    GrowingSquare D W lab P x a t b Q' U' ε := by
  let A := atlas D W lab P x a t b
  have hl : groupSup p (A.low Q) ≤ A.low Q' := by
    dsimp only [A, atlas]
    rw [hp.lowOrd]
    exact hp.vertex_group_le hd hx sl hw
  have hr : groupSup q (A.high U) ≤ A.high U' := by
    dsimp only [A, atlas]
    rw [hq.highOrd]
    exact hq.vertex_group_le hd hx sh hu
  obtain ⟨E, hE, ha⟩ := h
  refine ⟨curry (groupSup (Prod.map p q) (uncurry E)), ?_, ?_⟩
  · have g := hE.group (len C).isRank p q
    rw [hp.lowMass, hq.highMass, P.group_overlapWeight hp hq] at g
    exact ⟨g.left.inflate (len C).isRank hl hm.left,
      g.right.inflate (len C).isRank hr hm.right, g.edges, g.capped,
      fun i j => (g.le_left i j).trans (hl i), fun i j => (g.le_right i j).trans (hr j)⟩
  intro s hs
  refine ⟨hm.age hs, ((ha s hs).2.trans ((len C).isRank.mono ?_))⟩
  rw [hq.highOrd]
  exact Finset.sup_le fun h _ => Finset.sup_le fun z _ =>
    le_sup_of_le (mem_univ (q h)) (le_sup_of_le (mem_univ (p z)) (inf_le_inf
      (le_groupSup (Prod.map p q) (uncurry E) (z,h))
      (hq.vertex_le hd hx sh (mul_nonneg hs.1 hu) h)))

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
