module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Wing
public import OAI.NumberTheory.Langlands.LatticeModifications.Beam.Beam
public import OAI.NumberTheory.Langlands.LatticeModifications.SimplexBasic

/-!
# Basic shape of the pressure body
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal

open Filter Set
open scoped Topology

variable {ι : Type*}
  {K : Set (ι → ℝ)} {z z' : ι → ℝ}

variable {α : Type*} [Lattice α] [Ranked α] [Lowers α] [OrderBot α]
  {D : (ι → ℝ) → ℝ → α}

/-- Coherence of lowering and depth monotonicity. -/
structure Declines (K : Set (ι → ℝ)) (D : (ι → ℝ) → ℝ → α) : Prop where
  zero {z : ι → ℝ} : z ∈ K → D z 0 = ⊥
  lowerD {z : ι → ℝ} (hz : z ∈ K) (b) {s} : 0 ≤ s → lower s (D z b) = D z (b-s)
  anti {z z' : ι → ℝ} : z ∈ K → z' ∈ K → z ≤ z' → ∀ b, D z' b ≤ D z b

/-- Convex-radial envelope coherent with lowering. -/
structure Outline (K : Set (ι → ℝ)) (D : (ι → ℝ) → ℝ → α) : Prop extends
    Declines K D where
  gate (x) : Gate K fun z h => D z h ≤ x

def SoftCap [Fintype ι] (K : Set (ι → ℝ)) (D : (ι → ℝ) → ℝ → α) (u : ℝ) :=
  ∀ z ∈ K, ∀ h, TailLE (D z h) ⊥ (u * simplexVol z h)

namespace Declines

variable (q : Declines K D)

def beam (q : Declines K D) (hz : z ∈ K) : Beam α where
  get := D z
  empty := ⟨0, q.zero hz⟩
  lowers := q.lowerD hz

include q

lemma mono (hz : z ∈ K) : Monotone (D z) := (q.beam hz).mono

lemma free (hz : z ∈ K) {h} (hh : h ≤ 0) : D z h = ⊥ :=
  le_bot_iff.mp ((q.mono hz hh).trans_eq (q.zero hz))

lemma killed (hz : z ∈ K) (h : ℝ) : lower h (D z h) = ⊥ := by
  rcases le_total h 0 with hh|hh
  · rw [q.free hz hh, lower_bot]
  · rw [q.lowerD hz h hh, sub_self, q.zero hz]

lemma clip_eq (hz : z ∈ K) (h : ℝ) {s} (hs : 0 ≤ s) :
    clip (D z h) ⊥ s = gap (D z h) (D z (h-s)) := by
  rw [clip_eq_gap, sup_bot_eq, q.lowerD hz h hs]

lemma continuous_gap (hz : z ∈ K) (w : α) : Continuous (fun h => gap (D z h) w) :=
  (q.beam hz).continuous_gap w

lemma le_of_limit {J : Type*} {l : Filter J} [l.NeBot] (hz : z ∈ K) {f : J → ℝ} {h} {w : α}
    (t : Tendsto f l (𝓝 h)) (le : ∀ᶠ j in l, D z (f j) ≤ w) : D z h ≤ w := by
  apply gap_nonpos.mp
  exact le_of_tendsto (((q.continuous_gap hz w).tendsto h).comp t) (le.mono fun _ => gap_nonpos.mpr)

lemma restrict {K'} (h : K' ⊆ K) : Declines K' D :=
  ⟨fun hz => q.zero (h hz), fun hz => q.lowerD (h hz), fun hz hz' => q.anti (h hz) (h hz')⟩

end Declines

namespace Outline

variable (q : Outline K D)
include q

lemma restrict {K'} (h : K' ⊆ K) : Outline K' D where
  toDeclines := q.toDeclines.restrict h
  gate x := ⟨fun hz => (q.gate x).radial (h hz),
    fun hz hz' => (q.gate x).chord (h hz) (h hz')⟩

lemma radial (hz : z ∈ K) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (u) :
    D (t • z) (t * u) ≤ D z u :=
  (q.gate _).radial hz ht ht' le_rfl

lemma chord (hz : z ∈ K) (hz' : z' ∈ K) (u v : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) :
    D (a • z + b • z') (a*u + b*v) ≤ D z u ⊔ D z' v :=
  (q.gate _).chord hz hz' le_sup_left le_sup_right ha hb he

/-- Chord after balancing costs by opposite amounts. -/
lemma balance (hz : z ∈ K) (hz' : z' ∈ K) (u v : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b = 1) (r : ℝ) :
    D (a • z + b • z') (a*u + b*v) ≤ D z (u+b*r) ⊔ D z' (v-a*r) := by
  rw [show a*u+b*v = a*(u+b*r)+b*(v-a*r) by ring]
  exact q.chord hz hz' _ _ ha hb he

lemma convex_gap (k : Convex ℝ K) (w : α) :
    ConvexOn ℝ (K ×ˢ univ) (fun p => gap (D p.1 p.2) w) := by
  refine ⟨k.prod convex_univ, ?_⟩
  rintro ⟨x, u⟩ hx ⟨y, v⟩ hy a b ha hb he
  change gap (D (a • x + b • y) (a*u + b*v)) w ≤ a * gap (D x u) w + b * gap (D y v) w
  rcases ha.eq_or_lt with rfl | ha
  · simp [show b = 1 by simpa using he]
  rcases hb.eq_or_lt with rfl | hb
  · simp [show a = 1 by simpa using he]
  let X := (q.toDeclines.beam hx.1).fee u
  let Y := (q.toDeclines.beam hy.1).fee v
  have h (t : ℝ) :
      D (a • x + b • y) (a*u + b*v) ≤ X (b*t) ⊔ Y (-a*t) ⊔ w := by
    change _ ≤ D x (u+b*t) ⊔ D y (v+-a*t) ⊔ w
    rw [neg_mul, ← sub_eq_add_neg]
    exact le_sup_of_le_left (q.balance hx.1 hy.1 _ _ ha.le hb.le he t)
  have hx0 : X 0 = D x u := congrArg _ (add_zero u)
  have hy0 : Y 0 = D y v := congrArg _ (add_zero v)
  simpa only [he, one_mul, hx0, hy0] using X.chord Y _ _ ha hb h

end Outline

namespace Outline

variable [Fintype ι] (q : Outline K D) (k : GoodCone K) (r : Declines (wing K) D)

include q k r

private lemma nudge (hz : z ∈ wing K) (h : ℝ) (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    ∃ y ∈ K, y ≤ z ∧ D y (s*h) ≤ D z h := by
  obtain ⟨x, hx, hz', hx'⟩ := k.between hz (inv_pos.mpr hs)
    (show 1 < s⁻¹ by rwa [one_lt_inv₀ hs])
  rw [one_smul] at hz'
  exact ⟨s • x, k.smul_mem hs hx,
    (smul_le_smul_of_nonneg_left hx' hs.le).trans_eq (smul_inv_smul₀ hs.ne' _),
    (q.radial hx hs hs'.le h).trans (r.anti hz (k.toWing hx) hz' h)⟩

lemma winged : Outline (wing K) D where
  toDeclines := r
  gate w := by
    constructor
    · intro z h t hz ht hle h0
      apply r.le_of_limit (k.wing_smul ht hz) (f := fun s : ℝ => t*(s*h))
        (l := 𝓝[<] (1:ℝ))
      · simpa only [one_mul] using tendsto_const_nhds (x := t) |>.mul
          ((show Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) from nhdsWithin_le_nhds).mul_const h)
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from one_pos)] with s hs
      obtain ⟨x, hx, hx', he⟩ := q.nudge k r hz h s hs.1 hs.2
      exact (r.anti (k.toWing (k.smul_mem ht hx)) (k.wing_smul ht hz)
        (smul_le_smul_of_nonneg_left hx' ht.le) _).trans
        ((q.gate _).radial hx ht hle (he.trans h0))
    · intro z z' u v a b hz hz' hu hv ha hb h
      have he := k.convex_wing hz hz' ha hb h
      apply r.le_of_limit he (f := fun s : ℝ => s*(a*u + b*v)) (l := 𝓝[<] (1:ℝ))
      · simpa only [one_mul] using
          (show Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) from nhdsWithin_le_nhds).mul_const
            (a*u + b*v)
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from one_pos)] with s hs
      obtain ⟨x, hx, hx', hx''⟩ := q.nudge k r hz u s hs.1 hs.2
      obtain ⟨y, hy, hy', hy''⟩ := q.nudge k r hz' v s hs.1 hs.2
      rw [show s*(a*u + b*v) = a*(s*u) + b*(s*v) by ring]
      exact (r.anti (k.toWing (k.convex hx hy ha hb h)) he (fun i => add_le_add
          (mul_le_mul_of_nonneg_left (hx' i) ha) (mul_le_mul_of_nonneg_left (hy' i) hb)) _).trans
        ((q.gate _).chord hx hy (hx''.trans hu) (hy''.trans hv) ha hb h)

end Outline

variable [Fintype ι]

lemma SoftCap.winged {u : ℝ} (q : SoftCap K D u) (k : GoodCone K)
    (r : Declines (wing K) D) (hu : 0 ≤ u) :
    SoftCap (wing K) D u := by
  intro z hz h t ht
  let f (s : ℝ) := simplexVol (s • z) h
  have hf : ContinuousAt f 1 := by
    unfold f simplexVol
    dsimp
    split
    · exact continuousAt_const
    · refine continuousAt_const.div (by fun_prop) ?_
      simpa using (Finset.prod_pos (s := Finset.univ) (fun i _ => hz.2 i)).ne'
  have hl : Tendsto f (𝓝[<] 1) (𝓝 (simplexVol z h)) := by
    rw [show simplexVol z h = f 1 by simp [f]]
    exact hf.continuousWithinAt
  apply ge_of_tendsto ((hl.const_mul u).const_mul t)
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from one_pos)] with s hs
  obtain ⟨x, hx, hx', hx''⟩ := k.between hz one_pos hs.2
  rw [one_smul] at hx''
  refine le_trans (clip_mono_left (r.anti (k.toWing hx) hz hx'' h) _ _) ((q x hx h t ht).trans ?_)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hu) ht.le
  unfold f
  rcases le_or_gt h 0 with hh | hh
  · simp [simplexVol_of_nonpos _ hh]
  rw [simplexVol_of_pos _ hh, simplexVol_of_pos _ hh]
  apply div_le_div_of_nonneg_left (by positivity)
  · exact Finset.prod_pos fun i _ => mul_pos hs.1 (hz.2 i)
  · exact Finset.prod_le_prod₀ (fun i _ => (mul_pos hs.1 (hz.2 i)).le) (fun i _ => hx' i)

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal
