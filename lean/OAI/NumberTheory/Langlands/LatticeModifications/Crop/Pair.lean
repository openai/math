module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Row
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Assembly of an assay
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open EN Lab Real Compression

variable {K : LabelKit} {G : Geo K} {R : RateAtlas K}
    {p : Nat.Primes} {q : Choir R G p} {a : Tuner}
    {P : Pool} {i : Ink P G}
    {Leg : Type} [Fintype Leg] {clk : ClockData Leg} {h : Chassis clk}
    {j : LeafJob h} {l : Lane P j p}

def load (j : LeafJob h) := ∑ r, (j.rate r : ℝ)

lemma Numbers.load (k : Numbers j) :
    Crop.load j ≤ j.m.M ^ (-1.99:ℝ) := by
  have g : j.m.M^2 * Crop.load j ≤ j.m.lg^6 := by
    rw [Crop.load, Finset.mul_sum]
    exact k.sum
  growth [k.massive,g]

namespace Lane

def balance (l : Lane P j p) := ∑ r, j.wt r * j.amp * l.loft.base r

lemma settle (l : Lane P j p) (x : P.X) :
    l.balance + l.correction x = j.m.M^2 * ∑ r, l.share x r := by
  unfold balance correction LeafJob.Loft.correction
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [j.wt_eq, share]
  ring

lemma sum_cost (j : LeafJob h) (f : j.Row → ℝ) {Y}
    (h : ∀ r, |f r| ≤ Y * j.rate r) :
    |j.m.M^2 * ∑ r, f r| ≤ Y * ∑ r, j.wt r := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),j.wt_eq, mul_left_comm Y]
  gcongr
  exact h r

lemma Valid.current (vl : l.Valid i q) (k : Numbers j)
    {x τ} (hx : P.admits x τ) :
    |l.balance + l.correction x| ≤ j.m.M ^ (0.01:ℝ) * P.H x := by
  have hh := P.pos (x := x) ⟨_,hx⟩
  have oh : 0 ≤ j.m.offsets (P.H x) := by unfold Micro.offsets; positivity
  rw [settle]
  refine (sum_cost j (l.share x) (Y := j.amp * j.m.offsets (P.H x)) ?_).trans ?_
  · intro r
    have : 0 ≤ (j.rate r : ℝ) := (j.rate r).property.le
    rw [share, ← mul_assoc, abs_mul, abs_mul,
      abs_of_pos j.amp_pos, abs_of_pos (j.rate r).property]
    gcongr
    exact (vl.pose hx r).bound oh
  · growth unfold [Micro.offsets] [hh,k.sum,k.massive,k.amp,j.amp_pos]

lemma Valid.linear (vl : l.Valid i q) {z} (hz : P.path z) :
    Linear (l.correction ∘ z) := by
  choose a b e using fun r => (vl.affine hz r).moment
  refine ⟨∑ r, j.wt r * j.amp * a r,
    ∑ r, j.wt r * j.amp * (b r - l.loft.base r), fun s hs => ?_⟩
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [e _ _ hs]
  ring

lemma Valid.tiny_correction (vl : l.Valid i q) (k : Numbers j)
    {t x y} (ht : P.tiny t x y) :
    |l.correction x - l.correction y| ≤ tolerance j.m * P.H x * t := by
  have hh := P.pos (P.tiny_level ht).1
  rw [show l.correction x - l.correction y = (l.balance + l.correction x) -
    (l.balance + l.correction y) by ring, settle, settle, ← mul_sub,
    ← Finset.sum_sub_distrib]
  let Y := j.m.M ^ 60 * P.H x * ((j.m.M ^ 700)⁻¹ * t)
  refine (sum_cost j _ (Y := j.amp * Y) ?_).trans ?_
  · intro r
    have : 0 ≤ (j.rate r : ℝ) := (j.rate r).property.le
    rw [share, share, ← mul_sub, ← sub_mul, ← mul_assoc, abs_mul, abs_mul,
      abs_of_pos j.amp_pos, abs_of_pos (j.rate r).property]
    gcongr
    exact ((vl.tiny ht).2.2 r).moment
  · growth unfold [tolerance] [hh, (P.tiny_range ht).1,k.massive,k.amp,j.amp_pos,k.sum]

abbrev vibe (l : Lane P j p) (q : Choir R G p) (a : Tuner) (k : P.Token) :=
  q.vibe a (l.route k)

/-- The ideal states, including a fixed pilot. -/
def canvas (l : Lane P j p) (q : Choir R G p) (a : Tuner)
    (v : RayBeam (State G (j.m.anchorLab R))) (b : End) (x : P.X) :=
  v.point (b.atPair (j.m.long (P.H x)) (j.m.short (P.H x))) ⊗ₑ
    tensPi (Parts.pack _) (l.cell q a b x)

lemma Valid.canvas_dye [FiniteAPI] [ReadAPI] [ActAPI] (vl : l.Valid i q)
    (k : Numbers j) (ok : ∀ r, RowTest q a j r) v b :
    Dye i (timeScale j b) 1 (tolerance j.m) (l.canvas q a v b) := by
  have g := Dye.pi (.pack _) _ (l.cell q a b) (fun r => vl.cell_dye k (ok r) b)
  refine Dye.mono
    (g.tens_left (fun h => v.point (b.atPair (j.m.long h) (j.m.short h))) ?_) ?_ ?_
  · cases b
    · exact i.scaled v (c := j.m.M^50) (by positivity)
    · exact i.scaled v (c := j.m.M^(1/10:ℝ)) (by positivity)
  · growth unfold [tolerance, load] [k.massive.hundred,k.load]
  · growth unfold [tolerance, load] [k.massive.hundred,k.load]

lemma Valid.leaf_chart (vl : l.Valid i q)
    (k : Numbers j) (ok : ∀ r, RowTest q a j r) {x τ} (hx : P.admits x τ) :
    let v := l.vibe q a τ
    let f := l.canvas q a (v.pilotBeam j.x)
    let u := P.H x
    Chart (j.m.long u) (j.m.short u) (v.leaf j.x).variance
      (∑ r, l.share x r) (load j * slack j.m u)
      ((v.leaf j.x).point (j.m.long u)) (f .upper x) (f .lower x) := by
  intro v f u
  let w := v.pilotBeam j.x
  rw [Vibe.leaf_variance, add_comm, load, Finset.sum_mul]
  have hu : 0 < u := P.pos ⟨_,hx⟩
  have cg := Chart.pi (Parts.pack _) _ _ _ _ _ _ fun r => vl.cell_chart k (ok r) hx
  refine cg.expand (fun t y => w.point t ⊗ₑ y)
    ?_ w.variance (show 0 ≤ j.m.long u from by unfold Micro.long; positivity)
      (show 0 ≤ j.m.short u from by unfold Micro.short; positivity) ?_
  · rw [w.start, zero_tens_zero]
  · intro t s ht hs y z
    rw [dist_tens_sq,w.ray ht hs,add_comm]

lemma Valid.assay [FiniteAPI] [ReadAPI] [ActAPI] (vl : l.Valid i q)
    (k : Numbers j) (ok : ∀ r, RowTest q a j r)
    (taut : ∀ x τ, P.admits x τ → (l.vibe q a τ).Taut j.x)
    (fixed : ∀ x τ, P.admits x τ → ∀ x' τ', P.admits x' τ' →
      (l.vibe q a τ).pilotBeam j.x = (l.vibe q a τ').pilotBeam j.x) :
    Assay j.m i (l.light q a) l.correction where
  linear := vl.linear
  tiny := vl.tiny_correction k
  variance hx := (taut _ _ hx).voltage
  pair := by
    obtain ⟨x₀,τ₀,h₀⟩ := P.exists_pair
    let w := (l.vibe q a τ₀).pilotBeam j.x
    refine ⟨l.balance, _, _, ⟨_,vl.canvas_dye k ok w .upper⟩,
      ⟨_,vl.canvas_dye k ok w .lower⟩,
      fun x τ hx => ⟨vl.current k hx, ?_⟩⟩
    have gl : j.m.M^2 * late j.m (P.H x) = j.m.long (P.H x) := by
      unfold late Micro.long; ring
    have gs : j.m.M^2 * early j.m (P.H x) = j.m.short (P.H x) := by
      unfold early Micro.short; field_simp
    unfold w
    rw [fixed _ _ h₀ _ _ hx, ← (taut _ _ hx).voltage, settle,
      light, Vibe.voltage_point, gl]
    apply Chart.scale
    rw [gl,gs]
    apply (vl.leaf_chart k ok hx).mono
    growth [k.massive,k.load,P.pos (x := x) ⟨_,hx⟩]

end Lane

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
