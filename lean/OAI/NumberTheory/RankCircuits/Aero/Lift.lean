module

public import OAI.NumberTheory.RankCircuits.Aero.Transit
public import OAI.NumberTheory.RankCircuits.Aero.Trim
public import OAI.NumberTheory.RankCircuits.PriceGeometry.Assembly

/-! # Extension frames -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]


open WireGeometry

lemma mix_dist {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) (x y : E) :
    Between dist x y ((1-t) • x + t • y) t := by
  simp only [Between, dist_eq_norm,
    show x - ((1-t) • x + t • y) = t • (x-y) by module,
    show (1-t) • x + t • y - y = (1-t) • (x-y) by module,
    norm_smul,Real.norm_of_nonneg ht.1,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  exact ⟨trivial,trivial⟩

namespace Inner

attribute [local instance] Geo.geometry

abbrev Tower (S : Scene) := S.Site ⊕ (S.Site × S.Site)

variable (d : Inner K L) {t : ℝ} (ht : t ∈ Set.Icc 0 1)

include ht in
lemma exists_w (i : d.State S) :
    ∃ w : Window (d.price i) t (Tower S), ∀ l r,
      Between w.q.d (w.inc l) (w.inc r) (.inr (l,r)) t := by
  obtain ⟨U,q,h,b⟩ := Price.Geometry.insert_many (d.price i) Prod.fst Prod.snd _ (fun _ => ht)
  exact ⟨⟨U,q,Sum.inl,h,ht⟩,fun l r => b (l,r)⟩


def window (i : d.State S) := (d.exists_w ht i).choose

def lane (i : d.State S) (l r : S.Site) : Lane (d.window ht i) :=
  ⟨l,r,.inr (l,r),(d.exists_w ht i).choose_spec l r⟩

lemma window_dist (i : d.State S) (x y : S.Site) :
    (d.window ht i).q.d ((d.window ht i).inc x) ((d.window ht i).inc y) = i.price.dist x y :=
  Price.Extends.d (d.window ht i).extends_price x y

lemma core_path (p : d.Rep S) (x y : ℝ) :
    ∀ᶠ i in p.f, (d.window ht i).Paths (S.core x) (S.core y) (S.core ((1-t)*x+t*y)) := by
  filter_upwards [exact_core p x y,exact_core p x ((1-t)*x+t*y),
    exact_core p ((1-t)*x+t*y) y] with i e a b
  rw [Window.Paths,Between,window_dist,window_dist,window_dist,e,a,b]
  exact mix_dist ht x y

def gap (l r m : S.Site) (i : d.State S) :=
  (d.window ht i).q.d (.inr (l,r)) ((d.window ht i).inc m)

lemma gap_sq (l r m : S.Site) (i : d.State S) :
    d.gap ht l r m i ^ 2 ≤
      (1-t)*i.price.dist l m ^ 2 + t*i.price.dist m r ^ 2 -
        t*(1-t)*i.price.dist l r ^ 2 := by
  rw [← d.window_dist ht i,← d.window_dist ht i,← d.window_dist ht i]
  rw [(d.window ht i).q.d_comm _ ((d.window ht i).inc r)]
  exact Price.Geometry.cat _ ht (d.lane ht i l r).fits _


lemma gap_tendsto (p : d.Rep S) {l r m : S.Site} (h : Scene.Mix t l r m) :
    Tendsto (d.gap ht l r m) p.f (𝓝 0) := by
  cases h
  rename_i a l r
  let x := (1-t) • l + t • r
  have e : (1-t)*dist l x^2 + t*dist x r^2 - t*(1-t)*dist l r^2 = 0 := by
    rw [(mix_dist ht l r).1,(mix_dist ht l r).2]
    ring
  have h := ((((p.good.step (.apt a l x)).pow 2).const_mul (1-t)).add
    (((p.good.step (.apt a x r)).pow 2).const_mul t)).sub
    (((p.good.step (.apt a l r)).pow 2).const_mul (t*(1-t)))
  rw [e] at h
  have g := h.sqrt
  rw [Real.sqrt_zero] at g
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
    (fun i => (d.window ht i).q.d_nonneg ..)
    (fun i => Real.le_sqrt_of_sq_le (d.gap_sq ht _ _ _ i))
