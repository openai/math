module

public import OAI.NumberTheory.Langlands.EN.Zoom.Zoom
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.EN.Em.EmitterBasic
import OAI.NumberTheory.Langlands.EN.CapPair

/-!
# Passing to fixed finite-label zooms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN _root_.Filter Topology

variable {G : Geo finiteKit} {A : AL} {X : L} {Z : Zoom G}

lemma zoom_le_one (i) : Zoom.t i ≤ 1 :=
  inv_le_one_of_one_le₀ (by simp)

lemma zoom_dist_sq {x y : State Z.geo X} {u v}
    (hx : Z.ul.Rep u x) (hy : Z.ul.Rep v y) {d : ℝ}
    (h : ∀ᶠ i in Zoom.U.f, dist (u i) (v i)^2 = Zoom.t i ^ 2 * d) :
    dist x y ^ 2 = d := by
  refine tendsto_nhds_unique ((GeoUL.RepAt.dist hx hy).pow 2) (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with i hi
  rw [Zoom.scale_D, div_pow,hi, mul_div_cancel_left₀ _ (pow_ne_zero _ (Zoom.t_pos i).ne')]

lemma zoom_lon {x : State Z.geo X} {u} (hx : Z.ul.Rep u x) {d : ℝ}
    (h : ∀ᶠ i in Zoom.U.f, lon (u i) = Zoom.t i * d) :
    lon x = d := by
  refine tendsto_nhds_unique (GeoUL.RepAt.lon hx) (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with i hi
  rw [Zoom.scale_L,hi,mul_div_cancel_left₀ _ (Zoom.t_pos i).ne']


/-- A family representing an emitter, with a bounded range of temperatures. -/
def UniformSeries (r : ℕ → Em G A) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ ∀ᶠ i in Zoom.U.f,
    Em.c G A (Zoom.t i * a) ≤ r i ∧ r i ≤ Em.c G A (Zoom.t i * b)

structure Series (Z : Zoom G) (r : ℕ → Em G A) (p : Em Z.geo A) : Prop where
  uniform : UniformSeries r
  rep : Z.ul.Rep (fun i => (r i).state) p.state

lemma zoom_unique {x y : State Z.geo X} {u}
    (h : Z.ul.Rep u x) (k : Z.ul.Rep u y) : x = y :=
  (GeoUL.RepAt.eq_iff h k).mpr (by simp)

lemma zoom_push {x : State Z.geo X} {u} (h : Z.ul.Rep u x) {Y : L} (e : Lab.Gate X Y) :
    Z.ul.Rep (fun i => push e (u i)) (push e x) :=
  GeoUL.RepAt.push_const h e

lemma zoom_tens {x : State Z.geo X} {u} (h : Z.ul.Rep u x)
    {Y : L} {y : State Z.geo Y} {v} (k : Z.ul.Rep v y) :
    Z.ul.Rep (fun i => u i ⊗ₑ v i) (x ⊗ₑ y) :=
  GeoUL.RepAt.tens h k

lemma zoom_warm {x : State Z.geo X} {u} (h : Z.ul.Rep u x) (a : ℝ) :
    Z.ul.Rep (fun i => warm (u i) (Zoom.t i * a)) (warm x a) := by
  refine GeoUL.RepAt.warm h (tendsto_const_nhds.congr fun i => ?_)
  rw [Zoom.scale_T,mul_div_cancel_left₀ _ (Zoom.t_pos i).ne']

lemma zoom_anchor (Z : Zoom G) (X : L) (a : ℝ) :
    Z.ul.Rep (fun i => anchor G X (Zoom.t i * a)) (anchor Z.geo X a) :=
  zoom_warm (Z.ul.zero X) a

lemma zoom_emit {x : State Z.geo X} {u} (h : Z.ul.Rep u x)
    {y : State Z.geo A.lab} {v} (k : Z.ul.Rep v y)
    {f : Lab.Map X A.lab}
    (e : ∀ᶠ i in Zoom.U.f, Emit A f (u i) (v i)) :
    Emit A f x y :=
  zoom_unique (GeoUL.RepAt.congr (zoom_push (zoom_tens h k) (shear A f)) e)
    (zoom_tens h k)

lemma series_c (Z : Zoom G) (A : AL) (a : ℝ) :
    Series Z (fun i => Em.c G A (Zoom.t i * a)) (Em.c Z.geo A a) :=
  ⟨⟨_,_,le_rfl,.of_forall fun _ => ⟨le_rfl,le_rfl⟩⟩, zoom_anchor Z A.lab a⟩

namespace Series

variable {p q : Em Z.geo A} {r s : ℕ → Em G A}

lemma unique (hr : Series Z r p) (hs : Series Z r q) : p = q :=
  Em.ext (zoom_unique hr.rep hs.rep)

lemma sees (hr : Series Z r p)
    {x : State Z.geo X} {u} (h : Z.ul.Rep u x) {f}
    (e : ∀ᶠ i in Zoom.U.f, Sees (r i) (u i) f) :
    Sees p x f :=
  zoom_emit h hr.rep e

lemma le (hr : Series Z r p) (hs : Series Z s q)
    (e : ∀ᶠ i in Zoom.U.f, r i ≤ s i) :
    p ≤ q :=
  zoom_emit hs.rep hr.rep e

lemma congr (hr : Series Z r p) (e : ∀ᶠ i in Zoom.U.f, r i = s i) :
    Series Z s p := by
  obtain ⟨_,_,hab,h⟩ := hr.uniform
  refine ⟨⟨_,_,hab,?_⟩, GeoUL.RepAt.congr hr.rep
    (e.mono fun _ h => congrArg Em.state h)⟩
  filter_upwards [e,h] with i hi w
  rwa [← hi]

lemma eq (hr : Series Z r p) (hs : Series Z s q)
    (e : ∀ᶠ i in Zoom.U.f, r i = s i) :
    p = q := (hr.congr e).unique hs

end Series

lemma UniformSeries.make {r : ℕ → Em G A} (hr : UniformSeries r)
    {x : State Z.geo A.lab} (hx : Z.ul.Rep (fun i => (r i).state) x) :
    ∃ p, Series Z r p ∧ p.state = x := by
  obtain ⟨a,b,hab,h⟩ := hr
  refine ⟨⟨x, ?_, zoom_emit hx hx (.of_forall fun _ => (r _).emits)⟩,
    ⟨⟨a,b,hab,h⟩,hx⟩,rfl⟩
  refine ⟨a,b,hab,?_,?_⟩
  · exact zoom_emit hx (zoom_anchor Z A.lab a) (h.mono fun _ w => w.1)
  · exact zoom_emit (zoom_anchor Z A.lab b) hx (h.mono fun _ w => w.2)

lemma UniformSeries.exists_series {r : ℕ → Em G A} (hr : UniformSeries r)
    (Z : Zoom G) : ∃ p, Series Z r p := by
  suffices h : ∃ d, ∀ᶠ i in Zoom.U.f, dist (r i).state 0 / Zoom.scale.D i ≤ d by
    obtain ⟨_,hx⟩ := Z.ul.exists_lim A.lab h
    obtain ⟨_,hw,_⟩ := hr.make hx
    exact ⟨_,hw⟩
  obtain ⟨a,b,hab,h⟩ := hr
  refine ⟨(b-a) * √(G.rate A.lab) + dist (anchor G A.lab a) 0,?_⟩
  filter_upwards [h] with i hi
  have hi' := ((r i).caps_iff _ _).mpr ⟨mul_le_mul_of_nonneg_left hab (Zoom.t_pos i).le,hi⟩
  rw [Zoom.scale_D, div_le_iff₀ (Zoom.t_pos i),add_mul]
  refine (dist_triangle _ _ _).trans (add_le_add (hi'.dist_anchor_le.trans_eq ?_) ?_)
  · ring
  · rw [← sq_le_sq₀ dist_nonneg (mul_nonneg dist_nonneg (Zoom.t_pos i).le),
      mul_pow, dist_anchor_zero_sq, dist_anchor_zero_sq]
    exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
