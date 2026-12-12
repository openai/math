module

public import OAI.NumberTheory.Transcendence.Geo.SA.Cut

/-! # Cubical model of a stack of intervals

Given an ordered stack of continuous gap intervals covering the vertical
fiber, extend the base cubical model to the cylinder, adding two coordinates
per gap. This step
* explains the choice of cut models: the image description is directly by
  lattice equations in the cube (so can be tested on cuts);
* supplies the induction step for triangulation, once we find a stack such
  that each color under study is constant within each open gap over each
  fixed base point.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Geo.Cut

open Set Topology
open scoped unitInterval

variable {k : Set ℝ}

section Arm

/-! ## Encoding position in a single gap -/

def clip (x : ℝ) : I := projIcc _ _ zero_le_one x


@[fun_prop] lemma continuous_clip : Continuous clip := continuous_projIcc (h := zero_le_one)
@[sadef] lemma sa_clip : SA k clip := by
  apply SA.subtype_iff.mpr
  change SA k (fun x : ℝ => max 0 (min 1 x))
  sadef

def arm (c : I) (len pos : ℝ) : I := c * clip (2 * pos / len)

@[sadef] lemma sa_arm {X : Type} [SACoord X] {c : X → I} {l p : X → ℝ}
    (hc : SA k c) (hl : SA k l) (hp : SA k p) :
    SA k (fun x => arm (c x) (l x) (p x)) := by unfold arm; sadef

variable {c : I} {l p p' : ℝ}

lemma arm_le : arm c l p ≤ c := unitInterval.mul_le_left

lemma arm_pos (h : 0 < c ↔ 0 < l) : 0 < arm c l p ↔ 0 < l ∧ 0 < p := by
  by_cases hc : 0 < c
  · have hl := h.mp hc
    change (0:ℝ) < c.val * max 0 (min 1 (2*p/l)) ↔ _
    rw [mul_pos_iff_of_pos_left (show 0 < c.val from hc)]
    simp [hl, div_pos_iff_of_pos_right hl]
  · exact iff_of_false (fun h' => hc (h'.trans_le arm_le)) fun h' => hc (h.mpr h'.1)

lemma arm_full (h : 0 < c → 0 < l) (hp : l ≤ 2*p) : arm c l p = c := by
  rcases (zero_le_I c).eq_or_lt with h'|h'
  · exact arm_le.antisymm (h' ▸ zero_le_I _)
  have e : clip (2*p/l) = 1 := projIcc_of_right_le _ ((one_le_div (h h')).mpr hp)
  rw [arm, e, mul_one]


lemma arm_lt (hc : 0 < c) (hl : 0 < l) (hp : 2*p < l) (hp' : 0 < p') (h : p < p') :
    arm c l p < arm c l p' := by
  change c.val * max 0 (min 1 (2*p/l)) < c.val * max 0 (min 1 (2*p'/l))
  refine mul_lt_mul_of_pos_left (lt_max_of_lt_right (max_lt ?_ ?_)) hc
  · exact lt_min zero_lt_one (by positivity)
  · exact min_lt_of_right_lt (lt_min ((div_lt_one hl).mpr hp)
      (div_lt_div_of_pos_right (by gcongr) hl))

lemma continuous_arm {X : Type} [TopologicalSpace X] {c : X → I} {l p : X → ℝ}
    (hc : Continuous c) (hl : Continuous l) (hp : Continuous p)
    (h : ∀ x, 0 < c x → 0 < l x) :
    Continuous (fun x => arm (c x) (l x) (p x)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rcases (zero_le_I (c x)).eq_or_lt with hx|hx
  · simp only [ContinuousAt]
    rw [show arm (c x) (l x) (p x) = c x from arm_le.antisymm (hx ▸ zero_le_I _)]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hc.continuousAt (fun _ => hx ▸ zero_le_I _) (fun _ => arm_le)
  · have := (h x hx).ne'
    unfold arm; fun_prop (disch := assumption)

end Arm

structure Tile (J : Type) [LinearOrder J] where
  lo : J → I
  hi : J → I
  le : ∀ j, lo j ≤ hi j
  order : ∀ ⦃i j⦄, i < j → hi i ≤ lo j
  cover : ∀ y, ∃ j, lo j < hi j ∧ y ∈ Icc (lo j) (hi j)

variable {J : Type} [LinearOrder J]

namespace Tile

variable (g : Tile J)

def active (j : J) := g.lo j < g.hi j

/-- Color is constant inside each open gap. -/
def Flat (p : I → Prop) : Prop :=
  ∀ j, ∀ y ∈ Ioo (g.lo j) (g.hi j), ∀ z ∈ Ioo (g.lo j) (g.hi j), p y ↔ p z

def profile (y : I) : J ⊕ J → Prop :=
  Sum.elim (fun j => g.active j ∧ y < g.hi j)
    (fun j => g.active j ∧ g.lo j < y)

/-- If distinct positions have the same profile, both lie strictly
inside a single gap (consider an intermediate point). -/
lemma inside {y z : I} (h : g.profile y = g.profile z) (hyz : y < z) :
    ∃ j, y ∈ Ioo (g.lo j) (g.hi j) ∧ z ∈ Ioo (g.lo j) (g.hi j) := by
  obtain ⟨t,hy,hz⟩ := exists_between hyz
  obtain ⟨j,ha,h1,h2⟩ := g.cover t
  have hl : g.profile y (.inl j) := ⟨ha,hy.trans_le h2⟩
  have hr : g.profile z (.inr j) := ⟨ha,h1.trans_lt hz⟩
  have hl' : g.profile z (.inl j) := h ▸ hl
  have hr' : g.profile y (.inr j) := h.symm ▸ hr
  exact ⟨j,⟨hr'.2,hl.2⟩,hr.2,hl'.2⟩

lemma profile_detect {p : I → Prop} (hp : g.Flat p)
    {y z} (h : g.profile y = g.profile z) : p y ↔ p z := by
  rcases lt_trichotomy y z with lt|eq|gt
  · obtain ⟨j,hy,hz⟩ := g.inside h lt; exact hp j y hy z hz
  · rw [eq]
  · obtain ⟨j,hz,hy⟩ := g.inside h.symm gt; exact hp j y hy z hz

def len (j : J) : ℝ := (g.hi j : ℝ) - g.lo j

def encode (c : J → I) (y : I) : J ⊕ J → I :=
  Sum.elim (fun j => arm (c j) (g.len j) ((g.hi j : ℝ) - y))
    (fun j => arm (c j) (g.len j) ((y : ℝ) - g.lo j))

variable {g} {c : J → I}

def Valid (g : Tile J) (c : J → I) : Prop := ∀ j, 0 < c j ↔ g.active j

namespace Valid

variable (hc : g.Valid c)
include hc

lemma len_pos (j) : 0 < c j ↔ 0 < g.len j :=
  by rw [len, sub_pos]; exact hc j

lemma pos {y i} : 0 < g.encode c y i ↔ g.profile y i := by
  rcases i with j|j <;>
    simp only [encode, profile, Sum.elim_inl, Sum.elim_inr, arm_pos (hc.len_pos j)]
      <;> rw [len, sub_pos, sub_pos] <;> rfl

lemma join (y j) :
    max (g.encode c y (.inl j)) (g.encode c y (.inr j)) = c j := by
  refine (max_le arm_le arm_le).antisymm ?_
  by_cases h : g.len j ≤ 2*((g.hi j : ℝ) - y)
  · exact le_max_of_le_left (arm_full (hc.len_pos j).mp h).ge
  · exact le_max_of_le_right (arm_full (hc.len_pos j).mp (by unfold len at *; linarith)).ge

lemma exclude (y) {i j} (h : i < j) :
    0 < g.encode c y (.inl i) → ¬ 0 < g.encode c y (.inr j) := by
  rw [hc.pos, hc.pos]
  exact fun hi hj => (hi.2.trans_le (g.order h)).not_gt hj.2

lemma ne {y z} (hyz : y < z) : g.encode c y ≠ g.encode c z := by
  intro h
  obtain ⟨j,hy,hz⟩ := g.inside (by funext i; rw [← hc.pos, ← hc.pos, h]) hyz
  have hp := (hc j).mpr (hy.1.trans hy.2)
  have hl := (hc.len_pos j).mp hp
  have lt : (y : ℝ) < z := hyz
  by_cases e : 2*((y : ℝ) - g.lo j) < g.len j
  · have : g.encode c y (.inr j) < g.encode c z (.inr j) :=
      arm_lt hp hl e (sub_pos.mpr hz.1) (by gcongr)
    exact this.ne (congrFun h _)
  · have : g.encode c z (.inl j) < g.encode c y (.inl j) :=
      arm_lt hp hl (by unfold len at *; linarith) (sub_pos.mpr hy.2) (by gcongr)
    exact this.ne (congrFun h.symm _)

lemma injective : Function.Injective (g.encode c) := by
  intro y z h
  exact le_antisymm (le_of_not_gt fun e => hc.ne e h.symm) (le_of_not_gt fun e => hc.ne e h)

end Valid

/-- A walk through L-shaped gaps. Coordinates on each gap trace
(max,0) to (max,max) to (0,max); a later gap cannot begin until all
earlier ones are finished. -/
structure Walk (c : J → I) (v : J ⊕ J → I) : Prop where
  join (j : J) : max (v (.inl j)) (v (.inr j)) = c j
  exclude : ∀ ⦃i j⦄, i < j → 0 < v (.inl i) → ¬ 0 < v (.inr j)

def Before (v w : J ⊕ J → I) (j : J) : Prop :=
  w (.inl j) ≤ v (.inl j) ∧ v (.inr j) ≤ w (.inr j)

variable {v w : J ⊕ J → I}

lemma Walk.before (hv : Walk c v) (hw : Walk c w) {j}
    (h : ¬ Before w v j) :
    Before v w j ∧ 0 < v (.inl j) ∧ 0 < w (.inr j) := by
  have h₁ := hv.join j
  have h₂ := hw.join j
  have h₃ := zero_le_I (v (.inr j))
  have h₄ := zero_le_I (w (.inl j))
  unfold Before at *
  grind

lemma Walk.total (hv : Walk c v) (hw : Walk c w) :
    (∀ j, Before v w j) ∨ (∀ j, Before w v j) := by
  by_contra! h
  obtain ⟨⟨i,hi⟩,j,hj⟩ := h
  obtain ⟨_,h₁,h₂⟩ := hw.before hv hi
  obtain ⟨h',h₃,h₄⟩ := hv.before hw hj
  rcases lt_trichotomy i j with h|rfl|h
  · exact hw.exclude h h₁ h₄
  · exact hi h'
  · exact hv.exclude h h₃ h₂

omit [LinearOrder J] in
lemma closed_before {X : Type} [TopologicalSpace X] {v w : X → J ⊕ J → I}
    (hv : Continuous v) (hw : Continuous w) :
    IsClosed {x | ∀ j, Before (v x) (w x) j} := by
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun j => ?_
  unfold Before
  rw [Set.ofPred_and]
  apply IsClosed.inter <;> exact isClosed_le (by fun_prop) (by fun_prop)

lemma continuous_encode {X : Type} [TopologicalSpace X]
    {g : X → Tile J} {c : X → J → I} {y : X → I}
    (h₁ : ∀ j, Continuous (fun x => (g x).lo j))
    (h₂ : ∀ j, Continuous (fun x => (g x).hi j))
    (h₃ : ∀ j, Continuous (fun x => c x j))
    (h₄ : Continuous y) (hc : ∀ x, (g x).Valid (c x)) :
    Continuous (fun x => (g x).encode (c x) (y x)) := by
  apply continuous_pi
  rintro (j|j) <;>
    simp only [encode, Sum.elim_inl, Sum.elim_inr, len] <;>
    exact continuous_arm (h₃ j) (by fun_prop) (by fun_prop) (fun x => ((hc x).len_pos j).mp)

namespace Valid

variable (hc : g.Valid c)
include hc

lemma walk (y) : Walk c (g.encode c y) :=
  ⟨hc.join y, fun _ _ => hc.exclude y⟩

/-- Surjectivity by connectedness and totality of walk order. -/
lemma range (h : Walk c v) : v ∈ Set.range (g.encode c) := by
  let f := g.encode c
  have h0 (j) : Before (f 0) v j := by
    by_contra hn
    exact (zero_le_I (g.lo j)).not_gt (hc.pos.mp (h.before (hc.walk 0) hn).2.2).2
  have h1 (j) : Before v (f 1) j := by
    by_contra hn
    exact (le_one_I (g.hi j)).not_gt (hc.pos.mp ((hc.walk 1).before h hn).2.1).2
  have hf : Continuous f :=
    continuous_encode (fun _ => continuous_const) (fun _ => continuous_const)
      (fun _ => continuous_const) continuous_id (fun _ => hc)
  obtain ⟨y,_,h₁,h₂⟩ := isPreconnected_closed_iff.mp isPreconnected_univ
    {y | ∀ j, Before (f y) v j} {y | ∀ j, Before v (f y) j}
    (closed_before hf continuous_const) (closed_before continuous_const hf)
    (fun y _ => (hc.walk y).total h)
    ⟨0,trivial,h0⟩ ⟨1,trivial,h1⟩
  refine ⟨y,?_⟩
  funext i
  rcases i with j|j
  · exact (h₂ j).1.antisymm (h₁ j).1
  · exact (h₁ j).2.antisymm (h₂ j).2

end Valid

end Tile

/-! ## Layer over horizontal model -/

variable {X : Type}

structure Regular (k : Set ℝ) [TopologicalSpace X] [SACoord X] (g : X → Tile J) : Prop where
  c_lo (j : J) : Continuous (fun x => (g x).lo j)
  c_hi (j : J) : Continuous (fun x => (g x).hi j)
  sa_lo (j : J) : SA k (fun x => (g x).lo j)
  sa_hi (j : J) : SA k (fun x => (g x).hi j)

namespace Layer

variable {ι : Type} [Finite ι]

def cap (S : J → Set (Set ι)) (x : ι → I) (j : J) := capacity (S j) x

def vertices (S : J → Set (Set ι)) (K : Set (Set ι)) : Set (Set (ι ⊕ J ⊕ J)) :=
  {Q | (Sum.inl ⁻¹' Q) ∈ K ∧
    (∀ j, (.inr (.inl j) ∈ Q ∨ .inr (.inr j) ∈ Q) ↔ ∃ P ∈ S j, P ⊆ Sum.inl ⁻¹' Q) ∧
    (∀ i j, i < j → .inr (.inl i) ∈ Q → .inr (.inr j) ∉ Q)}

private lemma sep {x y : I} (h : ∀ t, t < 1 → (t < x ↔ t < y)) : x = y :=
  le_antisymm
    (le_of_not_gt fun e => ((h y (e.trans_le (le_one_I _))).mp e).false)
    (le_of_not_gt fun e => ((h x (e.trans_le (le_one_I _))).mpr e).false)

variable {S : J → Set (Set ι)}

/-- Horizontal realization and vertical walk constraints, together
equivalent to a condition on all cuts. -/
lemma criterion {K} {z : ι ⊕ J ⊕ J → I} :
    z ∈ realization (vertices S K) ↔
    z ∘ Sum.inl ∈ realization K ∧ Tile.Walk (cap S (z ∘ Sum.inl)) (z ∘ Sum.inr) := by
  rw [mem_realization, mem_realization]
  constructor
  · intro h
    refine ⟨fun t ht => (h t ht).1, fun j => sep fun t ht => ?_, (h 0 proper_I).2.2⟩
    rw [lt_max_iff, cap, lt_capacity ht]
    exact (h t ht).2.1 j
  · rintro ⟨h,hw⟩ t ht
    refine ⟨h t ht, fun j => ?_, fun i j hij hi hj =>
      hw.exclude hij ((zero_le_I t).trans_lt hi) ((zero_le_I t).trans_lt hj)⟩
    have he := (lt_capacity ht (S := S j) (x := z ∘ Sum.inl))
    exact lt_max_iff.symm.trans ((iff_of_eq (congrArg (t < ·) (hw.join j))).trans he)

def lift (g : X → Tile J) (f : X → ι → I) (S : J → Set (Set ι))
    (p : X × I) : ι ⊕ J ⊕ J → I :=
  Sum.elim (f p.1) ((g p.1).encode (cap S (f p.1)) p.2)

variable {g : X → Tile J} {f : X → ι → I}
variable (hv : ∀ x, (g x).Valid (cap S (f x)))

include hv

lemma support_lift {p q} (e : support (lift g f S p) = support (lift g f S q)) :
    support (f p.1) = support (f q.1) ∧ (g p.1).profile p.2 = (g q.1).profile q.2 := by
  refine ⟨congrArg (Sum.inl ⁻¹' ·) e, ?_⟩
  funext j
  rw [← (hv p.1).pos, ← (hv q.1).pos]
  exact congrArg (.inr j ∈ ·) e

variable [TopologicalSpace X] [SACoord X]

lemma model [CompactSpace X] (hg : Regular k g) (m : Model k f) :
    Model k (lift g f S) where
  emb := by
    have hc : Continuous (fun p : X × I => (g p.1).encode (cap S (f p.1)) p.2) :=
      Tile.continuous_encode (fun j => (hg.c_lo j).comp continuous_fst)
        (fun j => (hg.c_hi j).comp continuous_fst)
        (fun _ => (continuous_capacity _).comp (m.emb.continuous.comp continuous_fst))
        continuous_snd (fun _ => hv _)
    have hl : Continuous (lift g f S) := by
      apply continuous_pi
      rintro (i|j)
      · exact (continuous_apply i).comp (m.emb.continuous.comp continuous_fst)
      · exact (continuous_apply j).comp hc
    refine (hl.isClosedEmbedding ?_).isEmbedding
    rintro ⟨x,y⟩ ⟨x',y'⟩ e
    obtain rfl : x = x' := m.emb.injective (congrArg (· ∘ Sum.inl) e)
    obtain rfl : y = y' := (hv x).injective (congrArg (· ∘ Sum.inr) e)
    rfl
  sa := by
    have sl : ∀ j, SA k (fun x => (g x).lo j) := hg.sa_lo
    have sh : ∀ j, SA k (fun x => (g x).hi j) := hg.sa_hi
    have := m.sa
    apply SA.pi
    rintro (i|j|j) <;> simp only [lift, Tile.encode, Sum.elim_inl, Sum.elim_inr, Tile.len, cap] <;>
      sadef
  realized := by
    obtain ⟨K,hK⟩ := m.realized
    refine ⟨vertices S K, Set.ext fun z => ?_⟩
    rw [criterion, ← hK]
    constructor
    · rintro ⟨⟨x,y⟩,rfl⟩
      exact ⟨mem_range_self x, (hv x).walk y⟩
    · rintro ⟨⟨x,hx⟩,hw⟩
      rw [← hx] at hw
      obtain ⟨y,hy⟩ := (hv x).range hw
      refine ⟨(x,y), ?_⟩
      funext i
      rcases i with i|j
      · exact congrFun hx i
      · exact congrFun hy j

end Layer

variable [TopologicalSpace X] [SACoord X]

/-- Inductive model construction for the cylinder. -/
theorem Tri.layer [CompactSpace X] (t : Tri k X)
    [Finite J] {g : X → Tile J} (hg : Regular k g)
    {B : Type} [Finite B] (p : B → X × I → Prop) (hp : ∀ b, SA k (p b))
    (flat : ∀ b x, (g x).Flat (fun y => p b (x,y))) :
    ∃ (ι : Type) (_ : Finite ι) (f : X × I → ι → I), Model k f ∧ ∀ b, Detect f (p b) := by
  -- Horizontal colors: active flags, and possible colors at each profile.
  let q (b : B) (c : J ⊕ J → Prop) x := ∃ y, (g x).profile y = c ∧ p b (x,y)
  obtain ⟨ι,_,f,m,hd⟩ := t (Sum.elim
    (fun j x => (g x).active j)
    (fun bc : _ × _ => q bc.1 bc.2)) (by
      have sl : ∀ j, SA k (fun x => (g x).lo j) := hg.sa_lo
      have sh : ∀ j, SA k (fun x => (g x).hi j) := hg.sa_hi
      have sp : SA k (fun z : X × I => (g z.1).profile z.2) := by
        apply SA.pi
        rintro (j|j) <;> simp only [Tile.profile, Sum.elim_inl, Sum.elim_inr] <;> sadef
      rintro (j|⟨b,c⟩)
      · change SA k (fun x => (g x).active j)
        sadef
      · change SA k (q b c)
        have : SA.Const k c := SA.pi fun _ => SA.prop_const
        unfold q
        sadef)

  choose S hS using fun j => m.exists_capacity (s := {x | (g x).active j})
    (isOpen_lt (hg.c_lo j) (hg.c_hi j)) (hd (.inl j))
  have hv : ∀ x, (g x).Valid (Layer.cap S (f x)) := fun x j => hS j x
  refine ⟨_,inferInstance,_,Layer.model hv hg m,?_⟩
  rintro b ⟨x,y⟩ ⟨x',y'⟩ e
  have eqv (u v) : p b (u,v) ↔ q b ((g u).profile v) u :=
    ⟨fun h => ⟨v,rfl,h⟩, fun ⟨_,h,hp⟩ => ((g u).profile_detect (flat b u) h).mp hp⟩
  obtain ⟨h₁,h₂⟩ := Layer.support_lift hv e
  change (g x).profile y = (g x').profile y' at h₂
  rw [eqv x y, eqv x' y', h₂]
  exact hd (.inr (b,_)) h₁

end OAI.NumberTheory.Transcendence.Geo.Cut
