module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Fusing
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotation
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Arrays

/-!
# Anchoring finite-place states

We anchor configurations by a single (arbitrary) global
configuration containing infinitely many vertices of each phase.
A state at a phase is a row against all anchors possible jointly
with that configuration.

* The lift rotations act transitively on states at the same phase,
  thanks to fusion against a spare anchor of that phase.
* Thus arbitrary states can occur jointly with the anchors.
* Two states then determine their mutual edge, by using fusion
  again (to compare two realizations, use two anchors).
* Closedness over phases then gives properness and continuity.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {Y : Type} [TopologicalSpace Y] {A : Arrays ℝ Y}
variable {R : Rotations D Y} {I J : Type}

namespace Arrays

lemma Closed.valid_closed (h : A.Closed) (I : Type) :
    IsClosed {p : (I → ℝ) × (I → I → Y) | A.Valid p.1 p.2} := by
  unfold Valid
  simp only [ofPred_forall]
  refine isClosed_iInter fun J => isClosed_iInter fun _ => isClosed_iInter fun f => ?_
  exact (h J).preimage
    (f := fun p : (I → ℝ) × (I → I → Y) => (fun i => p.1 (f i), fun i j => p.2 (f i) (f j)))
    (by fun_prop)

variable {s : I → ℝ} {e : I → I → Y}

lemma Fusion.rot_valid (h : A.Fusion R) (he : A.Valid s e) (a : I → D) :
    A.Valid (fun i => s i - time (a i)) (fun i j => R.rot (a i) (a j) (e i j)) :=
  fun _ _ f => h.rotate (he f) (a ∘ f)

/-- Two vertices as a subarray. -/
def two (i j : I) (h : i ≠ j) : Bool ↪ I :=
  ⟨Bool.rec i j, by rintro (_|_) (_|_) h' <;> first | rfl | exact (h h').elim | exact (h h'.symm).elim⟩

lemma Fusion.rev_valid (h : A.Fusion R) (he : A.Valid s e) {v} (hv : A.Valid s v)
    (i j) (hij : i ≠ j) (hq : e i j = v i j) : e j i = v j i :=
  h.reverse (he (two i j hij)) (hv (two i j hij)) hq

lemma Fusion.fuse_valid [T2Space Y] (h : A.Fusion R) (he : A.Valid s e) : Fuses R s e := by
  intro i j hij hp
  classical
  let P (l : kerTime D) (k : I) :=
    k ≠ i → k ≠ j →
      e j k = R.rot l 1 (e i k) ∧ e k j = R.rot 1 l (e k i)
  have H (c : Finset I) : ∃ l, ∀ k ∈ c, P l k := by
    let b := insert i (insert j c)
    let f : b ↪ I := ⟨_, Subtype.val_injective⟩
    obtain ⟨l, hl⟩ := h.fuse (he f) ⟨i, by simp [b]⟩ ⟨j, by simp [b]⟩
      (fun h => hij (congrArg Subtype.val h)) hp
    exact ⟨l, fun k hk hi hj => hl ⟨k, by simp [b, hk]⟩
      (fun h => hi (congrArg Subtype.val h)) (fun h => hj (congrArg Subtype.val h))⟩
  choose m hm using H
  obtain ⟨l, hl⟩ := ultra_exists (finUltra I) m
  refine ⟨l, fun k hi hj => ⟨?_, ?_⟩⟩
  · apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
      (R.tendsto hl (tendsto_const_nhds (x := 1)) tendsto_const_nhds)
    filter_upwards [mem_finUltra k] with c hk using (hm c k hk hi hj).1
  · apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds
      (R.tendsto (tendsto_const_nhds (x := 1)) hl tendsto_const_nhds)
    filter_upwards [mem_finUltra k] with c hk using (hm c k hk hi hj).2

abbrev L := ℝ × ℕ

structure Anchor (A : Arrays ℝ Y) (R : Rotations D Y) where
  w : L → L → Y
  valid : A.Valid Prod.fst w
  fusion : A.Fusion R
  closed : A.Closed

namespace Anchor

variable (W : Anchor A R)

def Extn (z : J → ℝ) (v : J ⊕ L → J ⊕ L → Y) : Prop :=
  A.Valid (Sum.elim z Prod.fst) v ∧ Restricts v Sum.inr W.w

variable {t : J → ℝ} {v : J ⊕ L → J ⊕ L → Y}

def row (v : J ⊕ L → J ⊕ L → Y) (i : J) (l : L) := v (.inl i) (.inr l)

def states : Set (ℝ × (L → Y)) :=
  {p | ∃ v, W.Extn (fun _ : Unit => p.1) v ∧ row v () = p.2}

abbrev X := ↥W.states

def phase (x : W.X) := x.val.1

lemma restrict (hv : W.Extn t v) (f : I ↪ J) :
    W.Extn (t ∘ f)
      (fun i j => v (Sum.map f id i) (Sum.map f id j)) := by
  constructor
  · have hp : Sum.elim (t ∘ f) Prod.fst =
        Sum.elim t Prod.fst ∘ (f.sumMap (.refl L)) := by
      funext i; cases i <;> rfl
    rw [hp]
    exact hv.1.restrict _
  · exact hv.2

lemma state (hv : W.Extn t v) (i) : (t i, row v i) ∈ W.states := by
  let f : Unit ↪ J := ⟨fun _ => i, fun _ _ _ => rfl⟩
  exact ⟨_, W.restrict hv f, rfl⟩

lemma rot (hv : W.Extn t v) (a : J → D) {u : J → ℝ} (hu : ∀ i, u i = t i - time (a i)) :
    W.Extn u (fun i j =>
      R.rot (Sum.elim a (fun _ => 1) i) (Sum.elim a (fun _ => 1) j) (v i j)) := by
  constructor
  · have e : Sum.elim u (Prod.fst : L → ℝ) =
        fun i => Sum.elim t Prod.fst i - time (Sum.elim a (fun _ => 1) i) := by
      funext i
      cases i <;> simp [hu]
    rw [e]
    exact W.fusion.rot_valid hv.1 _
  · exact fun i j hij => (R.one _).trans (hv.2 i j hij)

def r (x : W.X) (a : D) : W.X :=
  ⟨(x.val.1 - time a, fun l => R.rot a 1 (x.val.2 l)), by
    obtain ⟨v,hv,hx⟩ := x.property
    refine ⟨_, W.rot hv (fun _ => a) (fun _ => rfl), ?_⟩
    rw [← hx]; rfl⟩

variable [T2Space Y]
lemma fuse (hv : W.Extn t v) (i) (a : L) (ha : a.1 = t i) :
    ∃ l : kerTime D, ∀ k, k ≠ .inr a → k ≠ .inl i →
      v (.inl i) k = R.rot l 1 (v (.inr a) k) ∧
      v k (.inl i) = R.rot 1 l (v k (.inr a)) :=
  W.fusion.fuse_valid hv.1 (.inr a) (.inl i) (by simp) ha

lemma trans (p : ℝ) {x y : L → Y} (hx : (p,x) ∈ W.states) (hy : (p,y) ∈ W.states) :
    ∃ l : kerTime D, ∀ a, R.rot l 1 (x a) = y a := by
  obtain ⟨e, he, hx⟩ := hx
  obtain ⟨v, hv, hy⟩ := hy
  change _ = x at hx
  change _ = y at hy
  have H (c : Finset L) : ∃ l : kerTime D, ∀ a ∈ c, R.rot l 1 (x a) = y a := by
    obtain ⟨n,hn⟩ := (c.finite_toSet.image Prod.snd).exists_notMem
    let a : L := (p,n)
    obtain ⟨l,hl⟩ := W.fuse he () a rfl
    obtain ⟨m,hm⟩ := W.fuse hv () a rfl
    refine ⟨l⁻¹*m, fun b hb => ?_⟩
    have hab : a ≠ b := by rintro rfl; exact hn ⟨_, hb, rfl⟩
    rw [← hx, ← hy]
    unfold row
    rw [(hl _ (fun h => hab (Sum.inr.inj h).symm) (by simp)).1,
        (hm _ (fun h => hab (Sum.inr.inj h).symm) (by simp)).1, R.comp, he.2 a b hab, hv.2 a b hab]
    simp
  choose m hm using H
  obtain ⟨l,hl⟩ := ultra_exists (finUltra L) m
  refine ⟨l, fun a => tendsto_nhds_unique_of_eventuallyEq
    (R.tendsto hl (tendsto_const_nhds (x := 1)) tendsto_const_nhds) tendsto_const_nhds ?_⟩
  filter_upwards [mem_finUltra a] with c hc using hm c a hc

lemma edge_unique (hv : W.Extn t v) {e} (he : W.Extn t e) {i j} (hij : i ≠ j)
    (hi : row v i = row e i) (hj : row v j = row e j) :
    v (.inl i) (.inl j) = e (.inl i) (.inl j) := by
  let a : L := (t i, 0)
  let b : L := (t j, 1)
  have hab : a ≠ b := fun h => Nat.zero_ne_one (congrArg Prod.snd h)
  obtain ⟨l,hl⟩ := W.fuse hv i a rfl
  obtain ⟨m,hm⟩ := W.fuse he j b rfl
  have hi' : v (.inl i) (.inr b) = e (.inl i) (.inr b) := congrFun hi b
  have hj' := W.fusion.rev_valid hv.1 he.1 (.inl j) (.inr a) (by simp) (congrFun hj a)
  rw [(hl _ (by simp) (fun h => hij (Sum.inl.inj h).symm)).1,
      (hm _ (by simp) (fun h => hij (Sum.inl.inj h))).2,
      hj', (hm _ (fun h => hab (Sum.inr.inj h)) (by simp)).2, ← hi',
      (hl _ (fun h => hab (Sum.inr.inj h).symm) (by simp)).1,
      R.commute, he.2 a b hab, hv.2 a b hab]

lemma lim_extn {ι : Type} {l : Filter ι} [l.NeBot] {z : ι → J → ℝ} {w}
    (hz : Tendsto z l (𝓝 t)) (hw : Tendsto w l (𝓝 v))
    (h : ∀ i, W.Extn (z i) (w i)) : W.Extn t v := by
  constructor
  · have hp : Tendsto (fun i => Sum.elim (z i) Prod.fst) l
        (𝓝 (Sum.elim t (Prod.fst : L → ℝ))) :=
      tendsto_pi_nhds.mpr (by rintro (j|a); exact tendsto_pi_nhds.mp hz j; exact tendsto_const_nhds)
    exact (W.closed.valid_closed _).mem_of_tendsto (hp.prodMk_nhds hw)
      (Eventually.of_forall fun i => (h i).1)
  · exact fun a b hab => tendsto_nhds_unique_of_eventuallyEq
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hw _) _) tendsto_const_nhds
      (Eventually.of_forall fun i => (h i).2 a b hab)

variable [CompactSpace Y]

lemma proper : IsProperMap W.phase := by
  refine isProperMap_iff_ultrafilter.mpr ⟨continuous_subtype_val.fst, ?_⟩
  intro u t ht
  choose v hv hv' using fun x : W.X => x.property
  obtain ⟨w,hw⟩ := ultra_exists u v
  have he : W.Extn (fun _ => t) w :=
    W.lim_extn (tendsto_pi_nhds.mpr (fun _ => ht)) hw hv
  let x : W.X := ⟨_, W.state he ()⟩
  refine ⟨x,rfl,tendsto_id'.mp (tendsto_subtype_rng.mpr (ht.prodMk_nhds ?_))⟩
  have hr : Tendsto (fun x => row (v x) ()) u (𝓝 (row w ())) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hw _) _
  exact hr.congr' (Eventually.of_forall hv')

lemma exists_extn (t : J → ℝ) : ∃ v, W.Extn t v :=
  W.fusion.good.extend_valid W.valid .inr _ (fun _ => rfl)

def Displays (x : J → W.X) (v : J ⊕ L → J ⊕ L → Y) : Prop :=
  W.Extn (W.phase ∘ x) v ∧ ∀ i, row v i = (x i).val.2

lemma display (x : J → W.X) : ∃ v, W.Displays x v := by
  obtain ⟨v,hv⟩ := W.exists_extn (W.phase ∘ x)
  choose l hl using fun i => W.trans _ (W.state hv i) (x i).property
  have h : ∀ i, (W.phase ∘ x) i = (W.phase ∘ x) i - time (l i : D) := fun i => by
    rw [(mem_kerTime _).mp (l i).property, sub_zero]
  exact ⟨_, W.rot hv (fun i => l i) h, fun i => funext (hl i)⟩

def pair (x y : W.X) : Bool → W.X := Bool.rec x y

def k (x y : W.X) := (W.display (W.pair x y)).choose (.inl false) (.inl true)

lemma edge {x : J → W.X} (hv : W.Displays x v) {i j} (hij : i ≠ j) :
    W.k (x i) (x j) = v (.inl i) (.inl j) := by
  let f := two i j hij
  let v' := fun a b => v (Sum.map f id a) (Sum.map f id b)
  have h' : W.Displays (W.pair (x i) (x j)) v' := by
    rw [show W.pair (x i) (x j) = x ∘ f from funext (by rintro (_|_) <;> rfl)]
    exact ⟨W.restrict hv.1 f, fun a => hv.2 _⟩
  have H := (W.display (W.pair (x i) (x j))).choose_spec
  exact W.edge_unique H.1 h'.1 Bool.false_ne_true
    ((H.2 _).trans (h'.2 _).symm) ((H.2 _).trans (h'.2 _).symm)

lemma sep (x y : W.X) (hp : W.phase x = W.phase y)
    (he : ∀ z, W.k x z = W.k y z) : x = y := by
  refine Subtype.ext (Prod.ext hp (funext fun a => ?_))
  obtain ⟨v,hv⟩ := W.exists_extn (fun _ : Unit => a.1)
  let z : W.X := ⟨_, W.state hv ()⟩
  let q (i : Option Bool) := i.elim z (W.pair x y)
  obtain ⟨v,hv⟩ := W.display q
  obtain ⟨l,hl⟩ := W.fuse hv.1 none a rfl
  have h (b) :
      W.k (q (some b)) z = R.rot 1 l ((q (some b)).val.2 a) := by
    rw [← hv.2, ← show q none = z from rfl, W.edge hv (by simp)]
    exact (hl _ (by simp) (by simp)).2
  exact R.injective 1 l ((h false).symm.trans ((he z).trans (h true)))

lemma continuous : Continuous (Function.uncurry W.k) := by
  apply ultra_continuous
  rintro ⟨x,y⟩ u h
  let f (p : W.X × W.X) := W.pair p.1 p.2
  have hf (i) : Tendsto (fun p => (f p i).val) u (𝓝 ((W.pair x y i).val)) := by
    cases i
    · exact tendsto_subtype_rng.mp (tendsto_id'.mpr h).fst_nhds
    · exact tendsto_subtype_rng.mp (tendsto_id'.mpr h).snd_nhds
  choose v hv using fun p => W.display (f p)
  obtain ⟨w,hw⟩ := ultra_exists u v
  have hd : W.Displays (W.pair x y) w := by
    refine ⟨W.lim_extn (tendsto_pi_nhds.mpr (fun i => (hf i).fst_nhds))
      hw (fun p => (hv p).1), fun i => ?_⟩
    apply tendsto_nhds_unique_of_eventuallyEq (f := fun p => row (v p) i)
      _ (hf i).snd_nhds (Eventually.of_forall fun p => (hv p).2 i)
    exact tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hw _) _
  change Tendsto _ _ (𝓝 (W.k (W.pair x y false) (W.pair x y true)))
  rw [W.edge hd Bool.false_ne_true]
  exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hw _) _).congr'
    (Eventually.of_forall fun p => (W.edge (hv p) Bool.false_ne_true).symm)

def atlas : Atlas A where
  X := W.X
  s := W.phase
  k := W.k
  proper := W.proper
  continuous := W.continuous
  sep := W.sep _ _
  possible {J} _ t e := by
    constructor
    · intro h
      obtain ⟨v,hv,hv₁,hv₂⟩ := W.fusion.good.sum_glue (W.fusion.good.finite.mpr h) W.valid
      have he : W.Extn t v := ⟨hv,hv₂⟩
      let x : J → W.X := fun i => ⟨_, W.state he i⟩
      have hd : W.Displays x v := ⟨he,fun _ => rfl⟩
      exact ⟨x,fun _ => rfl,fun i j hij => (W.edge hd hij).trans (hv₁ i j hij)⟩
    · rintro ⟨x,hx,he⟩
      obtain ⟨v,hv⟩ := W.display x
      exact W.fusion.good.restrict (hv.1.1 (.inl)) (.refl J) hx
        (fun i j hij => (W.edge hv hij).symm.trans (he i j hij))

lemma rotate_edge (x y : W.X) (a b : D) :
    W.k (W.r x a) (W.r y b) = R.rot a b (W.k x y) := by
  let z := W.pair x y
  let d : Bool → D := Bool.rec a b
  obtain ⟨v,hv⟩ := W.display z
  let v' := fun i j =>
    R.rot (Sum.elim d (fun _ => 1) i) (Sum.elim d (fun _ => 1) j) (v i j)
  have hd : W.Displays (fun i => W.r (z i) (d i)) v' := by
    refine ⟨W.rot hv.1 d (fun _ => rfl), fun i => funext fun l => ?_⟩
    exact congrArg (R.rot _ _) (congrFun (hv.2 i) l)
  exact (W.edge hd Bool.false_ne_true).trans
    (congrArg (R.rot _ _) (W.edge hv Bool.false_ne_true).symm)

def lifts : W.atlas.Lifts R where
  r := W.r
  phase _ _ := rfl
  edge := W.rotate_edge
  one x := Subtype.ext (Prod.ext (by simp [r]) (funext fun _ => R.one _))
  mul x a b := Subtype.ext (Prod.ext (by simp [r,time_mul,sub_sub])
    (funext fun l => (R.comp ..).trans (by rw [one_mul]; rfl)))
  continuous x := by
    apply ultra_continuous
    intro l u h
    refine tendsto_subtype_rng.mpr (Tendsto.prodMk_nhds ?_ (tendsto_pi_nhds.mpr (fun i => ?_)))
    · exact tendsto_const_nhds.sub (continuous_time.continuousAt.tendsto.comp
        (tendsto_subtype_rng.mp (tendsto_id'.mpr h)))
    · exact R.tendsto (tendsto_id'.mpr h) (tendsto_const_nhds (x := 1)) tendsto_const_nhds
  trans := by
    rintro ⟨⟨p,x⟩,hx⟩ ⟨⟨q,y⟩,hy⟩ h
    change p = q at h
    subst q
    obtain ⟨l,hl⟩ := W.trans p hx hy
    exact ⟨l, Subtype.ext (Prod.ext (show p - time (l:D) = p by
      rw [(mem_kerTime _).mp l.property, sub_zero]) (funext hl))⟩

end Anchor
end Arrays

public theorem rotating_atlas_result : RotatingAtlasResult := by
  intro D _ _ _ _ Y _ _ _ A R h hc
  obtain ⟨w,hw⟩ := h.good.exists_valid Prod.fst
  let W : A.Anchor R := ⟨w,hw,h,hc⟩
  exact ⟨_,⟨W.lifts⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
