module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Atlas.AtlasBasic
import Mathlib.Topology.Algebra.Semigroup

/-!
# Symmetry extension

An atlas on supports recovers all states (up to gauge) on redundant lists.
We use glue for transitivity. For surjectivity of isometric embeddings
here we use the Ellis idempotent lemma.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology Function

namespace Atlas

variable {T Y : Type} [AddGroup T] [TopologicalSpace T] [TopologicalSpace Y]
variable {A : Arrays T Y}

structure End (M : Atlas A) where
  t : T
  f : M.X → M.X
  phase (x) : M.s (f x) = t + M.s x
  edge (x y) : M.k (f x) (f y) = M.k x y

namespace End

variable {M : Atlas A}

lemma ext {a b : M.End} (ht : a.t = b.t) (hf : ∀ x, a.f x = b.f x) : a = b := by
  replace hf := funext hf
  cases a; cases b; cases ht; cases hf; rfl

instance : Monoid M.End where
  one := ⟨0, id, fun _ => (zero_add _).symm, fun _ _ => rfl⟩
  mul a b := {
    t := a.t + b.t
    f := fun x => a.f (b.f x)
    phase := by intro x; rw [phase, phase, add_assoc]
    edge := by intro x y; rw [edge, edge] }
  one_mul a := ext (zero_add a.t) fun _ => rfl
  mul_one a := ext (add_zero a.t) fun _ => rfl
  mul_assoc a b c := ext (add_assoc a.t b.t c.t) fun _ => rfl

lemma t_mul (a b : M.End) : (a * b).t = a.t + b.t := rfl

lemma f_mul (a b : M.End) (x) : (a * b).f x = a.f (b.f x) := rfl

lemma inj (a : M.End) : Injective a.f := by
  intro x y e
  refine M.sep (add_left_cancel (a := a.t) ?_) (fun z => ?_)
  · rw [← a.phase, ← a.phase, e]
  · rw [← a.edge, ← a.edge y, e]

lemma idem (a : M.End) (ha : a * a = a) : a = 1 :=
  ext (add_left_cancel (a := a.t) (by rw [← t_mul, ← t_mul, mul_one, ha]))
    fun x => a.inj (by rw [← f_mul, ← f_mul, mul_one, ha])

def embed (a : M.End) := (a.t, a.f)

instance : TopologicalSpace M.End := .induced embed inferInstance

lemma embedding : IsEmbedding (embed (M := M)) :=
  ⟨⟨rfl⟩, fun _ _ h => ext (congrArg Prod.fst h) (congrFun (congrArg Prod.snd h))⟩

lemma tendsto_iff {ι : Type*} {l : Filter ι} {a : ι → M.End} {b : M.End} :
    Tendsto a l (𝓝 b) ↔ Tendsto (fun i => (a i).t) l (𝓝 b.t) ∧
      ∀ x, Tendsto (fun i => (a i).f x) l (𝓝 (b.f x)) := by
  rw [embedding.tendsto_nhds_iff]
  exact ⟨fun h => ⟨h.fst_nhds, tendsto_pi_nhds.mp h.snd_nhds⟩,
    fun h => h.1.prodMk_nhds (tendsto_pi_nhds.mpr h.2)⟩

instance [T2Space T] : T2Space M.End := embedding.t2Space

variable [IsTopologicalAddGroup T]

lemma right_cont (c : M.End) : Continuous (· * c) := by
  refine continuous_iff_continuousAt.mpr fun a => tendsto_iff.mpr ?_
  have h := tendsto_iff.mp (tendsto_id (x := 𝓝 a))
  exact ⟨h.1.add_const c.t, fun x => h.2 (c.f x)⟩

variable [T2Space Y]

lemma proper : IsProperMap (t (M := M)) := by
  refine isProperMap_iff_ultrafilter.mpr ⟨embedding.continuous.fst, ?_⟩
  intro u r hr
  choose f hf hf' using fun x : M.X => ultra_lift (u := u) (x := fun a => a.f x)
    M.proper (y := r + M.s x) (by simp only [phase]; exact hr.add_const _)
  have he (x y) : M.k (f x) (f y) = M.k x y := by
    apply tendsto_nhds_unique_of_eventuallyEq (M.tendsto (hf' x) (hf' y)) tendsto_const_nhds
    exact Eventually.of_forall fun a => a.edge x y
  let a : M.End := ⟨r, f, hf, he⟩
  exact ⟨a,rfl,tendsto_id'.mp (tendsto_iff.mpr ⟨hr, hf'⟩)⟩

variable {I : Type}

omit [IsTopologicalAddGroup T] in
/-- Extend a match on a list covering the atlas (with redundancy)
to an endomorphism; for now record that rows are compatible. -/
lemma extend (x y : I → M.X) (r : T)
    (hall : ∀ z, ∀ s : Finset I, ∃ i ∉ s, x i = z)
    (hp : ∀ i, M.s (y i) = r + M.s (x i))
    (he : ∀ i j, i ≠ j → M.k (y i) (y j) = M.k (x i) (x j)) :
    ∃ a : M.End, a.t = r ∧ ∀ i z, M.k (y i) (a.f z) = M.k (x i) z := by
  choose p hp₁ hp₂ using hall
  choose f hf hf' using fun z : M.X => ultra_lift (u := finUltra I)
    (x := fun s => y (p z s)) M.proper (y := r + M.s z)
    (by simp only [hp,hp₂]; exact tendsto_const_nhds)
  have h (i : I) (z) : M.k (y i) (f z) = M.k (x i) z := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (M.tendsto tendsto_const_nhds (hf' z)) tendsto_const_nhds
    filter_upwards [mem_finUltra i] with s hi
    rw [he, hp₂]
    exact fun e => hp₁ z s (e ▸ hi)
  refine ⟨⟨r, f, hf, ?_⟩, rfl, h⟩
  intro x' z
  apply tendsto_nhds_unique_of_eventuallyEq
    (M.tendsto (hf' x') tendsto_const_nhds) tendsto_const_nhds
  exact Eventually.of_forall fun s => (h _ _).trans (by rw [hp₂])

lemma redundant {Z : Type} (z : Z) (s : Finset (Z × ℕ)) :
    ∃ i ∉ s, i.1 = z := by
  obtain ⟨n,hn⟩ := (s.finite_toSet.image Prod.snd).exists_notMem
  exact ⟨(z,n), fun m => hn ⟨_,m,rfl⟩, rfl⟩

variable [h : Fact A.Good]

omit [IsTopologicalAddGroup T] in
lemma over (r : T) : ∃ a : M.End, a.t = r := by
  let x : M.X × ℕ → M.X := Prod.fst
  obtain ⟨y,hp,he⟩ := M.realize h.out (h.out.translate_valid (M.valid x) r)
  obtain ⟨a,ha,-⟩ := extend x y r redundant hp he
  exact ⟨a,ha⟩

variable [T2Space T]

lemma left_inv (a : M.End) : ∃ b, b * a = 1 := by
  let s := (t : M.End → T) ⁻¹' {-a.t}
  have ns : s.Nonempty := over _
  have cs : IsCompact s := proper.isCompact_preimage isCompact_singleton
  obtain ⟨_, ⟨b, hb, rfl⟩, hid⟩ := exists_idempotent_in_compact_subsemigroup
    right_cont ((· * a) '' s) (ns.image _) (cs.image (right_cont _)) (by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      refine ⟨x*a*y, ?_, mul_assoc ..⟩
      change x.t = _ at hx
      change (x*a*y).t = -a.t
      rw [t_mul, t_mul, hx, neg_add_cancel, zero_add]
      exact hy)
  exact ⟨b, idem _ hid⟩

instance : Group M.End where
  inv a := (left_inv a).choose
  inv_mul_cancel a := (left_inv a).choose_spec

lemma surj_f (a : M.End) : Surjective a.f :=
  fun x => ⟨a⁻¹.f x, by rw [← f_mul, mul_inv_cancel]; rfl⟩

lemma recover (x y : I → M.X) (r : T)
    (hall : ∀ z, ∀ s : Finset I, ∃ i ∉ s, x i = z)
    (hp : ∀ i, M.s (y i) = r + M.s (x i))
    (he : ∀ i j, i ≠ j → M.k (y i) (y j) = M.k (x i) (x j)) :
    ∃ a : M.End, a.t = r ∧ ∀ i, y i = a.f (x i) := by
  obtain ⟨a,rfl,ha⟩ := extend x y r hall hp he
  refine ⟨a, rfl, fun i => M.sep (by rw [hp,phase]) ?_⟩
  rintro z
  obtain ⟨z,rfl⟩ := a.surj_f z
  rw [ha, edge]

lemma tendsto_f {u : Ultrafilter I} {a : I → M.End} {b : M.End} {x : I → M.X} {y : M.X}
    (ha : Tendsto a u (𝓝 b)) (hx : Tendsto x u (𝓝 y)) :
    Tendsto (fun i => (a i).f (x i)) u (𝓝 (b.f y)) := by
  obtain ⟨ha₁, ha₂⟩ := tendsto_iff.mp ha
  obtain ⟨z,hz,hz'⟩ := ultra_lift (u := u) (x := fun i => (a i).f (x i))
    M.proper (y := M.s (b.f y)) (by
      simp only [phase]; exact ha₁.add (M.proper.continuous.continuousAt.tendsto.comp hx))
  have : z = b.f y := by
    apply M.sep hz
    intro w
    obtain ⟨w,rfl⟩ := b.surj_f w
    rw [edge]
    exact tendsto_nhds_unique_of_eventuallyEq (M.tendsto hz' (ha₂ w))
      (M.tendsto hx tendsto_const_nhds) (Eventually.of_forall fun i => (a i).edge ..)
  rwa [this] at hz'

instance : ContinuousMul M.End := by
  constructor
  refine ultra_continuous fun ab u h => ?_
  replace h := tendsto_id'.mpr h
  have ha := h.fst_nhds
  have hb := tendsto_iff.mp h.snd_nhds
  exact tendsto_iff.mpr ⟨(tendsto_iff.mp ha).1.add hb.1,
    fun x => by simp only [f_mul]; exact tendsto_f ha (hb.2 x)⟩

lemma t_inv (a : M.End) : a⁻¹.t = -a.t := by
  apply eq_neg_of_add_eq_zero_left
  rw [← t_mul, inv_mul_cancel]; rfl

instance : IsTopologicalGroup M.End where
  continuous_inv := by
    refine ultra_continuous fun a u h => ?_
    replace h := tendsto_id'.mpr h
    obtain ⟨b,-,hb⟩ := ultra_lift (u := u) (x := fun a => a⁻¹)
      proper (y := -a.t) (by simp only [t_inv]; exact (tendsto_iff.mp h).1.neg)
    have : b = a⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      exact tendsto_nhds_unique_of_eventuallyEq (hb.mul h) tendsto_const_nhds
        (Eventually.of_forall fun a => inv_mul_cancel _)
    exact this ▸ hb

lemma redundant_option {Z : Type} (z₀ z : Z) (s : Finset (Option (Z × ℕ))) :
    ∃ i ∉ s, i.elim z₀ Prod.fst = z := by
  obtain ⟨n,hn⟩ := (s.finite_toSet.image (fun i => i.elim 0 Prod.snd)).exists_notMem
  exact ⟨some (z,n), fun m => hn ⟨_,m,rfl⟩, rfl⟩

lemma trans_fiber [CompactSpace Y] (x y : M.X) (hxy : M.s x = M.s y) :
    ∃ a : M.End, a.f x = y := by
  let I := M.X × ℕ
  let X : Option I → M.X := fun i => i.elim x Prod.fst
  let Y' : Option I → M.X := fun i => i.elim y Prod.fst
  let f : Option I ↪ Option (I ⊕ I) :=
    ⟨Option.map Sum.inl, by rintro (_|_) (_|_) he <;> simp_all⟩
  let g : Option I ↪ Option (I ⊕ I) :=
    ⟨Option.map Sum.inr, by rintro (_|_) (_|_) he <;> simp_all⟩
  have hd : (range f ∩ range g).Subsingleton := by
    refine subsingleton_singleton (a := none) |>.anti ?_
    rintro _ ⟨⟨(_|_),rfl⟩,⟨(_|_),he⟩⟩
    · rfl
    all_goals cases he
  let s (i : Option (I ⊕ I)) := M.s (i.elim x (Sum.elim Prod.fst Prod.fst))
  have hf (i) : s (f i) = M.s (X i) := by cases i <;> rfl
  have hg (i) : s (g i) = M.s (Y' i) := by cases i; exact hxy; rfl
  obtain ⟨e,he,h₁,h₂⟩ := h.out.global_glue (M.valid X) (M.valid Y') f g hd s hf hg
  obtain ⟨z,hz,hz'⟩ := M.realize h.out he
  obtain ⟨a,-,ha⟩ := recover X (fun i => z (f i)) 0 (redundant_option x)
    (fun i => (hz _).trans (by rw [zero_add, hf]))
    (fun i j hij => (hz' _ _ (f.injective.ne hij)).trans (h₁ i j hij))
  obtain ⟨b,-,hb⟩ := recover Y' (fun i => z (g i)) 0 (redundant_option y)
    (fun i => (hz _).trans (by rw [zero_add, hg]))
    (fun i j hij => (hz' _ _ (g.injective.ne hij)).trans (h₂ i j hij))
  have e : a.f x = b.f y := (ha none).symm.trans (hb none)
  exact ⟨b⁻¹*a, by rw [f_mul, e, ← f_mul, inv_mul_cancel]; rfl⟩

def action (M : Atlas A) [CompactSpace Y] : M.Action where
  G := M.End
  t := t
  act := f
  t_mul := t_mul
  act_one _ := rfl
  act_mul := f_mul
  proper := proper
  continuous := ultra_continuous fun _ _ h =>
    tendsto_f (tendsto_id'.mpr h).fst_nhds (tendsto_id'.mpr h).snd_nhds
  phase := phase
  edge := edge
  faithful := by
    intro a b he
    obtain ⟨x,-⟩ := M.surj h.out 0
    exact ext (add_right_cancel (b := M.s x) (by rw [← phase, ← phase, he])) (congrFun he)
  recovery := recover
  trans x y := by
    obtain ⟨a,ha⟩ := over (M := M) (M.s y - M.s x)
    obtain ⟨b,hb⟩ := trans_fiber (a.f x) y (by rw [phase, ha, sub_add_cancel])
    exact ⟨b*a, hb⟩

end End
end Atlas

public theorem action_result : ActionResult := by
  intro T Y _ _ _ _ _ _ _ A h M
  have : Fact A.Good := ⟨h⟩
  exact ⟨Atlas.End.action M⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
