module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.SameCalls
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.EdgeOps

/-!
# Support consequences of the ordinary laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology MeasureTheory
open scoped ENNReal Pointwise
variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]

variable {I J K : Type}

namespace Edges

variable {z : I → ℝ} {E : Edges D I}

/-- Two outcomes agree on a subarray. -/
def Match (E : Edges D I) (s : Set I) (x y : E.space) :=
  ∀ i ∈ s, ∀ j ∈ s, E.S i j x = E.S i j y

lemma Good.match_of_read (h : E.Good z) {s : Set I} {x y : E.space}
    (he : ∀ p : Probe D z, p.On s → E.read p x = E.read p y) :
    E.Match s x y := by
  intro i hi j hj
  by_cases hij : i = j
  · subst j; rw [h.self,h.self]
  exact (h.local_edge hij x).ext (h.local_edge hij y) (isOpen_allowed ..)
    (fun f hf => he ⟨i,j,f,hij,hf⟩ ⟨hi,hj⟩)

namespace Glue

/-- Tagged reading for testing independence. -/
structure Tag (D : Type) [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
    (z : I → ℝ) (s t : Set I) where
  p : Probe D z
  side : Bool
  loc : p.On (if side then s else t)

variable {s t : Set I}

def val2 (E : Edges D I) (a : Tag D z s t) (xy : E.space × E.space) :=
  if a.side then E.read a.p xy.1 else -E.read a.p xy.2

def val (E : Edges D I) (a : Tag D z s t) (x : E.space) :=
  val2 E a (x,x)

lemma cont2 (h : E.Good z) (a : Tag D z s t) : Continuous (val2 E a) :=
  (by
    unfold val2
    by_cases ha : a.side
    · simp only [ite_eq_left ha]
      exact (h.continuous _).comp continuous_fst
    · simp only [ite_eq_right ha]
      exact ((h.continuous _).comp continuous_snd).neg)

lemma cont (h : E.Good z) (a : Tag D z s t) : Continuous (val E a) :=
  (cont2 h a).comp (continuous_id.prodMk continuous_id)

lemma match_both (h : E.Good z) {x : E.space} {y : E.space × E.space}
    (he : ∀ a : Tag D z s t, val E a x = val2 E a y) :
    E.Match s x y.1 ∧ E.Match t x y.2 :=
  ⟨h.match_of_read (fun p hp => he ⟨p,true,hp⟩),
    h.match_of_read (fun p hp => neg_injective (he ⟨p,false,hp⟩))⟩

lemma calls (hg : E.Glue z) (h : E.Good z) (hd : (s ∩ t).Subsingleton) :
    SameCalls E.mean (E.mean.prod E.mean) (K := Tag D z s t) (val E) (val2 E) := by
  intro ι _ a c
  rw [Mean.expect_prod]
  swap
  · exact (continuous_const.sub (continuous_finsetSum _ (fun _ _ => cont2 h _))).max
      continuous_const
  let p (i : {i // (a i).side}) := (a i).p
  let q (i : {i // ¬(a i).side}) := (a i).p
  have hp (i) : (p i).On s := by simpa [i.property] using (a i).loc
  have hq (i) : (q i).On t := by simpa [i.property] using (a i).loc
  have eq (x : E.space × E.space) :
      (∑ i, val2 E (a i) x) =
        (∑ i, E.read (p i) x.1) - ∑ i, E.read (q i) x.2 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i => (a i).side = true),
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    exact congrArg₂ (·+·) (Finset.sum_congr rfl fun i _ => ite_eq_left i.property)
      (Finset.sum_congr rfl fun i _ => ite_eq_right i.property)
  simp_rw [val, eq]
  exact hg s t hd p q hp hq c

lemma join (hg : E.Glue z) (h : E.Good z) (hd : (s ∩ t).Subsingleton)
    (x y : E.space) : ∃ w, E.Match s w x ∧ E.Match t w y := by
  obtain ⟨w,hw⟩ := SameCalls.realize (SameCalls.symm (hg.calls h hd)) (cont2 h) (cont h)
    (E.full.prod E.full) (x,y)
  exact ⟨w, match_both h (fun a => (hw a).symm)⟩

lemma indep (hg : E.Glue z) (h : E.Good z) (hd : (s ∩ t).Subsingleton)
    {f g : E.space → ℝ} (cf : Continuous f) (cg : Continuous g)
    (hf : ∀ x y, E.Match s x y → f x = f y) (hg' : ∀ x y, E.Match t x y → g x = g y) :
    E.mean.expect (fun x => f x * g x) = E.mean.expect f * E.mean.expect g := by
  rw [← Mean.expect_prod_mul _ _ cf cg]
  apply SameCalls.upgrade (hg.calls h hd) (cont h) (cont2 h) E.full (E.full.prod E.full) (cf.mul cg)
  intro x y e
  obtain ⟨h₁,h₂⟩ := match_both h e
  rw [Pi.mul_apply,hf _ _ h₁,hg' _ _ h₂]

end Glue

end Edges

namespace Experiments.Ordinary

variable {E : Experiments D}
variable [Finite I] [Finite J] {x : I → ℝ} {z : J → ℝ}

omit [Finite I] in
lemma pad_cont (h : E.Ordinary) (hz : ∀ i, 0 < z i) (e : I ↪ J)
    (he : ∀ i, z (e i) = x i) (p : Probe D x) :
    Continuous ((E.atPrice z).score (e p.i) (e p.j) p.f) :=
  (h.good z hz).continuous_score (e.injective.ne p.distinct) (by rw [he,he]; exact p.test)

lemma pad_match (h : E.Ordinary) (hz : ∀ i, 0 < z i) (e : I ↪ J)
    (he : ∀ i, z (e i) = x i) (u v)
    (hm : ∀ p : Probe D x,
      (E.atPrice x).read p u = (E.atPrice z).score (e p.i) (e p.j) p.f v)
    (i j) :
    (E.atPrice x).S i j u = (E.atPrice z).S (e i) (e j) v := by
  have hx := h.good x (fun i => he i ▸ hz _)
  by_cases hij : i = j
  · subst j
    rw [hx.self,(h.good z hz).self]
    simp [addresses,he]
  have hl := (h.good z hz).local_edge (e.injective.ne hij) v
  rw [he,he] at hl
  exact (hx.local_edge hij _).ext hl (isOpen_allowed ..)
    (fun f hf => hm ⟨i,j,f,hij,hf⟩)

lemma extend (h : E.Ordinary) (hz : ∀ i, 0 < z i) (e : I ↪ J)
    (he : ∀ i, z (e i) = x i) (u) :
    ∃ v, ∀ i j, (E.atPrice x).S i j u = (E.atPrice z).S (e i) (e j) v := by
  have hx := h.good x (fun i => he i ▸ hz _)
  obtain ⟨v,hv⟩ := SameCalls.realize (h.pad x z hz e he)
    hx.continuous (h.pad_cont hz e he) (E.atPrice x).full u
  exact ⟨v,h.pad_match hz e he u v hv⟩

lemma restrict (h : E.Ordinary) (hz : ∀ i, 0 < z i) (e : I ↪ J)
    (he : ∀ i, z (e i) = x i) (v) :
    ∃ u, ∀ i j, (E.atPrice x).S i j u = (E.atPrice z).S (e i) (e j) v := by
  have hx := h.good x (fun i => he i ▸ hz _)
  obtain ⟨u,hu⟩ := SameCalls.realize (SameCalls.symm (h.pad x z hz e he))
    (h.pad_cont hz e he) hx.continuous (E.atPrice z).full v
  exact ⟨u,h.pad_match hz e he u v (fun p => (hu p).symm)⟩

lemma expect_pad (h : E.Ordinary) (hz : ∀ i, 0 < z i) (e : I ↪ J)
    (he : ∀ i, z (e i) = x i)
    {f : (E.atPrice x).space → ℝ} {g : (E.atPrice z).space → ℝ} (cf : Continuous f)
    (hm : ∀ u v, (∀ i j, (E.atPrice x).S i j u = (E.atPrice z).S (e i) (e j) v) →
      f u = g v) :
    (E.atPrice x).mean.expect f = (E.atPrice z).mean.expect g :=
  SameCalls.upgrade (h.pad x z hz e he)
    (h.good x (fun i => he i ▸ hz _)).continuous (h.pad_cont hz e he)
    (E.atPrice x).full (E.atPrice z).full cf
    (fun u v huv => hm u v (h.pad_match hz e he u v huv))

lemma join (h : E.Ordinary) [Finite K] {y : K → ℝ} (hy : ∀ i, 0 < y i)
    (a : I ↪ K) (b : J ↪ K) (ha : ∀ i, y (a i) = x i) (hb : ∀ j, y (b j) = z j)
    (hd : (range a ∩ range b).Subsingleton) (u v) :
    ∃ w, (∀ i j, (E.atPrice y).S (a i) (a j) w = (E.atPrice x).S i j u) ∧
      (∀ i j, (E.atPrice y).S (b i) (b j) w = (E.atPrice z).S i j v) := by
  obtain ⟨u',hu'⟩ := h.extend hy a ha u
  obtain ⟨v',hv'⟩ := h.extend hy b hb v
  obtain ⟨w,h₁,h₂⟩ := Edges.Glue.join (h.glue y hy) (h.good y hy) hd u' v'
  exact ⟨w, fun i j => (h₁ _ ⟨i,rfl⟩ _ ⟨j,rfl⟩).trans (hu' i j).symm,
    fun i j => (h₂ _ ⟨i,rfl⟩ _ ⟨j,rfl⟩).trans (hv' i j).symm⟩

lemma transform_cont (h : E.Ordinary) {y : I → ℝ} (hy : ∀ i, 0 < y i)
    {c : ℝ} (hc : 0 < c) (a : I → D) (ha : ∀ i, y i * scale (a i) = c * x i) (p : Probe D x) :
    Continuous ((E.atPrice y).score p.i p.j (liftTest (a p.i) (a p.j) p.f)) :=
  (h.good y hy).continuous_score p.distinct
    (p.test.liftTest _ _ hc.ne' (ha _) (ha _))

lemma transform_support (h : E.Ordinary) (hx : ∀ i, 0 < x i) {y : I → ℝ}
    (hy : ∀ i, 0 < y i)
    (c : ℝ) (hc : 0 < c) (a : I → D) (ha : ∀ i, y i * scale (a i) = c * x i)
    (u) :
    ∃ v, ∀ i j, i ≠ j → ∀ f, NTest (allowed (x i) (x j)) f →
      (E.atPrice y).score i j (liftTest (a i) (a j) f) v = c * (E.atPrice x).score i j f u := by
  obtain ⟨v,hv⟩ := SameCalls.realize (h.transform x y hx c hc a ha)
    (fun p => continuous_const.mul ((h.good x hx).continuous p))
    (h.transform_cont hy hc a ha) (E.atPrice x).full u
  exact ⟨v, fun i j hij f hf => (hv ⟨i,j,f,hij,hf⟩).symm⟩

end Experiments.Ordinary

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
