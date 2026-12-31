module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.LocalLawState
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.SameCalls
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.EdgeOps

/-!
# Kernel state calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology _root_.MeasureTheory

section

variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
variable [T2Space G] [T2Space H]

lemma haar_of_invariant (m : Mean G)
    (hm : ∀ a : G, ∀ f, Continuous f → m.expect (fun x => f (a*x)) = m.expect f) :
    m = Haar G := by
  refine Mean.ext fun f cf => ?_
  simpa only [hm _ f cf, haar_right _ cf, Mean.expect_const] using
    (Haar G).swap m (f := fun a x => f (a*x))
      (cf.comp (continuous_fst.mul continuous_snd))

omit [T2Space G] in
lemma haar_onto {p : G → H} (cp : Continuous p) (hp : Function.Surjective p)
    (mul : ∀ a b, p (a*b) = p a * p b) {f : H → ℝ} (cf : Continuous f) :
    (Haar G).expect (fun x => f (p x)) = (Haar H).expect f := by
  rw [← Mean.expect_map _ p cp cf]
  congr 1
  refine haar_of_invariant _ ?_
  rintro b g cg
  obtain ⟨a,rfl⟩ := hp b
  rw [Mean.expect_map, Mean.expect_map _ _ _ cg]; swap; · fun_prop
  simpa only [Function.comp_def, mul] using haar_left a (cg.comp cp)

lemma haar_proj {I J : Type} (e : J ↪ I) {f : (J → G) → ℝ} (cf : Continuous f) :
    (Haar (I → G)).expect (fun x => f (fun j => x (e j))) = (Haar (J → G)).expect f :=
  haar_onto (continuous_pi fun j => continuous_apply (e j))
    (fun x => ⟨Function.extend e x 1, funext fun _ => e.injective.extend_apply ..⟩)
    (fun _ _ => rfl) cf

end

namespace Kernel

attribute [local irreducible] score

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {K : Kernel D G} {E : Experiments D}
variable {p q : ℝ} {f : D → ℝ} {x y x' y' : G} {I : Type}

structure Good (K : Kernel D G) (E : Experiments D) : Prop extends K.Presents E where
  ord : E.Ordinary

omit [Setup D] [Group D] [TopologicalSpace D] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] in
lemma score_eq (h : K.S p q x y = K.S p q x' y') (f : D → ℝ) :
    K.score p q f x y = K.score p q f x' y' := by
  rw [score, score, h]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
lemma score_nonneg (hf : NTest (allowed p q) f) : 0 ≤ K.score p q f x y := by
  rw [score]; exact integral_nonneg hf.nonneg

namespace Good

variable (H : K.Good E)
include H

lemma act (hp : 0 < p) (hq : 0 < q) (f : D → ℝ) (a x y) :
    K.score p q f (a * x) (a * y) = K.score p q f x y :=
  score_eq (H.gauge hp hq a x y) f

lemma ext (hp : 0 < p) (hq : 0 < q)
    (h : ∀ f, NTest (allowed p q) f → K.score p q f x y = K.score p q f x' y') :
    K.S p q x y = K.S p q x' y' := by
  simp only [score] at h
  exact (H.loc hp hq x y).ext (H.loc hp hq x' y') (isOpen_allowed ..) h

lemma cont (hp : 0 < p) (hq : 0 < q) (hf : NTest (allowed p q) f)
    {X : Type} [TopologicalSpace X] {x y : X → G} (cx : Continuous x) (cy : Continuous y) :
    Continuous (fun a => K.score p q f (x a) (y a)) :=
  continuous_iff_continuousAt.mpr fun a =>
    (H.continuous hp hq hf (x a) (y a)).tendsto.comp
      (continuous_const.prodMk (cx.prodMk cy)).continuousAt

lemma cread (z : I → ℝ) (hz : ∀ i, 0 < z i) (P : Probe D z) :
    Continuous (K.read P) :=
  H.cont (hz _) (hz _) P.test (continuous_apply P.i) (continuous_apply P.j)

lemma check (hp : 0 < p) (hq : 0 < q) (hf : NTest (allowed p q) f) (x y) :
    K.score p q f x y = K.score q p (checkTest f) y x := by
  let z : Bool → ℝ := fun i => if i then p else q
  have hz : ∀ i, 0 < z i := by rintro (_|_); exact hq; exact hp
  let A := H.ord.good z hz
  obtain ⟨ω,hω⟩ := (H.calls z hz).realize (H.cread z hz) A.continuous (full_haar _)
    (fun i => if i then x else y)
  exact (hω ⟨true, false, f, by decide, hf⟩).trans
    ((A.check _ ω).symm.trans
      (hω ⟨false, true, checkTest f, by decide, hf.checkTest⟩).symm)

lemma alias_eq (hp : 0 < p) (hq : 0 < q) (hf : NTest (allowed p q) f)
    (hx : K.Alias x x') (hy : K.Alias y y') :
    K.score p q f x y = K.score p q f x' y' := by
  rw [score_eq (hx p q hp hq y) f, H.check hp hq hf, H.check hp hq hf x' y',
    score_eq (hy q p hq hp x')]

lemma closed : IsClosed {v : G × G | K.Alias v.1 v.2} := by
  unfold Alias
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun p => isClosed_iInter fun q => isClosed_iInter fun hp =>
    isClosed_iInter fun hq => isClosed_iInter fun y => ?_
  have e (x x') : K.S p q x y = K.S p q x' y ↔ ∀ f, NTest (allowed p q) f →
      K.score p q f x y = K.score p q f x' y :=
    ⟨fun h f _ => score_eq h f, H.ext hp hq⟩
  simp only [e, ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun hf =>
    isClosed_eq (H.cont hp hq hf continuous_fst continuous_const)
      (H.cont hp hq hf continuous_snd continuous_const)

variable [T2Space G]

lemma calls_more {J : Type} [Finite J] (z : J → ℝ) (hz : ∀ j, 0 < z j) (e : J ↪ I) :
    SameCalls (Haar (I → G)) (E.atPrice z).mean
      (fun (P : Probe D z) u => K.read P (u ∘ e)) (E.atPrice z).read := by
  intro ι _ p c
  rw [← H.calls z hz p c]
  exact haar_proj e ((continuous_const.sub
    (continuous_finsetSum _ fun i _ => H.cread z hz (p i))).max continuous_const)

lemma avg (hp : 0 < p) (hq : 0 < q) (hf : NTest (allowed p q) f) :
    (Haar G).expect (fun x => K.score p q f x 1) = avgTest p q f := by
  let z : Bool → ℝ := fun i => if i then p else q
  have hz : ∀ i, 0 < z i := by rintro (_|_); exact hq; exact hp
  let P : Probe D z := ⟨true,false,f,by decide,hf⟩
  let h := (H.calls z hz).comp (H.cread z hz) (H.ord.good z hz).continuous
    (continuous_apply P)
  let m := Haar (Bool → G)
  suffices (Haar G).expect (fun x => K.score p q f x 1) = m.expect (K.read P) from
    this.trans (h.trans (H.ord.avg z hz P))
  let k x := K.score p q f x 1
  have c : Continuous k := H.cont hp hq hf continuous_id continuous_const
  let F (y : Bool → G) (x : G) := k ((y false)⁻¹ * y true * x)
  have cF : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F
    fun_prop
  have l y : (Haar G).expect (F y) = (Haar G).expect k := haar_left _ c
  have r x : m.expect (fun y => F y x) = m.expect (K.read P) := by
    refine Eq.trans ?_ (haar_right (fun i => if i then x else 1) (H.cread z hz P))
    apply m.congr
    intro y
    change K.score p q f ((y false)⁻¹ * y true * x) 1 =
      K.score p q f (y true * x) (y false * 1)
    rw [← H.act hp hq f (y false)]
    simp [mul_assoc]
  simpa only [l, r, Mean.expect_const] using m.swap (Haar G) cF

end Good

lemma allowed_scale {c : ℝ} (hc : c ≠ 0) (p q : ℝ) :
    allowed (D := D) (c*p) (c*q) = allowed p q := by
  ext a
  simp only [allowed, mem_ofPred_eq, mul_left_comm _ c, ne_eq,
    mul_right_inj' hc]

end Kernel

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
