module

public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Reading
import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.SupportLaw.SupportMany
import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util

/-!
# Soundness of the symbolic desk
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Desk
open Collapse

/-- Chosen measurement, defaulting to zero when no reading exists. -/
def read (P : Desk) (D : TriCat) (S : P.E → D → Prop) (χ : D → P.Poly)
    (s : P.Script) : D → P.Poly :=
  open Classical in if h : ∃ Q, P.Reads D S χ s Q then h.choose else 0

namespace Laws

variable {P : Desk} {D : TriCat} {S : P.E → D → Prop} {χ : D → P.Poly}
  (h : P.Laws D S χ)
  {r : List P.E} {a b : P.Poly}
  {s t w : P.Script} {Q R W : D → P.Poly}
include h

lemma addOn (A : D → Prop) : D.AddOn A χ :=
  fun _ _ _ _ _ _ e => h.add e

lemma diff_addOn (A : D → Prop) (a : P.Poly) :
    D.AddOn A (fun X => Euler.diff a (χ X)) := by
  intro _ _ _ _ _ _ e
  simp only [h.add e,map_add]

lemma zeroOn (i : P.ZeroOn r a) : ∀ X, Joint S r X → Euler.diff a (χ X) = 0 := by
  induction i with
  | zero => simp
  | add _ _ i j =>
      intro X x
      rw [map_add, LinearMap.add_apply,i X x,j X x,add_zero]
  | mul _ _ i =>
      intro X x
      rw [Euler.diff_mul,i X x,map_zero]
  | line t => exact fun X x => h.line t X x.1
  | empty =>
      intro X x
      rw [SupportLaw.zero_of_addOn (h.addOn _) x (h.zero x.1),map_zero]
  | apart t =>
      intro X x
      rw [h.apart t X x.1 x.2.1,map_zero]
  | mono t _ i =>
      exact fun X x => i X <| Joint.iff_forall.mpr fun d hd =>
        h.toSupportLaw.of_joint (t d hd) X x
  | cover t _ _ i j =>
      exact (h.toSupportLaw.glue_of_dom t).unique (R := fun _ => 0)
        (h.diff_addOn _ _) (fun _ _ _ _ _ _ _ => (add_zero _).symm) i j
  | factor _ i =>
      exact h.factor _ _ _ i

lemma equal (i : P.ZeroOn r (a - b)) (X) (x : Joint S r X) :
    Euler.diff a (χ X) = Euler.diff b (χ X) := by
  have t := h.zeroOn i X x
  rwa [map_sub, LinearMap.sub_apply, sub_eq_zero] at t

lemma to_top (hr : r ≠ []) : Joint S r ≤ S P.top := by
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil r hr
  exact h.toSupportLaw.of_joint ⟨d,hd,P.dom_top d⟩

lemma to_cover (hs : P.Sound s) (hr : r ≠ []) :
    Joint S r ≤ S (s.map Prod.fst).sum :=
  (h.to_top hr).trans (h.mono hs.cover)

lemma exists_reads (hs : P.Sound s) : ∃ Q, P.Reads D S χ s Q := by
  obtain ⟨Q,hq,k⟩ := h.toSupportLaw.glue_list [P.top] s Prod.fst (h.to_cover hs (by simp))
    (fun i X => Euler.diff i.2 (χ X))
    (fun _ _ => h.diff_addOn _ _)
    (fun _ ha _ hb X x => h.equal (hs.overlap ha hb) X ⟨x.1,x.2.1,trivial⟩)
  exact ⟨Q, hq.mono (fun _ i => ⟨i,trivial⟩), fun {d} _ ha X x =>
    k _ ha X ⟨x,h.mono (P.dom_top d) X x,trivial⟩⟩

lemma reads (hs : P.Sound s) : P.Reads D S χ s (P.read D S χ s) := by
  rw [read,dite_eq_left (h.exists_reads hs)]
  exact (h.exists_reads hs).choose_spec

lemma by_cases {G : Type*} [AddCommGroup G] {q f : D → G}
    (hs : P.Sound s) (hr : r ≠ [])
    (aq : D.AddOn (S P.top) q) (af : D.AddOn (S P.top) f)
    (eq : ∀ d a, (d,a) ∈ s → ∀ X, Joint S (d :: r) X → q X = f X) :
    ∀ X, Joint S r X → q X = f X :=
  h.toSupportLaw.unique r s Prod.fst (h.to_cover hs hr)
    (aq.mono (h.to_top hr)) (af.mono (h.to_top hr))
    (fun _ i => eq _ _ i)

lemma formula (hs : P.Sound s) (q : P.Reads D S χ s Q)
    (f : P.Formula s r a) (hr : r ≠ []) :
    ∀ X, Joint S r X → Q X = Euler.diff a (χ X) :=
  h.by_cases hs hr q.add (h.diff_addOn _ _) fun _ _ ha X x =>
    (q.piece ha X x.1).trans (h.equal (f ha) X x)

lemma of_agree (hs : P.Sound s) (q : P.Reads D S χ s Q)
    (e : P.Agree s t) : P.Reads D S χ t Q :=
  ⟨q.add,fun {d a} ha X x =>
    h.formula hs q (r := [d]) (fun _ _ hb => e hb ha) (by simp) X ⟨x,trivial⟩⟩

lemma unique (hs : P.Sound s) (q : P.Reads D S χ s Q) (i : P.Reads D S χ s R)
    (X) (x : S P.top X) : Q X = R X :=
  h.by_cases (r := [P.top]) hs (by simp) q.add i.add (fun _ _ ha Y y =>
    (q.piece ha Y y.1).trans (i.piece ha Y y.1).symm) X ⟨x,trivial⟩

lemma of_blend (ht : P.Sound t) (hw : P.Sound w)
    (g : P.Reads D S χ t R) (j : P.Reads D S χ w W)
    {z} (e : P.Blend s t z w) :
    P.Reads D S χ s (fun X => R X + z • W X) := by
  have k : D.AddOn (S P.top) (fun X => R X + z • W X) := by
    intro _ _ _ a b c u
    simpa only [g.add a b c u,j.add a b c u,smul_add] using add_add_add_comm _ _ _ _
  refine ⟨k,?_⟩
  intro d a ha Y y
  refine h.by_cases (r := [d]) ht (by simp) k (h.diff_addOn _ a) ?_ Y ⟨y,trivial⟩
  intro _ b hb
  refine h.by_cases hw (by simp) k (h.diff_addOn _ a) ?_
  intro _ c hc X x
  have l := h.equal (e ha hb hc) X ⟨x.2.2.1,x.2.1,x.1,trivial⟩
  simpa only [g.piece hb X x.2.1,j.piece hc X x.1,map_add,map_smul,
    LinearMap.add_apply,LinearMap.smul_apply] using l.symm

lemma blend (hs : P.Sound s) (ht : P.Sound t) (hw : P.Sound w)
    (q : P.Reads D S χ s Q)
    (g : P.Reads D S χ t R) (j : P.Reads D S χ w W)
    {z} (e : P.Blend s t z w)
    (X) (x : S P.top X) : Q X = R X + z • W X :=
  h.unique hs q (h.of_blend ht hw g j e) X x

lemma whole (a : P.Poly) :
    P.Reads D S χ (P.whole a) (fun X => Euler.diff a (χ X)) :=
  ⟨h.diff_addOn _ a, fun i _ _ => by rw [(mem_whole.mp i).2]⟩

lemma cong (hs : P.Sound s) (ht : P.Sound t)
    (q : P.Reads D S χ s Q) (g : P.Reads D S χ t R)
    (c : P.Cong s t) (X) (x : S P.top X)
    (k : ∀ d, Euler.diff (P.deriv (P.v d)) (χ X) = 0) : Q X = R X := by
  obtain ⟨a,i,e⟩ := c
  have l := h.blend hs ht (P.sound_whole _) q g (h.whole _) e X x
  suffices m : Euler.diff a (χ X) = 0 by simpa [m] using l
  clear l e
  rw [vertical, Ideal.span] at i
  induction i using Submodule.span_induction with
  | mem y hy => obtain ⟨d,rfl⟩ := hy; exact k d
  | zero => simp
  | add y z _ _ u v => simp [u,v]
  | smul z y _ u =>
      change Euler.diff (z * y) _ = _
      rw [Euler.diff_mul,u,map_zero]

lemma canBound (hs : P.Sound s) (q : P.Reads D S χ s Q) {j c pay free dep}
    (b : P.Budget s j c pay r free dep) (hr : r ≠ []) :
    CanBound S P.v χ Q j c pay r free dep := by
  induction b with
  | leaf cost eq => exact .leaf cost (h.formula hs q eq hr)
  | cover i _ _ u v => exact .cover i (u (by simp)) (v (by simp))
  | spend i _ _ u v => exact .spend i (u (by simp)) (v hr)

end Laws
end OAI.NumberTheory.Langlands.LatticeModifications.Desk
