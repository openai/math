module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Ordinary

/-!
# Responding to a query

Invariant for the row-addition induction (processing rows in order
of increasing shift). A probe `Responds` at k if joint reading against
any single query with shift k is strict on all grades.

This implies grade strictness for adding in a listener of shift k
(the earlier `strict_listen` length argument). To propagate the
invariant itself, use a one-sided bound for joint after listen
(`junction`). On the associated graded the same bound holds with
equality, by ordinary-window identities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

variable {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B] {l : ℕ}

def biller (A : Node p) (l : ℕ) (k : ℕ) : Stack p l A.s →+ Stack p l A.s :=
  times (Stack.teich p l (p^k))

def amount (A : Node p) (k i : ℕ) : A.s := ((p : A.s)^k)^(p^i)

lemma amount_val (A : Node p) (k i : ℕ) :
    Val A (amount A k i) ((p:ℝ)^i*k) := by
  have h : Val A (p : A.s) 1 := ⟨_, by simp, Ball.depth_prime⟩
  simpa [amount] using (h.pow k).pow (p^i)

variable {A : Node p}

lemma coeff_biller (k : ℕ) (x : Stack p l A.s) (i) :
    (biller A l k x).coeff i = times (amount A k i) (x.coeff i) :=
  Stack.coeff_teich_mul ..

lemma Lead.billed {i : Fin l} {x : Stack p l A.s} {a}
    (h : Lead i x a) (k) :
    Lead i (biller A l k x) (times (amount A k i) a) :=
  h.transport (fun i => times (amount A k i)) (fun _ => map_zero _) (coeff_biller k x)

lemma biller_add (k t) (x : Stack p l A.s) :
    biller A l (k+t) x = biller A l k (biller A l t x) := by
  simp [biller,times,pow_add,mul_assoc]

lemma junction (P Q Y : Plate B A l) (k t) :
    both (listen P Q (biller A l k)) Y (biller A l (k+t)) ≤
    both P Y (biller A l (k+t)) ⊓ both Q Y (biller A l t) := by
  have z := (le_listen P Q (biller A l k) _).mp le_rfl
  apply le_inf
  · apply le_by
    intro M x h
    obtain ⟨h,a⟩ := Model.read_both.mp h
    exact Model.read_both.mpr ⟨h.mono z.1,a⟩
  · apply le_by
    intro M x h
    obtain ⟨h,a⟩ := Model.read_both.mp h
    rw [Model.read_both]
    simp_rw [biller_add]
    exact ⟨h.comp _ z.2,a⟩

namespace Hub

def Responds (H : Hub B p) (A : Node p) (R : ℝ) (P : Plate B A l) (k : ℕ) : Prop :=
  ∀ f, Valid H A R f → ∀ i,
    front (both P (H.query A l R f) (biller A l k)) i ≤
      both (front P i) (front (H.query A l R f) i) (times (amount A k i))

variable {H : Hub B p} {R : ℝ} {f g : Image} {P : Plate B A l} {k t : ℕ}

omit [Basis B] in
lemma Valid.range (h : Valid H A R f) (i) : InRange A R (lit p R f i) :=
  ⟨h.fit i,h.band i⟩

lemma Valid.respond (h : Valid H A R f) (l k) :
    H.Responds A R (H.query A l R f) k := by
  classical
  intro g v i
  rw [(h.sheet l).grade,(v.sheet l).grade]
  apply le_by
  intro M a z
  obtain ⟨u,w⟩ := Model.read_both.mp z
  refine read_front.mpr ⟨(fun j => Stack.mk p (fun s => if s = i then a j else 0)), ?_, ?_⟩
  · rw [Model.read_both,h.read,v.read]
    simp only [coeff_biller,Stack.coeff_mk,← forall_and]
    intro s
    by_cases e : s = i
    · subst s
      simp only [↓reduceIte]
      exact ⟨u,w⟩
    · simp only [ite_eq_right e]
      exact ⟨M.read_const _ _,M.read_const _ _⟩
  · intro j
    rw [lead_iff]
    exact ⟨fun _ d => by rw [Stack.coeff_mk,ite_eq_right d.ne],by rw [Stack.coeff_mk,ite_eq_left rfl]⟩

lemma Responds.grade (h : H.Responds A R P k) (v : H.Valid A R f) (i) :
    front (listen P (H.query A l R f) (biller A l k)) i =
      listen (front P i) (front (H.query A l R f) i) (times (amount A k i)) :=
  strict_listen _ _ _ (fun i => times (amount A k i))
    (fun _ _ _ e => e.billed k) (h f v) i

lemma Responds.next
    (hs : Sheet H A (film p R g) P) (hg : ∀ i : Fin l, InRange A R (film p R g i))
    (h : H.Responds A R P k)
    (v : H.Valid A R f)
    (e : k ≤ t) (u : H.Responds A R P t) :
    H.Responds A R (listen P (H.query A l R f) (biller A l k)) t := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le e
  intro r z i
  rw [h.grade v]
  have j := junction P (H.query A l R f) (H.query A l R r) k t
  apply le_trans (le_inf
    ((front_mono (j.trans inf_le_left) i).trans (u r z i))
    ((front_mono (j.trans inf_le_right) i).trans (v.respond l t r z i)))
  rw [hs.grade,(v.sheet l).grade,(z.sheet l).grade]
  exact (H.distribute (hg i) (v.range i) (z.range i)
    (amount_val A k i) (amount_val A t i) (by rw [← mul_add,← Nat.cast_add]; apply amount_val)).ge

lemma Responds.step
    (hs : Sheet H A (film p R g) P) (hg : ∀ i : Fin l, InRange A R (film p R g i))
    (h : H.Responds A R P k)
    (v : H.Valid A R f) :
    let a : Image := g ⊓ ((f ⊔ 0) + rate (fee p k))
    Sheet H A (film p R a) (listen P (H.query A l R f) (biller A l k)) ∧
      ∀ i : Fin l, InRange A R (film p R a i) := by
  intro a
  have ne : 0 ≤ fee p k := depthBudget_nonneg p k
  have b i : lit p R a i =
      blend ((p:ℝ)^i*k*Real.log p) (lit p R g i) (lit p R f i) := by
    rw [mul_assoc]
    exact lit_blend p R g f i ne
  have r (i : Fin l) : InRange A R (film p R a i) := by
    rw [film,b,mul_assoc]
    exact (hg i).blend (v.range i) (mul_nonneg (by positivity) ne)
  refine ⟨⟨fun i => (r i).fit,floor_listen hs.floor (v.sheet l).floor _,fun i => ?_⟩,r⟩
  rw [h.grade v,hs.grade,(v.sheet l).grade]
  conv_rhs => rw [film,b]
  exact H.listen_eq (hg i) (v.range i) (amount_val A k i)

end Hub
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
