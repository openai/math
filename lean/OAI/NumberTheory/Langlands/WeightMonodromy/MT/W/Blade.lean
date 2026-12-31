module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Plait
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Beam
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Sheet
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Window
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bilinear

/-!
# Blade stacking

For a query of one piece at a good score, apply the graded
cost principle to the ordinary readings and weave the probes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open ArithmeticGeometry.Langlands

open EN

open Analysis.Langlands.Square Filter

def times {R : Type*} [Ring R] (c : R) : R →+ R where
  toFun x := c*x
  map_add' := mul_add c
  map_zero' := mul_zero c

variable {p : ℕ} [Fact p.Prime] {B : Bank} {l : ℕ}

/-- The element c lifts with depth d (valuation units). -/
def Val (A : Node p) (c : A.s) (d : ℝ) : Prop :=
  ∃ x : Whole p, Ball.proj p A.n x = A.s.embed c ∧ Depth p x d

variable {A : Node p} {c : A.s} {d : ℝ}

lemma Val.nonneg (h : Val A c d) : 0 ≤ d :=
  let ⟨_,_,k⟩ := h
  k.deep_iff.mp (deep_zero_iff.mpr (unitBall.norm_le_one _))

lemma Val.pow (h : Val A c d) (n : ℕ) : Val A (c^n) (n*d) :=
  let ⟨_,e,k⟩ := h
  ⟨_,by rw [map_pow,e,map_pow],k.pow n⟩

lemma val_exists (hc : c ≠ 0) : ∃ d, Val A c d := by
  have hn : A.s.lift c ≠ 0 := fun k =>
    hc (A.s.injective (by rw [← A.s.proj_lift c,k,map_zero,map_zero]))
  obtain ⟨_,h⟩ := exists_depth p hn
  exact ⟨_,_,A.s.proj_lift _,h⟩

namespace Hub

variable (H : Hub B p)

lemma pulls {f} (hf : OFit .base A.s f) (hc : Val A c d) :
    Pulls (H.q A (fade (d * Real.log p) f)) (H.q A f) (times c) := by
  obtain ⟨_,e,h⟩ := hc
  exact H.law.pull le_rfl _ _ _ _
    (fun x => by change A.s.embed (c*x) = _; rw [map_mul,e,Ball.reduce_self]) h hf hf

variable {X : L} {x : State B.geo X}

lemma stable {f} (hf : OFit .base A.s f) (c : A.s)
    {v} (h : Sees (H.q A f) x v) : Sees (H.q A f) x (fun a => c * v a) := by
  by_cases k : c = 0
  · simp only [k,zero_mul]; exact Sees.const ..
  obtain ⟨_,hc⟩ := val_exists k
  have t := mul_nonneg hc.nonneg (logp p).le
  exact ((H.pulls hf hc x v).mp (h.mono ((H.glass A).mono (hf.fade t) hf (hf.fade_le t)))).2

abbrev Hot (A : Node p) (R : ℝ) (u : Profile) (M : ℝ) :=
  Permit R u M (Nat.card A.s.residue)

open scoped Classical

variable (A) in
/-- The cost predicate on the ordinary function ring. -/
def cost (x : State B.geo X) (R : ℝ) (u : Profile) (M s : ℝ) (v : X → A.s) :=
  if Hot A R u M s then Sees (H.q A (blade R u s)) x v
  else if s = 0 then ∃ c, v = fun _ => c else v = 0

variable {R M s t : ℝ} {u : Profile}

lemma hot_fit (h : Hot A R u M s) (k : M * R ≤ depthBudget p A.n) :
    OFit .base A.s (blade R u s) :=
  .of_mask h.mask (narrow_slabBand ..) fun _ => h.energy.enlarge k

lemma cost_zero : H.cost A x R u M s 0 := by
  unfold cost
  split_ifs
  · exact Sees.const ..
  · exact ⟨_,rfl⟩
  · rfl

lemma cost_c (c : A.s) : H.cost A x R u M 0 (fun _ => c) := by
  simp only [cost,ite_eq_right (show ¬ Hot A R u M 0 from fun h => lt_irrefl _ h.spos)]
  exact ⟨_,rfl⟩

theorem graded (u) (x : State B.geo X) (k : M * R ≤ depthBudget p A.n) :
    GradedCost (H.cost A x R u M) where
  zero _ := H.cost_zero
  one := H.cost_c _
  add := by
    intro s v w
    unfold cost
    split_ifs
    · exact fun a b => a.add b
    · rintro ⟨_,rfl⟩ ⟨_,rfl⟩; exact ⟨_,rfl⟩
    · rintro rfl rfl; exact add_zero _
  neg := by
    intro s v
    unfold cost
    split_ifs
    · exact fun a => a.neg
    · rintro ⟨_,rfl⟩; exact ⟨_,rfl⟩
    · rintro rfl; exact neg_zero
  mul := by
    intro s t v w hv hw
    by_cases a : v = 0
    · rw [a,zero_mul]; exact H.cost_zero
    by_cases b : w = 0
    · rw [b,mul_zero]; exact H.cost_zero
    unfold cost at hv hw
    split at hv
    · rename_i hs
      split at hw
      · rename_i ht
        rw [cost,ite_eq_left (hs.mono (le_add_of_nonneg_right ht.spos.le))]
        exact Sees.bilin (r := H.q A (blade R u (s+t)))
          (fun a b : A.s => a*b) add_mul mul_add (H.law.product A.s hs ht k) hv hw
      split at hw
      · subst t
        obtain ⟨c,rfl⟩ := hw
        rw [add_zero,cost,ite_eq_left hs,mul_comm]
        exact H.stable (hot_fit hs k) c hv
      · exact (b hw).elim
    split at hv
    · subst s
      obtain ⟨c,rfl⟩ := hv
      rw [zero_add]
      split at hw
      · rename_i ht
        rw [cost,ite_eq_left ht]
        exact H.stable (hot_fit ht k) c hw
      split at hw
      · subst t
        obtain ⟨d,rfl⟩ := hw
        exact H.cost_c (c*d)
      · exact (b hw).elim
    · exact (a hv).elim

/-- Query coordinates. -/
abbrev qc (A : Node p) (l : ℕ) (R : ℝ) (f : Image) : Fin l → Probe B A.s :=
  fun i => H.q A (lit p R f i)

def bill (A : Node p) (x : State B.geo X) (R : ℝ) (u : Profile) (M s : ℝ)
    (v : X → Stack p l A.s) :=
  ∀ i, H.cost A x R u M (p^i.val • s) (fun j => (v j).coeff i)

lemma bill_graded (l u) (x : State B.geo X) (k : M * R ≤ depthBudget p A.n) :
    GradedCost (H.bill (l := l) A x R u M) :=
  (H.graded u x k).pi_stack p l

lemma hot_spread (h : Hot A R u M s) (i : ℕ) : Hot A R u M ((p:ℝ)^i*s) :=
  h.mono (le_mul_of_one_le_left h.spos.le
    (one_le_pow₀ (Nat.one_le_cast.mpr (Nat.Prime.one_lt Fact.out).le)))

lemma bill_iff (h : Hot A R u M s) {v : X → Stack p l A.s} :
    H.bill A x R u M s v ↔ Knows p (H.qc A l R (sharp u s)) x v := by
  simp only [bill,cost,nsmul_eq_mul,Nat.cast_pow,ite_eq_left (hot_spread h _),
    Knows,qc,lit_sharp]

lemma qc_fit (h : Hot A R u M s) (k : M * R ≤ depthBudget p A.n) (i) :
    OFit .base A.s (lit p R (sharp u s) i) := by
  rw [lit_sharp]
  exact hot_fit (hot_spread h i) k

structure Valid (A : Node p) (R : ℝ) (f : Image) : Prop where
  fit (i : ℕ) : OFit .base A.s (lit p R f i)
  band (i : ℕ) : InBand (lit p R f i) (slabBand R (Nat.card A.s.residue))
  folds (l : ℕ) : Folds p (H.qc A l R f)
  mul {X : L} (x : State B.geo X) {l : ℕ} (c : Stack p l A.s) {v} :
    Knows p (H.qc A l R f) x v → Knows p (H.qc A l R f) x (fun j => c * v j)

lemma Valid.weave {H : Hub B p} {f} (h : Valid H A R f) (l) :
    Weave p (H.qc A l R f) :=
  ⟨h.folds l,fun i => H.floor (h.fit i)⟩

lemma valid (h : Hot A R u M s) (k : M * R ≤ depthBudget p A.n) :
    H.Valid A R (sharp u s) where
  fit := qc_fit h k
  band i := by rw [lit_sharp]; exact (hot_spread h i).band
  folds l _ x v w := by
    simp only [← H.bill_iff h]
    intro a b
    have g := H.bill_graded l u x k
    rw [sub_eq_add_neg]
    exact ⟨g.add a b,g.add a (g.neg b)⟩
  mul := by
    intro _ x l c v
    rw [← H.bill_iff h,← H.bill_iff h]
    intro a
    have b : H.bill A x R u M 0 (fun _ => c) := fun _ => by rw [smul_zero]; exact H.cost_c _
    exact zero_add s ▸ (H.bill_graded l u x k).mul b a

variable [Basis B]

def query (A : Node p) (l : ℕ) (R : ℝ) (f : Image) : Plate B A l :=
  cord p (H.qc A l R f)

lemma blade_mul (hs : Hot A R u M s) (ht : Hot A R u M t)
    (k : M * R ≤ depthBudget p A.n)
    {m : Model B} {y z}
    (hy : m.Read (H.query A l R (sharp u s)) y)
    (hz : m.Read (H.query A l R (sharp u t)) z) :
    m.Read (H.query A l R (sharp u (s+t))) (y*z) := by
  have ha := hs.mono (le_add_of_nonneg_right ht.spos.le)
  refine hy.yields₂ hz (hy.cyl.map₂ hz.cyl (· * ·)) ?_
  intro j y' z'
  apply ((H.valid ha k).weave _).sees.mpr
  apply (H.bill_iff ha).mp
  exact (H.bill_graded _ _ _ k).mul
    ((H.bill_iff hs).mpr (((H.valid hs k).weave _).sees.mp y'))
    ((H.bill_iff ht).mpr (((H.valid ht k).weave _).sees.mp z'))

end Hub
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
