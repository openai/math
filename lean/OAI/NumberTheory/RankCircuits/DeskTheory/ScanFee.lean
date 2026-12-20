module

public import OAI.NumberTheory.RankCircuits.Momentum.Homogeneous
public import OAI.NumberTheory.RankCircuits.DeskTheory.CompilerEq
public import OAI.NumberTheory.RankCircuits.DeskTheory.Pass

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

section
open MeasureTheory Momentum
open scoped Pointwise

lemma mass_moment_scale (F : Frame S) (U : Set F.M) {t : ℝ} (ht : 0 < t) :
    t * F.mass (t • U) = F.mass U ∧ F.moment (t • U) = F.moment U := by
  have e : MeasurableEmbedding (fun x : F.M => t • x) :=
    (Homeomorph.smulOfNeZero t ht.ne').measurableEmbedding
  have q : (fun x => t • x) ⁻¹' (t • U) = U :=
    Set.preimage_image_eq U e.injective
  constructor
  · have m := congrArg ENNReal.toReal (e.map_apply (Λ F.M) (t • U))
    rw [q, map_Λ _ ht, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal ht.le] at m
    exact m
  · have m := e.setIntegral_map (μ := Λ F.M) (fun x => x.fst) (t • U)
    rw [q, map_Λ _ ht, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal ht.le] at m
    change t * F.moment (t • U) = ∫ x in U, t * x.fst ∂Λ F.M at m
    rw [integral_const_mul] at m
    exact mul_left_cancel₀ ht.ne' m

end

open scoped Pointwise

def Slack (l : WLabel S) (a b : ℝ) := ∀ q ∈ l.U, 0 ≤ a + q.fst * b
def scanFee (l : WLabel S) (a b : ℝ) := l.F.mass l.U * a + l.F.moment l.U * b

lemma Slack.ready {p : Nat.Primes} {l : WLabel S} {j h d} {a b : ℝ}
    (s : Slack l a b) (r : l.Ready p j h d) : l.Ready p j (h-a) (d-b) := by
  intro q hq
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Model.scale_pos p j).le) (r q hq)
  linarith [s q hq]

namespace Session

variable [Finite Ω] [Nonempty Ω] {x : Session S v Ω} {R : Arena C v.2}
variable {f : Ω → Ainf v.1} {l : WLabel S} {j : ℤ} {c h d : ℝ}

lemma Open.one_test (hx : x.Open c f) (r : l.Ready v.1 j h d)
    {a b : ℝ} (s : Slack l a b) (p : x.Has R c l (h-a) (d-b) f)
    {n : ℕ} (hn : n < l.k) :
    (x.ask {l.test f j c h d n}).cost R ≤ x.cost R + scanFee l a b := by
  let t := l.test f j c h d n
  have ht : t.Held x.c := hx.word _
  let z := (v.1.val : ℝ)^j
  have hz : 0 < z := Model.scale_pos _ _
  have fee : t.F.mass t.U * (z*a) + t.F.moment t.U * b = scanFee l a b := by
    obtain ⟨m,w⟩ := mass_moment_scale l.F l.U hz
    unfold scanFee
    rw [← m, ← w, ← mul_assoc, mul_comm _ z]
    rfl
  rw [← fee]
  refine R.add_test hx.valid ht (z*a) b ?_ ?_
  · rintro _ ⟨q,hq,rfl⟩
    change 0 ≤ z*a+b*(z*q.fst)
    linarith only [mul_nonneg hz.le (s q hq)]
  · have e : t.h - z*a = z*(h-a) := (mul_sub ..).symm
    rw [e]
    exact p j (s.ready r) n hn

def first (l : WLabel S) (f : Ω → Ainf v.1) (j : ℤ) (c h d : ℝ) (m : ℕ) :
    Exams S v Ω :=
  WLabel.compile {l with k := m} f j c h d

lemma Open.further (hx : x.Open c f) (r : l.Ready v.1 j h d)
    {a b : ℝ} (s : Slack l a b) (p : x.Has R c l (h-a) (d-b) f)
    {m n : ℕ} (hm : m ≤ n) (hn : n ≤ l.k) :
    (x.ask (first l f j c h d n)).cost R ≤
    (x.ask (first l f j c h d m)).cost R + ((n-m:ℕ):ℝ) * scanFee l a b := by
  induction n, hm using Nat.le_induction with
  | base => simp
  | succ n le ih =>
    let u := first l f j c h d n
    have e : first l f j c h d (n+1) = u + {l.test f j c h d n} := by
      simp only [u, first, compile_eq, Multiset.range_succ, Multiset.map_add, Multiset.map_singleton,
        ← Multiset.singleton_add]
      exact add_comm ..
    have vld : (x.ask u).valid := valid_ask hx.valid
      (WLabel.compile_held _ _ _ _ _ _ _ hx.held)
    have one := (hx.sub (x.ask_sub _) vld).one_test r s
      (p.subsession hx (x.ask_sub _) vld) (show n < l.k from hn)
    rw [e,ask_add, Nat.succ_sub le, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    exact one.trans (add_le_add (ih (by omega)) le_rfl)

lemma Open.scan (hx : x.Open c f) (r : l.Ready v.1 j h d)
    {a b : ℝ} (s : Slack l a b) (p : x.Has R c l (h-a) (d-b) f) :
    (x.ask (l.compile f j c h d)).cost R ≤ x.cost R + l.k * scanFee l a b := by
  have t := hx.further r s p (Nat.zero_le l.k) le_rfl
  rw [show first l f j c h d 0 = 0 by simp [first,compile_eq],
    ask_zero, Nat.sub_zero] at t
  exact t

lemma Open.partial_scan (hx : x.Open c f) (r : l.Ready v.1 j h d)
    {a b a' b' : ℝ} (s : Slack l a b) (p : x.Has R c l (h-a) (d-b) f)
    {m : ℕ} (hm : m ≤ l.k)
    (s' : Slack l a' b') (p' : x.Has R c {l with k := m} (h-a') (d-b') f) :
    (x.ask (l.compile f j c h d)).cost R ≤
      x.cost R + m * scanFee l a' b' + ((l.k-m:ℕ):ℝ) * scanFee l a b :=
  (hx.further r s p hm le_rfl).trans <| add_le_add
    (hx.scan (l := {l with k := m}) r s' p') le_rfl

lemma Open.scan_free (hx : x.Open c f) (r : l.Ready v.1 j h d)
    (p : x.Has R c l h d f) :
    (x.ask (l.compile f j c h d)).cost R ≤ x.cost R := by
  simpa [scanFee] using hx.scan (R := R) r (a := 0) (b := 0) (by simp [Slack]) (by simpa)

end Session

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
