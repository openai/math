module

public import OAI.NumberTheory.Langlands.LatticeModifications.Jasper.Booth.Voyager
public import OAI.NumberTheory.Langlands.LatticeModifications.Jasper.Bushel

/-!
# Chord rules and their use: stride over the integer tree
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Jasper

set_option autoImplicit false

open Wall Shape Profile _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {A : Type} [CommRing A]

namespace Booth

variable (m : Booth S F A)

open Real

def Tick (_m : Booth S F A) (r : ℝ) := ∃ x : F.K, ‖x‖ = exp (-r)

lemma tick : m.Tick m.P := ⟨m.q,m.norm_q⟩

variable {m}

lemma Tick.scale {r : ℝ} (t : m.Tick r) (k : ℕ) : m.Tick (k*r) := by
  obtain ⟨x,h⟩ := t
  exact ⟨x^k, by rw [norm_pow,h, ← Real.exp_nat_mul,mul_neg]⟩

lemma Tick.double {r : ℝ} (t : m.Tick r) : m.Tick (2*r) := by simpa using t.scale 2

lemma Tick.split {r : ℝ} (t : m.Tick r) {k : ℕ} (hk : k ≠ 0) : m.Tick (r/k) := by
  obtain ⟨x,h⟩ := t
  obtain ⟨y,rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.pos_of_ne_zero hk)
  refine ⟨y, (pow_left_strictMonoOn₀ hk).injOn (norm_nonneg _) (exp_pos _).le ?_⟩
  rw [← norm_pow,h, ← Real.exp_nat_mul,mul_neg,mul_div_cancel₀ _ (by exact_mod_cast hk)]

lemma Tick.half {r : ℝ} (t : m.Tick r) : m.Tick (r/2) := by
  simpa using t.split (k := 2) (by decide)

variable (m)

structure Resonant (u : m.C.Strings → ℝ) (κ L M cap : ℝ) : Prop where
  chord {δ t s r lo hi} {a b : m.Scripts}
      (hd : 0 < δ) (ht : 0 < t) (hs : 0 < s) (tt : m.Tick t) (ts : m.Tick s)
      (hr : 0 ≤ r) (low : L*r ≤ cap) (fit : m.Fits a b (2*t) r)
      (outer : ∀ z : F.K, ‖z‖ = exp t → lo ∈ lowerBounds (m.prices u δ (m.ray a b z)))
      (inner : ∀ z : F.K, ‖z‖ = exp (-s) → hi ∈ lowerBounds (m.prices u δ (m.ray a b z))) :
      ∀ v ∈ m.prices u (δ+M*r) (a+b), lo*s + hi*t ≤ (v+2*(κ*(L*r)))*(s+t)
  star {δ lo hi} {a b : m.Scripts}
      (hd : 0 < δ) (fit : m.Fits a b (2*m.P) 0)
      {p q : F.K} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (pq : ‖p-q‖ = 1)
      (outer : ∀ z : F.K, ‖z‖ = exp m.P → lo ∈ lowerBounds (m.prices u δ (m.ray a b z)))
      (inner : ∀ z : F.K, (‖z-p‖ ≤ exp (-m.P) ∨ ‖z-q‖ ≤ exp (-m.P)) →
        hi ∈ lowerBounds (m.prices u δ (m.ray a b z))) :
      ∀ v ∈ m.prices u δ a, lo + 2*hi ≤ 3*v

def stride (k : ℕ) := m.pcoin ^ k

def threshold (k : ℕ) := exp (-(k*m.P))

lemma norm_stride (k) : ‖m.stride k‖ = m.threshold k := by
  rw [stride,norm_pow,norm_pcoin, ← Real.exp_nat_mul, mul_neg, threshold]

lemma threshold_pos (k) : 0 < m.threshold k := exp_pos _

lemma threshold_le (k) : m.threshold k ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity) m.P_pos.le))

def Hits (x : m.Scripts) (a : m.I → ℕ) :=
  ∀ i, ∃ n : ℤ, ‖x i - n‖ ≤ m.threshold (a i)

variable {m}

lemma Hits.whole {x : m.Scripts} {a} (h : m.Hits x a) : m.Whole x := by
  intro i
  obtain ⟨n,h⟩ := h i
  rw [← sub_add_cancel (x i) (n:m.cash)]
  exact uadd (h.trans (m.threshold_le _)) (IsUltrametricDist.norm_intCast_le_one ..)

private lemma advance {x : m.cash} {k : ℕ} {n : ℤ}
    (hx : ‖x-n‖ ≤ m.threshold k) :
    ∃ p q : F.K, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ‖p-q‖ = 1 ∧
      ∀ z, (‖z-p‖ ≤ exp (-m.P) ∨ ‖z-q‖ ≤ exp (-m.P)) →
        ∃ n : ℤ, ‖x + m.stride k * m.jingle z - n‖ ≤ m.threshold (k+1) := by
  have pos : 0 < ‖m.stride k‖ := (m.norm_stride k).symm ▸ m.threshold_pos k
  obtain ⟨p,q,cp,cq,hp,hq,pq⟩ := m.twins (x := (x-n)/m.stride k)
    (by rw [norm_div,div_le_one pos,m.norm_stride]; exact hx)
  refine ⟨p,q,hp,hq,pq,fun z hz => ?_⟩
  obtain ⟨l,hl⟩ := hz.elim (cp z) (cq z)
  use n + R.p^k*l
  push_cast
  change ‖x + _ - (n + m.stride k * l)‖ ≤ _
  rw [show x + _ - _ = m.stride k * ((x-n)/m.stride k + m.jingle z - l) by
    rw [mul_sub,mul_add,mul_div_cancel₀ _ (norm_pos_iff.mp pos)]; ring,
    norm_mul,m.norm_stride]
  refine (mul_le_mul_of_nonneg_left hl (m.threshold_pos k).le).trans ?_
  rw [threshold,threshold, ← exp_add,Nat.cast_add,Nat.cast_one]
  exact exp_le_exp.mpr (by linarith)

lemma Hits.step {x : m.Scripts} {i a b c} (h : m.Hits x b) (r : Row i a b c) :
    ∃ y p q, m.Fits x y (2*m.P) 0 ∧ ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ‖p-q‖ = 1 ∧
      (∀ z, ‖z‖ = exp m.P → m.Hits (m.ray x y z) a) ∧
      (∀ z, (‖z-p‖ ≤ exp (-m.P) ∨ ‖z-q‖ ≤ exp (-m.P)) → m.Hits (m.ray x y z) c) := by
  classical
  obtain ⟨n,hn⟩ := h i
  let y (j) := if j = i then m.stride (b i) else 0
  obtain ⟨p,q,hp,hq,pq,next⟩ := advance hn
  have small j : ‖y j‖ ≤ m.threshold (b i) := by
    unfold y
    split
    · exact (m.norm_stride _).le
    · exact (norm_zero.trans_le (m.threshold_pos _).le)
  refine ⟨y,p,q,⟨h.whole, fun j => (small j).trans (m.threshold_le _), ?_⟩,hp,hq,pq,?_,?_⟩
  · intro j
    refine (mul_le_mul_of_nonneg_right (small j) (exp_pos _).le).trans ?_
    have hi : (2:ℝ) ≤ b i := by exact_mod_cast r.span ▸ Nat.add_le_add_right r.pos 1
    rw [threshold, ← exp_add,exp_le_exp]
    nlinarith [m.P_pos]
  · intro z hz j
    obtain rfl|ne := eq_or_ne j i
    · refine ⟨n,?_⟩
      rw [ray,add_sub_right_comm]
      apply uadd
      · refine hn.trans ?_
        rw [threshold,threshold, ← r.span,Nat.cast_add,Nat.cast_one,exp_le_exp]
        linarith [m.P_pos]
      · rw [norm_mul,m.jingle_norm,hz]
        refine (mul_le_mul_of_nonneg_right (small _) (exp_pos _).le).trans ?_
        rw [threshold,threshold, ← r.span,Nat.cast_add,Nat.cast_one, ← exp_add,exp_le_exp]
        linarith
    · simpa [ray,y,ne,(r.fix j ne).1] using h j
  · intro z hz j
    obtain rfl|ne := eq_or_ne j i
    · simpa [ray,y, ← r.next] using next z hz
    · simpa [ray,y,ne,(r.fix j ne).2] using h j

def stencil (p N : ℕ) (I : Type) : Set (I → ℤ) :=
  Set.pi Set.univ fun _ => Set.Ico 0 ((p : ℤ)^N)

lemma stencil_finite (p N : ℕ) (I : Type) [Finite I] :
    (stencil p N I).Finite :=
  Set.Finite.pi fun _ => Set.finite_Ico ..

lemma pi_int (n : m.I → ℤ) : m.Whole (fun i => n i) :=
  fun _ => IsUltrametricDist.norm_intCast_le_one ..

lemma Hits.ends {x : m.Scripts} {N} (h : m.Hits x (fun _ => N)) :
    ∃ n ∈ stencil R.p N m.I, m.Fits (fun i => n i) (x - fun i => (n i:m.cash)) (N*m.P) 0 := by
  choose k hk using h
  have hp : 0 < R.p := lt_trans (by decide) m.hp
  have pos : 0 < (R.p:ℤ)^N := by positivity
  let n (i) := k i % (R.p:ℤ)^N
  have fine i : ‖x i - n i‖ ≤ m.threshold N := by
    have e := congrArg (Int.cast (R := m.cash)) (Int.emod_add_mul_ediv (k i) ((R.p:ℤ)^N))
    change ((n i + _ : ℤ) : m.cash) = _ at e
    rw [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at e
    rw [← sub_add_sub_cancel (x i) (k i : m.cash) (n i)]
    refine uadd (hk i) ?_
    rw [← e,add_sub_cancel_left,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one ..)).trans
      (m.norm_stride N).le
  refine ⟨n,fun _ _ => ⟨Int.emod_nonneg _ pos.ne',Int.emod_lt_of_pos _ pos⟩,pi_int n,
    fun i => (fine i).trans (m.threshold_le _),fun i => ?_⟩
  refine (mul_le_mul_of_nonneg_right (fine i) (exp_pos _).le).trans ?_
  rw [threshold, ← exp_add]
  simp

lemma lands {x : m.Scripts} (h : m.Whole x) (k : ℕ)
    {z} (hz : ‖z‖ = exp (-((k:ℝ)*m.P))) :
    m.Hits (m.ray 0 x z) (fun _ => k) := by
  intro i
  use 0
  rw [ray, Int.cast_zero,sub_zero,Pi.zero_apply,zero_add,norm_mul,m.jingle_norm,hz]
  exact mul_le_of_le_one_left (exp_pos _).le (h i)

end Booth

end OAI.NumberTheory.Langlands.LatticeModifications.Jasper
