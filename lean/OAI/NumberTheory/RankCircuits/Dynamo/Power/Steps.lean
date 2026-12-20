module
public import OAI.NumberTheory.RankCircuits.Dynamo.Power.Mean
public import OAI.NumberTheory.RankCircuits.Rich.Hoist

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena
open NSA Growth
set_option synthInstance.maxSize 4096
namespace Power
set_option autoImplicit false
variable {g : Scale} {A : Arena g}
variable {V : A.Obj}

variable {I : NSA.Obj.{3}}

/-- Cost permits rich descent steps. Control change in square distance
to any comparison point y in the box by t times cost difference + O(t²).
For exactification we're going to need steps varying richly in the
step parameter t *including zero*. -/
def Steps (b : g.R) (f : I → V.Pt → g.R) :=
  ∃ C, 0 ≤ C ∧
    ∀ (J : NSA.Obj.{3}) (u : J → I), IsInternal u →
    ∀ (t : J → g.R), Petit t → (∀ j, 0 ≤ t j) →
    ∀ (x : J → Ball V b), Richly x →
    ∃ w : J → Ball V b, Richly w ∧
      ∀ j y, y.box b → (w j).1.d y ^ 2 ≤ (x j).1.d y ^ 2 +
        t j*(f (u j) y - f (u j) (x j).1) + C*(t j)^2

variable {b : g.R} {f k : I → V.Pt → g.R}

namespace Steps

theorem add (hf : Steps b f) (hk : Steps b k) : Steps b (fun i y => f i y + k i y) := by
  obtain ⟨C,p,e⟩ := hf; obtain ⟨D,q,l⟩ := hk
  refine ⟨2*(C+D),by positivity,?_⟩
  intro J u a t h n x m
  obtain ⟨w,r,h1⟩ := e J u a (fun j => 2*t j) (by rich)
    (fun j => by cash only [n j]) x m
  obtain ⟨z,s,h2⟩ := l J u a (fun j => 2*t j) (by rich)
    (fun j => by cash only [n j]) x m
  refine ⟨fun j => ⟨_,(w j).2.seg (z j).2 (1/2)⟩,by rich,?_⟩
  intro j y b
  dsimp only
  apply (simple_seg _ _ _ (by norm_num) (by norm_num)).trans
  linarith [h1 j y b,h2 j y b]

private theorem roof {c : I → g.R} (h : Petit c) : ∃ D, ∀ i, c i ≤ D := by
  by_cases n : Nonempty I
  · small_hoist c with P r e
    have : Nonempty P := ⟨e n.some⟩
    obtain ⟨j,w⟩ := Legal.exists_max (f:=fun i => c (r i)) (by rich)
    exact ⟨_,fun i => w (e i)⟩
  exact ⟨0,fun i => (n ⟨i⟩).elim⟩

theorem scale {c : I → g.R} (hf : Steps b f) (s : Petit c) (d : ∀ i, 0 ≤ c i) :
    Steps b (fun i y => c i * f i y) := by
  obtain ⟨C,p,e⟩ := hf
  obtain ⟨D,hD⟩ := roof s
  refine ⟨C*D^2,by positivity,?_⟩
  intro J u a t h n x m
  obtain ⟨w,r,l⟩ := e J u a (fun j => c (u j)*t j) (by rich)
    (fun j => mul_nonneg (d _) (n j)) x m
  refine ⟨w,r,fun j y h => (l j y h).trans ?_⟩
  apply add_le_add (by apply le_of_eq; ring)
  rw [mul_pow,← mul_assoc]
  have := d (u j)
  gcongr; apply hD

theorem sum [A.BoxStock] {n : ℕˢ} [g.Small (HFin n)] (p : 0 < n)
    {f : I ×ᵢ HFin n → V.Pt → g.R} (hf : Steps b f)
    (l : Legal f) (q : 0 ≤ b) :
    Steps b (fun i y => Scale.sum (fun j => f (ipair i j) y)) := by
  let N := g.res n
  have nz : 0 < N := by
    have m := g.small_mod (HFin n)
    rw [hcard_hFin] at m
    have : 1 ≤ (n : ℝˢ) := by standardize with p; norm_cast
    unfold N; rtrop
  obtain ⟨C,hC,e⟩ := hf
  refine ⟨C*N^2,by positivity,?_⟩
  intro J u a t h r x m
  obtain ⟨w,s,k⟩ := e (J ×ᵢ HFin n)
    (fun d => ipair (u (ifst d)) (isnd d)) (by rich)
    (fun d => N*t (ifst d)) (by rich) (fun _ => mul_nonneg nz.le (r _))
    (fun d => x (ifst d)) (by rich)
  obtain ⟨Y,gY,bnd⟩ := mean p q w s
  refine ⟨Y,gY,?_⟩
  intro j y b
  apply le_of_mul_le_mul_left _ nz
  apply (bnd j y).trans
  have := s.legal
  apply le_trans (b:=Scale.sum (fun i =>
    (x j).1.d y ^ 2 + N*t j*(f (ipair (u j) i) y - f (ipair (u j) i) (x j).1)
      + C*(N*t j)^2))
  · exact Scale.sum_mono (by legal) (by legal) (fun i => by simpa using k (ipair j i) y b)
  rw [Scale.sum_add,Scale.sum_add,Scale.sum_const,Scale.sum_mul,Scale.sum_sub,Scale.sum_const,hcard_hFin]
  · apply le_of_eq; unfold N; ring
  all_goals legal

/-- Then a minimizer with quadratic gap is rich.
Indeed its gap would let us step strictly closer until within the O(t)
threshold on squared distance. -/
theorem minimize [A.BoxStock] (hf : Steps b f) (q : 0 ≤ b)
    (y : I → V.Pt) (hb : ∀ i, (y i).box b)
    (gap : ∀ i z, z.box b → f i (y i) + z.d (y i)^2/2 ≤ f i z) :
    Richly y := by
  obtain ⟨C,p,e⟩ := hf
  refine refine_target y q (2*C) (by positivity) ?_
  intro J u a t h r x m
  obtain ⟨w,s,k⟩ := e J u a t h (fun j => (r j).1) x m
  refine ⟨w,s,?_⟩
  intro j pos z
  by_contra! l
  linarith [mul_le_mul_of_nonneg_left l (show 0 ≤ 1-t j/2 by linarith [(r j).2]),
    mul_lt_mul_of_pos_left z pos, k j _ (hb (u j)),
    mul_le_mul_of_nonneg_left (gap (u j) _ (x j).property) pos.le]

end Steps
end Power
end OAI.NumberTheory.RankCircuits.Arena
