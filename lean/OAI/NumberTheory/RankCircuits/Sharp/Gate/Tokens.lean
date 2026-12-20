module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Correction
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Reserve
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Sharing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Encoder Stage Real

variable {K : Type} [Field K] {Ω : Type}

namespace Token

/-- Mass slot. -/
abbrev Slot (A : ℝ) : Type := Set.Icc (1/A) A

/-- Propagation guarantee for token nodes.

* Positive-slice comparisons lift from slots to the outputs.
* Tracking: given baseline tracking for v and one-token tracking
  for slots near the corresponding log frequencies, we obtain
  k-token tracking near a target log frequency. -/
structure Sound {A : ℝ} (t : ℝ) (w : Watch K Ω)
    (v : Ω → K) (x : Bool → Slot A → Ω → K)
    (k : ℕ) (a : ℝ) (y : Bool → Ω → K) : Prop where
  cross {c : w.R.Hue} {i j} : (∀ u, c.Like (w.e (x i u)) (w.e (x j u))) →
    c.Like (w.e (y i)) (w.e (y j))
  base {c : w.R.Hue} {i} : (∀ u, c.Like (w.e (x i u)) (w.e v)) →
    c.Like (w.e (y i)) (w.e v)
  track {T : w.R.Track} {i} (z : ℝ) : T.On 0 (w.e v) →
    (∀ u : Slot A, T.Window 1 (z + log u.val) (exp (-4*t)) (w.e (x i u))) →
    T.Window k (z+a) (radius t k) (w.e (y i))

variable {A t : ℝ} {w : Watch K Ω} {v : Ω → K} {x : Bool → Slot A → Ω → K}

lemma Sound.leaf (ht : 32 ≤ t) (u : Slot A) {b}
    (e : |log u.val - b| ≤ 0.001 * radius t 1) :
    Sound t w v x 1 b (fun i => x i u) := by
  refine ⟨fun h => h u,fun h => h u,?_⟩
  intro T i z _ g p hp
  have : 2 * radius t 1 ≤ exp (-4*t) := by lcash unfold [radius]
  exact g u p (by cash)

lemma Sound.zero (a) : Sound t w v x 0 a (fun _ => v) :=
  ⟨fun _ => .refl _, fun _ => .refl _, fun _ h _ => h.window⟩

lemma Sound.join (ht : 32 ≤ t) {k a b}
    (m : ∀ s, Allocation k s) {d : Bool → Children (Ω → K)} {y}
    (zero : ∀ s j, (m s).n j = 0 → ∀ i, d i s j = v)
    (good : ∀ (s : Share) (j),
      Sound t w v x ((m s).n j) (a + log (s.val j)) (fun i => d i s j))
    (h : Correct (precision t k) w v d y)
    (e : |a-b| ≤ 0.001 * radius t k) :
    Sound t w v x k b y := by
  refine ⟨fun g => h.cross fun s j => (good s j).cross g,
    fun g => h.base fun s j => (good s j).base g,?_⟩
  intro T i z hv g p hp
  apply h.track
  intro s
  refine ⟨(m s).n,(m s).total,fun _ => (m s).zero ht,?_⟩

  intro j q hq
  rcases Nat.eq_zero_or_pos ((m s).n j) with e0|pos
  · rw [e0,zero s j e0]
    exact hv q
  · exact (good s j).track (i := i) z hv g q
      ((m s).window ht pos p.pos (by cash) q.pos hq)

lemma allow {C : ℝ} (hC : 1 ≤ C) (hA : reserve C ≤ A) (ht : A ≤ t)
    {k} (hk : 1 ≤ k) (m : ∀ s, Allocation k s)
    {d : Children (Ω → K)} {thin} {z : Zoom K}
    (zero : ∀ s j, (m s).n j = 0 → d s j = v)
    (width : ∀ s j, Width z (cost A t thin ((m s).n j)) (d s j - v)) :
    Allows z C (precision t k) (cost A t thin k) v d := by
  have ht' := ((reserve_big C).trans hA).trans ht
  refine ⟨fun s j h => zero s j ((m s).zero ht' h), ?_⟩
  intro s
  obtain ⟨a,b,ha,hb,g,p⟩ := pay hC hA ht hk (m s) thin
  refine ⟨a,b,ha,hb,?_,p⟩
  intro j
  rcases Nat.eq_zero_or_pos ((m s).n j) with e|pos
  · rw [zero s j e,sub_self]
    exact .zero
  · exact (width s j).mono (g _ pos)

end Token

namespace Game

variable [CharZero K] (G : Game K) [G.Live] {σ : Arch K} {C A t : ℝ}

open Token

/-- Run the token recursion for a sign input. -/
theorem grow_sign (hf : Fuel (.focus σ) C)
    (hA : reserve C ≤ A) (ht : A ≤ t)
    (thin : Bool → Bool)
    {v : G.Signal} (hv : Sign v)
    {x : Bool → Slot A → G.Signal}
    (hx : ∀ i u, Width (.focus σ) (cost A t (thin i) 1) (x i u - v))
    {n : ℕ} (hn : 1 ≤ n) {b} (hb : Center n b) :
    G.Get t (fun U =>
      ∃ y : Bool → G.Signal,
        (∀ i, Width (.focus σ) (cost A t (thin i) n) (y i - v)) ∧
        ∀ w ∈ U, Sound t w v x n b y) := by
  have ht' := ((reserve_big C).trans hA).trans ht
  let P (U : G.Scope) (k : ℕ) (a : ℝ) :=
    ∃ y : Bool → G.Signal,
      (∀ i, Width (.focus σ) (cost A t (thin i) k) (y i - v)) ∧
      ∀ w ∈ U, Sound t w v x k a y
  refine (share ht' P ?_ ?_ (n+1) (by omega)).map
    (fun _ h => h n (by omega) hn b hb)
  · rintro _ _ sub _ _ ⟨y,g,s⟩
    exact ⟨y,g,fun w hw => s w (sub hw)⟩
  intro k hk a ha U ih
  by_cases leaf : k = 1
  · subst k
    let u : Slot A := ⟨exp a, ha.leaf hA⟩
    exact Get.pure fun _ _ _ e =>
      ⟨fun i => x i u, fun i => hx i u,
        fun _ _ => .leaf ht' u (by simpa only [u,log_exp])⟩
  let m (s : Share) : Allocation k s := (allocate (by omega) s).some
  have child (s : Share) (j : Fin 3) :
      ∃ y : Bool → G.Signal,
        ((m s).n j = 0 → ∀ i, y i = v) ∧
        (∀ i, Width (.focus σ) (cost A t (thin i) ((m s).n j)) (y i - v)) ∧
        ∀ w ∈ U, Sound t w v x ((m s).n j) (a + log (s.val j)) y := by
    rcases Nat.eq_zero_or_pos ((m s).n j) with e|pos
    · rw [e]
      exact ⟨fun _ => v,fun _ _ => rfl,fun _ => by rw [sub_self]; exact .zero,fun _ _ => .zero _⟩
    · obtain ⟨y,h⟩ := ih _ ((m s).lt hk j) pos _ ((m s).center pos ha)
      exact ⟨y,fun _ => by omega,h⟩
  choose d zero width good using child
  refine (G.correct hf (precision_big ht' hk) hv (x := fun i s j => d s j i)
    (fun i => allow hf.big hA ht hk m (fun s j e => zero s j e i)
      (fun s j => width s j i))).map ?_
  rintro V ⟨y,hy,cy⟩ sub b e
  exact ⟨y,hy,fun w hw => .join ht' m zero (fun s j => good s j w (sub hw)) (cy w hw) e⟩

end Game

/-- A zero-one signal. -/
def Bit (v : Ω → K) := ∀ i, v i = 0 ∨ v i = 1

namespace Token

/-! ## Sign scaling -/

def signed (v : Ω → K) := 1 + (-2 : K) • v

lemma sign {v : Ω → K} (h : Bit v) : Sign (signed v) := by
  intro i
  rcases h i with g|g
  · left; simp [signed,g]
  · right; simp [signed,g]; ring

def back (v : Ω → K) := (-2 : K)⁻¹ • (v - 1)

variable [CharZero K] {w : Watch K Ω} {A t : ℝ} {c : w.R.Hue} {x₁ x₂ : Ω → K}

lemma forward_back (v : Ω → K) : back (signed v) = v := by
  rw [back,signed,add_sub_cancel_left,inv_smul_smul₀ (by norm_num : (-2 : K) ≠ 0)]

omit [CharZero K] in
lemma signed_like (h : c.Like (w.e x₁) (w.e x₂)) :
    c.Like (w.e (signed x₁)) (w.e (signed x₂)) := by
  simp only [signed,map_add,map_smul]
  exact .add (.refl _) (h.smul _)

omit [CharZero K] in
lemma back_like (h : c.Like (w.e x₁) (w.e x₂)) :
    c.Like (w.e (back x₁)) (w.e (back x₂)) := by
  simp only [back,map_smul,map_sub]
  exact (h.sub (.refl _)).smul _

lemma scale {x : Bool → Slot A → Ω → K} {k : ℕ} {a v y}
    (h : Sound t w (signed v) (fun i u => signed (x i u)) k a y) :
    Sound t w v x k a (fun i => back (y i)) := by
  refine ⟨fun g => back_like (h.cross fun u => signed_like (g u)), ?_, ?_⟩
  · intro c i g
    simpa only [forward_back] using back_like (h.base (i := i) fun u => signed_like (g u))
  · intro T i z hv hx
    rw [back,map_smul,map_sub,map_one]
    refine .smul (.sub (h.track z ?_ ?_) .one) _
    · intro p
      rw [signed,map_add,map_one,map_smul,map_add,p.one,map_smul,zero_add]
      exact T.scalar _ _ (hv p) _
    · intro u
      rw [signed,map_add,map_one,map_smul]
      exact .add .one ((hx u).smul _)

/-- Input error budget. -/
def allowance (A t : ℝ) (thin : Bool) := if thin then -A*t^2 else 100*t

omit [CharZero K] in
lemma cost_forward {σ : Arch K} (hA : 1000 ≤ A) (ht : A ≤ t) {thin}
    (hx : Width (.focus σ) (allowance A t thin) (x₁ - x₂)) :
    Width (.focus σ) (cost A t thin 1) (signed x₁ - signed x₂) := by
  rw [signed,signed,add_sub_add_left_eq_sub, ← smul_sub, neg_smul,two_smul K]
  exact (hx.add hx).neg.mono (one hA ht thin)

lemma cost_back {σ : Arch K} (hA : 32 ≤ A) (ht : A ≤ t) {thin k}
    (hx : Width (.focus σ) (cost A t thin k) (x₁ - signed x₂)) :
    Width (.focus σ) (tokError k A t thin) (back x₁ - x₂) := by
  rw [← forward_back x₂,back,back, ← smul_sub,sub_sub_sub_cancel_right]
  exact hx.half.mono (cost_le hA ht thin k)

end Token

open Token

/-- Token gate on a bit signal. -/
theorem Game.grow [CharZero K] (G : Game K) [G.Live]
    {σ : Arch K} {C A t : ℝ} (hf : Fuel (.focus σ) C)
    (hA : reserve C ≤ A) (ht : A ≤ t)
    {m L : ℕ} (hm : 1 ≤ m) (hle : m ≤ L) (hle' : L ≤ 2*m)
    (thin : Bool → Bool)
    {v : G.Signal} (hv : Bit v)
    {x : Bool → Slot A → G.Signal}
    (hx : ∀ i u, Width (.focus σ) (allowance A t (thin i)) (x i u - v)) :
    G.Get t (fun U =>
      ∃ y : Bool → G.Signal,
        (∀ i, Width (.focus σ) (tokError m A t (thin i)) (y i - v)) ∧
        ∀ w ∈ U, Sound t w v x m (log L) y) := by
  refine (G.grow_sign hf hA ht thin (sign hv)
    (fun i u => cost_forward ((reserve1000 C).trans hA) ht (hx i u))
    hm (.root hm hle hle')).map ?_
  rintro U ⟨y,width,h⟩
  exact ⟨_, fun i => cost_back ((reserve_big C).trans hA) ht (width i),
    fun w hw => scale (h w hw)⟩

end OAI.NumberTheory.RankCircuits.Sharp
