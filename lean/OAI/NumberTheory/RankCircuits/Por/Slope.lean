module

public import OAI.NumberTheory.RankCircuits.Por.Area

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


variable {ε x y : ℝˢ}

lemma Size.plus (X : Size x ε) (Y : Size y ε) : Size (x + y) ε := by trop

lemma Size.span_add (X : Size x ε) (Y : Size y ε) :
    Por.span ε (x+y) = Por.span ε x + Por.span ε y := by
  apply (X.plus Y).span.unique
  rw [add_div]
  exact X.span.add Y.span

lemma Size.minus (X : Size x ε) (Y : Size y ε) (p : 0 < ε)
    (h : Por.span ε y < Por.span ε x) : Size (x-y) ε := by
  have k := X.span.sub Y.span
  rw [← sub_div] at k
  have u := (HasSt.zero.lt k).mp (sub_pos.mpr h)
  trop

/-- Nonnegative rate with superadditive total. -/
structure Slope (ε : ℝˢ) where
  pos : 0 < ε
  f {x : ℝˢ} : Size x ε → ℝ
  nn {x : ℝˢ} (X : Size x ε) : 0 ≤ f X
  add {x y : ℝˢ} (X : Size x ε) (Y : Size y ε) :
    span ε x * f X + span ε y * f Y ≤ span ε (x+y) * f (X.plus Y)

namespace Slope
variable (s : Slope ε)

/-- Infimum of the rate. -/
def floor := sInf {v | ∃ x, ∃ X : Size x ε, s.f X = v}

lemma floor_le (X : Size x ε) : s.floor ≤ s.f X :=
  csInf_le ⟨0,by rintro _ ⟨_,Y,rfl⟩; exact s.nn Y⟩ ⟨_,X,rfl⟩


lemma pack (X : Size x ε) (Y : Size y ε) :
    (span ε y - span ε x) * s.f X ≤ span ε y * s.f Y := by
  have p := X.span_pos s.pos
  obtain ⟨n,h⟩ := exists_nat_gt (span ε y / span ε x)
  rw [div_lt_iff₀ p] at h
  induction n generalizing y with
  | zero => push_cast at h; exfalso; linarith [Y.span_pos s.pos]
  | succ n ih =>
    by_cases l : span ε x < span ε y
    · obtain ⟨z,Z,rfl⟩ : ∃ z, Size z ε ∧ z + x = y :=
        ⟨_,Y.minus X s.pos l,sub_add_cancel ..⟩
      push_cast at h
      have e := Z.span_add X
      rw [e] at h
      have k := ih Z (by linarith)
      have g := s.add Z X
      rw [e] at *
      linarith
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (s.nn _))
        (mul_nonneg (Y.span_pos s.pos).le (s.nn _))

include s in
lemma possible (t : ℝ) (p : 0 < t) : ∃ y, Size y ε ∧ span ε y = t := by
  have e : 0 < std t := by standardize; exact p
  have Y : Size (std t * ε) ε := by trop [s.pos]
  refine ⟨_,Y,Y.span.unique ?_⟩
  rw [mul_div_cancel_right₀ _ s.pos.ne']
  trop


lemma slope_bound {C D : ℝ}
    (u : ∀ {y} (Y : Size y ε), span ε y * s.f Y ≤ span ε y * C + D)
    (X : Size x ε) : s.f X ≤ C := by
  by_contra! l
  obtain ⟨t,h⟩ := exists_gt (max 0 ((span ε x * s.f X + D)/(s.f X-C)))
  rw [max_lt_iff,div_lt_iff₀ (sub_pos.mpr l)] at h
  obtain ⟨_,Y,rfl⟩ := s.possible t h.1
  linarith [u Y,s.pack X Y]


lemma small {a} (p : s.floor < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {x} (X : Size x ε), span ε x < δ → s.f X < a := by
  obtain ⟨_,X,_⟩ := s.possible 1 one_pos
  obtain ⟨_,⟨y,Y,rfl⟩,h⟩ := exists_lt_of_csInf_lt
    (show {v | ∃ x, ∃ Z : Size x ε, s.f Z = v}.Nonempty from ⟨_,_,X,rfl⟩) p
  have py := Y.span_pos s.pos
  have pa := lt_of_le_of_lt (s.nn Y) h
  refine ⟨min (span ε y) ((a-s.f Y)*span ε y/a), lt_min py
    (div_pos (mul_pos (by linarith) py) pa), ?_⟩
  intro x X l
  rw [lt_min_iff, lt_div_iff₀ pa] at l
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr l.1).le
  linarith [s.pack X Y]

open Filter
open scoped Topology

lemma limit_small {ι : Type*} {l : Filter ι} {z : ι → ℝˢ} (Z : ∀ i, Size (z i) ε)
    (lim : Tendsto (fun i => span ε (z i)) l (𝓝 0)) :
    Tendsto (fun i => s.f (Z i)) l (𝓝 s.floor) := by
  refine tendsto_order.2 ⟨fun a p => Eventually.of_forall fun i => lt_of_lt_of_le p
    (s.floor_le (Z i)), fun a p => ?_⟩
  obtain ⟨_,δ,u⟩ := s.small p
  exact (lim.eventually (gt_mem_nhds δ)).mono fun i => u (Z i)


lemma const
    (double : ∀ {x} (X : Size x ε),
      span ε (x+x) * s.f (X.plus X) = span ε x * s.f X + span ε x * s.f X)
    (X : Size x ε) : s.f X = s.floor := by
  apply le_antisymm _ (s.floor_le X)
  by_contra! h
  obtain ⟨δ,p,u⟩ := s.small h
  have q {y} (Y : Size y ε) (k : s.f Y = s.f X) : δ ≤ span ε y :=
    le_of_not_gt fun l => (u Y l).ne k
  suffices bound : ∀ (n : ℕ) {y} (Y : Size y ε), s.f Y = s.f X → (n+1:ℝ)*δ ≤ span ε y by
    obtain ⟨n,l⟩ := exists_nat_gt (span ε x / δ)
    linarith [bound n X rfl,(div_lt_iff₀ p).mp l]
  intro n
  induction n with
  | zero => intro y Y k; push_cast; linarith [q Y k]
  | succ n ih =>
    intro y Y k
    obtain ⟨z,Z,rfl⟩ : ∃ z, Size z ε ∧ z + z = y := ⟨y/2,by trop,by ring⟩
    have d := double Z
    rw [Z.span_add Z] at d ⊢
    have e : s.f Z = s.f Y := by
      apply mul_left_cancel₀ (Z.span_pos s.pos).ne'
      linarith
    push_cast
    linarith [ih Z (e.trans k),q Z (e.trans k)]
