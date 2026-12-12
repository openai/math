module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Scale
import all OAI.Analysis.RealGerm

-- To see through the original Ht implementation just for seq_surjective.


public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

open Filter Topology

variable {α β : Type*} (U : Ultrafilter α)

private theorem seq_surjective : Function.Surjective (Ht.seq U) :=
  fun _ => Quotient.exists_rep _

private def alg : (α → ℝ) →ₐ[ℝ] Ht U where
  __ := Ht.seq U
  commutes' := Ht.seq_const U

private theorem Ht.seq_eq {x y} :
    Ht.seq U x = Ht.seq U y ↔ ∀ᶠ i in U, x i = y i := by
  simp only [le_antisymm_iff, Ht.seq_le, eventually_and]

private theorem factor {X : Type*} [AddCommGroup X] [Module ℝ X]
    (f : (α → ℝ) →ₗ[ℝ] X) (hf : ∀ x, (∀ᶠ i in U, x i = 0) → f x = 0) :
    ∃ g : Ht U →ₗ[ℝ] X, ∀ x, g (Ht.seq U x) = f x := by
  choose s hs using seq_surjective U
  have key x : f (s (Ht.seq U x)) = f x := by
    rw [← sub_eq_zero, ← map_sub]
    apply hf
    apply (Ht.seq_eq U (y := 0)).mp
    rw [map_zero, map_sub, hs, sub_self]
  refine ⟨⟨⟨fun x => f (s x), ?_⟩, ?_⟩, key⟩
  · rintro x y
    obtain ⟨x,rfl⟩ := seq_surjective U x
    obtain ⟨y,rfl⟩ := seq_surjective U y
    rw [key, key, ← map_add, ← map_add, key]
  · intro r x
    change f (s _) = r • f (s _)
    obtain ⟨x,rfl⟩ := seq_surjective U x
    rw [key]
    change f (s (r • alg U x)) = _
    rw [← map_smul]
    exact (key _).trans (map_smul f _ _)

private theorem exists_proj :
    ∃ p : Ht U →ₗ[ℝ] Ht U, ∀ x, p (Ht.seq U x) = trim U x :=
  factor U (trimLinear U) fun _ hx =>
    trim_zero (tendsto_const_nhds.congr' (EventuallyEq.symm hx))

private def proj := (exists_proj U).choose

private theorem proj_seq (x) : proj U (Ht.seq U x) = trim U x :=
  (exists_proj U).choose_spec x

private theorem proj_mono : Monotone (proj U) := by
  intro x y h
  obtain ⟨x,rfl⟩ := seq_surjective U x
  obtain ⟨y,rfl⟩ := seq_surjective U y
  rw [proj_seq, proj_seq]
  exact trim_mono (Ht.seq_le.mp h)

private theorem proj_trim (x) : proj U (trim U x) = trim U x := by
  obtain ⟨y,h⟩ := seq_surjective U (trim U x)
  conv_lhs => rw [← h, proj_seq]
  symm
  rw [trim_eq_iff, Metric.tendsto_nhds]
  intro ε hε
  have h1 := trim_close (U := U) x hε
  rw [← h, ← map_sub, ← Ht.seq_const, abs_lt, ← map_neg, Ht.seq_lt, Ht.seq_lt] at h1
  exact (h1.1.and h1.2).mono fun _ hi => (Real.dist_eq _ _).trans_lt (by
    rw [sub_zero]
    exact abs_lt.mpr hi)

/-- RK map: B → A with ultrafilter B pushing forward to ultrafilter A. -/
structure RK (U : Ultrafilter α) (V : Ultrafilter β) where
  f : β → α
  tendsto : Tendsto f V U

namespace RK

variable {U} {V : Ultrafilter β} (r : RK U V)

theorem eventually_pull {P : α → Prop} :
    (∀ᶠ i in V, P (r.f i)) ↔ ∀ᶠ i in U, P i :=
  ⟨fun h => of_not_not fun h' => by
      obtain ⟨_,hx,hn⟩ := (h.and (r.tendsto.eventually (Ultrafilter.eventually_not.mpr h'))).exists
      exact hn hx,
   r.tendsto.eventually⟩

private theorem exists_coarse :
    ∃ g : Ht U →ₗ[ℝ] Ht V, ∀ x, g (Ht.seq U x) = Ht.seq V (x ∘ r.f) :=
  factor U ((alg V).toLinearMap.comp (LinearMap.funLeft ℝ ℝ r.f)) fun x hx => by
    change Ht.seq V (x ∘ r.f) = 0
    rw [← map_zero (Ht.seq V), Ht.seq_eq]
    exact r.tendsto.eventually hx

private def coarse := r.exists_coarse.choose

private theorem coarse_seq (x) :
    r.coarse (Ht.seq U x) = Ht.seq V (x ∘ r.f) :=
  r.exists_coarse.choose_spec x

private theorem coarse_strictMono : StrictMono r.coarse := by
  intro x y h
  obtain ⟨x,rfl⟩ := seq_surjective U x
  obtain ⟨y,rfl⟩ := seq_surjective U y
  rw [coarse_seq, coarse_seq, Ht.seq_lt]
  exact r.tendsto.eventually (Ht.seq_lt.mp h)

private theorem proj_coarse_trim (x) :
    proj V (r.coarse (trim U x)) = trim V (x ∘ r.f) := by
  obtain ⟨y,h⟩ := seq_surjective U (trim U x)
  rw [← h, coarse_seq, proj_seq, trim_eq_iff]
  have h1 : trim U y = trim U x := by rw [← proj_seq, h, proj_trim]
  exact Tendsto.comp (g := fun i => y i - x i) (trim_eq_iff.mp h1) r.tendsto

/-- Strictly monotone ℝ-linear pullback on heights, respecting trimming. -/
def below : Ht U →ₗ[ℝ] Ht V :=
  r.coarse + ((proj V).comp r.coarse - r.coarse).comp (proj U)

private theorem below_eq (x) :
    r.below x = r.coarse x + (proj V (r.coarse (proj U x)) - r.coarse (proj U x)) := rfl

@[simp] theorem below_trim (x) :
    r.below (trim U x) = trim V (fun i => x (r.f i)) := by
  rw [below_eq, proj_trim, proj_coarse_trim]
  exact add_sub_cancel _ _

private theorem proj_below (x) :
    proj V (r.below (Ht.seq U x)) = trim V (fun i => x (r.f i)) := by
  rw [below_eq, proj_seq, coarse_seq, map_add, map_sub, proj_seq,
    proj_coarse_trim, proj_trim, sub_self, add_zero]; rfl

theorem strictMono : StrictMono r.below := by
  intro x y h
  rcases (proj_mono U h.le).eq_or_lt with e|lt
  · rw [below_eq, below_eq, e]
    gcongr
    exact r.coarse_strictMono h
  obtain ⟨x,rfl⟩ := seq_surjective U x
  obtain ⟨y,rfl⟩ := seq_surjective U y
  apply (proj_mono V).reflect_lt
  rw [proj_below, proj_below]
  simp only [proj_seq, trim_lt_iff] at lt
  obtain ⟨c,hc,h⟩ := lt
  exact trim_lt_iff.mpr ⟨c,hc,r.tendsto.eventually h⟩

@[simp] theorem below_le_below {x y} : r.below x ≤ r.below y ↔ x ≤ y :=
  r.strictMono.le_iff_le

@[simp] theorem below_eq_below {x y} : r.below x = r.below y ↔ x = y :=
  r.strictMono.injective.eq_iff

@[simp] theorem below_zero_iff {x} : r.below x = 0 ↔ x = 0 :=
  by rw [← map_zero r.below, below_eq_below]

@[simp] theorem below_algebraMap (x) :
    r.below (algebraMap ℝ _ x) = algebraMap ℝ _ x :=
  by rw [← trim_const, below_trim, trim_const]

@[expose] def scale (S : Scale α) (r : RK S.U V) : Scale β :=
  ⟨V, fun i => S.weight (r.f i), fun _ => S.nonneg _⟩

@[simp] theorem below_eval (S : Scale α) (r : RK S.U V) (x) :
    r.below (S.eval x) = (r.scale S).eval (fun i => x (r.f i)) :=
  r.below_trim _

end RK

/-- Inner ultrafilters, for the full band convention. -/
structure Inner (α : Type*) where
  kernel : α → Ultrafilter ℕ
  cofinal (i) : (kernel i : Filter ℕ) ≤ atTop

namespace Inner

instance : Inhabited (Inner α) :=
  ⟨fun _ => Ultrafilter.of atTop, fun _ => Ultrafilter.of_le _⟩

variable (u : Inner α)

/-- Use the specified inner ultrafilters for a double limit.
Compare the narrower case `OAI.NumberTheory.Transcendence.Schanuel.GHZ.Close.Glacier`; here
with the RK API this will connect heights by exact linear lifting. -/
@[expose] def both : Ultrafilter (α × ℕ) :=
  U.bind fun i => (u.kernel i).map (Prod.mk i)

theorem eventually_both {P : α × ℕ → Prop} :
    (∀ᶠ i in u.both U, P i) ↔ ∀ᶠ i in U, ∀ᶠ n in u.kernel i, P (i,n) := Iff.rfl

theorem via_limit {P : α × ℕ → Prop}
    (h : ∀ᶠ i in U, ∀ᶠ n in atTop, P (i,n)) :
    ∀ᶠ i in u.both U, P i :=
  (u.eventually_both U).mpr (h.mono fun i => (·.filter_mono (u.cofinal i)))

@[expose] def rk : RK U (u.both U) :=
  ⟨Prod.fst, tendsto_def.2 fun _ h =>
    u.via_limit U ((eventually_mem_set.mpr h).mono fun _ hx => Eventually.of_forall fun _ => hx)⟩

@[expose] def deeper (S : Scale α) : Scale (α × ℕ) :=
  (u.rk S.U).scale S

variable (S : Scale α)

theorem vanishes {x : α × ℕ → ℝ} (hx : ∀ᶠ i in S.U, Tendsto (fun n => x (i,n)) atTop (𝓝 0)) :
    (u.deeper S).eval x = 0 := by
  refine trim_zero (tendsto_def.mpr fun _ h => u.via_limit S.U <| hx.mono fun i hi => ?_)
  have := hi.const_mul (S.weight i)
  rw [mul_zero] at this
  exact this.eventually h

theorem eq_of_sub {x y : α × ℕ → ℝ}
    (h : ∀ᶠ i in S.U, Tendsto (fun n => x (i,n) - y (i,n)) atTop (𝓝 0)) :
    (u.deeper S).eval x = (u.deeper S).eval y :=
  sub_eq_zero.mp ((Scale.eval_sub _ x y).symm.trans (u.vanishes S h))

theorem eq_of_tendsto {x : α × ℕ → ℝ} {y : α → ℝ}
    (h : ∀ᶠ i in S.U, Tendsto (fun n => x (i,n)) atTop (𝓝 (y i))) :
    (u.deeper S).eval x = (u.rk S.U).below (S.eval y) := by
  rw [RK.below_eval]
  exact u.eq_of_sub S (h.mono fun _ hi => tendsto_sub_nhds_zero_iff.mpr hi)

end Inner

end OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates
