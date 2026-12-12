module

public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.PolylogDeriv
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Series

/-!
# Confluence relation

Based on Minoru Hirose, *Confluence relations, Hoffman basis over
ℤ_(2), and the Deligne–Drinfeld conjecture*, arXiv:2610.23719.

Here we deduce the needed relation from differential equations.
Namely, for a homogeneous legal kernel element supported on safe
words, the merged value belongs to twice the lattice of associator
coefficients of that weight. Indeed, by the merger bound, that
value is the regularized limit; meanwhile by recursion, the whole
function can be expressed as a combination of KZ path functions
with coefficients in twice the lattice.

We also record here the realization formula for actual multiple zeta
values.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves

variable {A : Words ℂ Bool}

theorem IsKZ.mzv (h : IsKZ A) {s : List ℕ} (hs : Admissible s) :
    A (code s) = (-1) ^ s.length * (mzv s : ℂ) := by
  rw [h.aux_value (code_end s) hs.code_head, hs.G_eq]
  push_cast
  rfl

theorem Realization.assemblyStep : Realization := fun _ h _ => h.mzv

/-! ## Spaces -/

/-- Module spanned by coefficients in a weight. -/
def coeffSpace (R : Type*) [CommRing R] [Algebra R ℂ] (A : Words ℂ Bool) (n : ℕ) :=
  Submodule.span R (A '' {w | w.length = n})

variable {x y : ℂ} {m n : ℕ}

section
variable {R : Type*} [CommRing R] [Algebra R ℂ]

theorem coeff_mem {w : List Bool} (hw : w.length = n) :
    A w ∈ coeffSpace R A n := Submodule.subset_span ⟨w,hw,rfl⟩

theorem IsKZ.one_mem (h : IsKZ A) : 1 ∈ coeffSpace R A 0 := by
  rw [← h.nil]; exact coeff_mem rfl

theorem shuffleSum_mem (S : Submodule R ℂ) {f : List Bool → ℂ} {u v : List Bool}
    (hf : ∀ w ∈ shuffles u v, f w ∈ S) :
    shuffleSum f u v ∈ S := by
  apply list_sum_mem
  intro x hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  exact hf w hw

theorem IsKZ.mul_mem (h : IsKZ A) (hx : x ∈ coeffSpace R A m)
    (hy : y ∈ coeffSpace R A n) :
    x * y ∈ coeffSpace R A (m+n) := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x*y ∈ coeffSpace R A (m+n))
    ?_ (by simp) (by simp) ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    rw [← h.shuffle]
    exact shuffleSum_mem _ fun _ hw =>
      coeff_mem ((length_of_mem_shuffles hw).trans (congrArg₂ _ hu hv))
  · intros; rw [add_mul]; exact add_mem ‹_› ‹_›
  · intros; rw [mul_add]; exact add_mem ‹_› ‹_›
  · intros; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ‹_›
  · intros; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ‹_›

end

namespace Confluence

open Filter Topology Letter

def evenSpace (A : Words ℂ Bool) (n : ℕ) : Submodule ℤ ℂ :=
  Ideal.span {(2:ℤ)} • coeffSpace ℤ A n

theorem even_of_double (hx : x ∈ coeffSpace ℤ A n) : x + x ∈ evenSpace A n := by
  rw [← two_smul ℤ]
  exact Submodule.smul_mem_smul (Ideal.subset_span (by simp)) hx

theorem even_mul (h : IsKZ A) (hx : x ∈ evenSpace A m) (hy : y ∈ coeffSpace ℤ A n) :
    x*y ∈ evenSpace A (m+n) := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr z hz; rw [smul_mul_assoc]
    exact Submodule.smul_mem_smul hr (h.mul_mem hz hy)
  · intro _ _ hf hg; rw [add_mul]; exact add_mem hf hg

/-! ## Specialization at 0 -/

def mergedValue (A : Words ℂ Bool) := extend (fun w => A (w.map merge))

@[simp] theorem merged_word (A : Words ℂ Bool) (w : W) :
    mergedValue A (word w) = A (w.map merge) := extend_word ..

variable {P : Poly} {p : W → Prop}

theorem On.merged_mem (h : On p P) (S : Submodule ℤ ℂ)
    (hw : ∀ w, p w → A (w.map merge) ∈ S) :
    mergedValue A P ∈ S :=
  h.induct (by simp) (fun w hp => by rw [merged_word]; exact hw w hp)
    (fun _ _ hf hg => by rw [map_add]; exact add_mem hf hg)
    (fun _ hf => by rw [map_neg]; exact neg_mem hf)

theorem On.proj_on (h : On p P) : On p (proj P) :=
  h.map fun w hw => by
    by_cases hp : IsPure w
    · rw [hp.proj_eq]; exact .single hw
    · rw [proj_eq_zero hp]; exact .zero

theorem On.halve (h : On p (P + P)) : On p P := by
  intro w hw
  apply h
  rw [Finsupp.add_apply]
  omega

def polylog (P : Poly) (t : ℝ) : ℂ := extend G P t

def initial (A : Words ℂ Bool) (P : Poly) : ℂ := mergedValue A (proj P)

theorem On.initial_even (h : On (fun w => w.length = n) P)
    (hk : P ∈ kernel Y) : initial A P ∈ evenSpace A n := by
  obtain ⟨Q,hQ⟩ := kernel_proj hk
  have hs := h.proj_on
  rw [hQ] at hs
  rw [initial,hQ,map_add]
  exact even_of_double (hs.halve.merged_mem _ fun w hw =>
    coeff_mem ((List.length_map ..).trans hw))

theorem On.initial_tendsto (h : On Legal P) (ha : IsKZ A) :
    Tendsto (polylog P) (𝓝[>] 0) (𝓝 (initial A P)) := by
  unfold initial polylog
  refine h.induct (by simp) ?_ ?_ ?_
  · intro w hw
    by_cases hp : IsPure w
    · rw [hp.proj_eq,merged_word,ha.pure_value hw hp]
      simpa using hw.at_zero.ofReal
    · rw [proj_eq_zero hp]
      simpa [G_at_zero hp] using hw.at_zero.ofReal
  · intro _ _ hf hg; simpa using hf.add hg
  · intro _ hf; simpa using hf.neg

theorem On.initial_wx (h : On Legal P) : initial A (del wx Y P) = 0 := by
  change mergedValue A (proj (D Y X P)) = 0
  rw [h.proj_YX,map_zero]

theorem On.polylog_deriv (h : On Legal P) (t : ℝ) (ht : t ∈ Set.Ioo 0 1) :
    HasDerivAt (polylog P)
      (polylog (del wx Y P) t / t + polylog (del wy Y P) t / (t-1)) t := by
  unfold polylog
  simpa [div_eq_mul_inv,mul_comm] using (h.deriv ht).ofReal_comp

/-! ## Integrating -/

/-- Sums of positive-length path functions with even coefficients. -/
inductive Expansion (A : Words ℂ Bool) (F : List Bool → ℝ → ℂ) (n : ℕ) :
    (ℝ → ℂ) → Prop
  | zero : Expansion A F n 0
  | term {c : ℂ} {m : ℕ} {w : List Bool}
      (hc : c ∈ evenSpace A m) (hw : w.getLast? = some true) (hn : m + w.length = n) :
      Expansion A F n (fun t => c * F w t)
  | add {f g} : Expansion A F n f → Expansion A F n g → Expansion A F n (f+g)
  | congr {f g} : Expansion A F n f → Set.EqOn f g (Set.Ioo 0 1) → Expansion A F n g

variable {F : List Bool → ℝ → ℂ}

namespace Expansion

variable {g : ℝ → ℂ}

theorem at_zero (h : Expansion A F n g) (hf : IsKZPath A F) :
    Tendsto g (𝓝[>] 0) (𝓝 0) := by
  induction h with
  | zero => exact tendsto_const_nhds
  | @term c m w _ hw => simpa using (hf.at_zero w hw).const_mul c
  | add _ _ i j => simpa [Pi.add_def] using i.add j
  | congr _ he i => exact i.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) he)

theorem reg (h : Expansion A F n g) (ha : IsKZ A) (hf : IsKZPath A F) :
    ∃ x ∈ evenSpace A n, RegAt g x := by
  induction h with
  | zero => exact ⟨0,zero_mem _,RegAt.of_tendsto tendsto_const_nhds⟩
  | @term c m w hc _ hn =>
    exact ⟨_,hn ▸ even_mul ha hc (coeff_mem rfl), (hf.regularize w).const_mul c⟩
  | add _ _ i j =>
    obtain ⟨_,hx,rx⟩ := i
    obtain ⟨_,hy,ry⟩ := j
    exact ⟨_,add_mem hx hy,rx.add ry⟩
  | congr _ he i =>
    obtain ⟨_,hx,rx⟩ := i
    exact ⟨_,hx,rx.congr he⟩

theorem integrate (h : Expansion A F n g) (hf : IsKZPath A F) (b : Bool) :
    ∃ f, Expansion A F (n+1) f ∧
      ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f (g t / (t - if b then 1 else 0)) t := by
  induction h with
  | zero => exact ⟨0,.zero,fun _ _ => by simp⟩
  | @term c m w hc hw hn =>
    refine ⟨_, .term (w := b :: w) hc (by simp [List.getLast?_cons,hw])
      (by simp [← hn,Nat.add_assoc]), fun t ht => ?_⟩
    rw [mul_div_assoc]; exact (hf.deriv b w ht).const_mul c
  | add _ _ i j =>
    obtain ⟨_,hx,dx⟩ := i
    obtain ⟨_,hy,dy⟩ := j
    exact ⟨_,hx.add hy,fun t ht => by rw [Pi.add_apply,add_div]; exact (dx t ht).add (dy t ht)⟩
  | congr _ he i =>
    obtain ⟨_,hx,dx⟩ := i
    exact ⟨_,hx,fun t ht => by rw [← he ht]; exact dx t ht⟩

end Expansion

theorem On.del_len {p : Weight} (h : On (fun w => w.length = n+1) P) :
    On (fun w => w.length = n) (del p Y P) :=
  h.map (fun w hw => (on_del _ _ w).mono fun _ hc => Nat.succ.inj (hc.length.symm.trans hw))

theorem polylog_expansion (ha : IsKZ A) (hf : IsKZPath A F)
    (hl : On Legal P) (hs : On (fun w => w.length = n) P)
    (hk : P ∈ kernel Y) :
    Expansion A F n (fun t => polylog P t - initial A P) := by
  induction n generalizing P with
  | zero =>
    refine Expansion.zero.congr fun t _ => ?_
    simp only [Pi.zero_apply,eq_comm (a := (0:ℂ)),sub_eq_zero]
    unfold polylog initial
    refine hs.induct (by simp) ?_ ?_ ?_
    · intro w hw; obtain rfl := List.length_eq_zero_iff.mp hw
      rw [(show IsPure [] from fun _ => by simp).proj_eq]
      simp [ha.nil]
    · intro _ _ h g; simp [h,g]
    · intro _ h; simp [h]
  | succ n ih =>
    have hx := ih (hl.del_legal wx) hs.del_len (kernel_wx hk)
    have hy := ih (hl.del_legal wy) hs.del_len (kernel_wy hk)
    have hc : initial A (del wy Y P) ∈ evenSpace A n :=
      hs.del_len.initial_even (kernel_wy hk)
    obtain ⟨f,hf',df⟩ := hx.integrate hf false
    obtain ⟨g,hg,dg⟩ := hy.integrate hf true
    have he := (hf'.add hg).add (Expansion.term (w := [true]) hc rfl rfl)
    refine he.congr (eq_path (he.at_zero hf) ?_ ?_)
    · simpa using (hl.initial_tendsto ha).sub_const (initial A P)
    · intro t ht
      refine ⟨_, ?_, (hl.polylog_deriv t ht).sub_const _⟩
      convert ((df t ht).add (dg t ht)).add
        ((hf.deriv true [] ht).const_mul (initial A (del wy Y P))) using 1
      · simp only [hl.initial_wx, hf.nil ht, Bool.false_eq_true, ite_false, ite_true, sub_zero]
        rw [← mul_div_assoc, mul_one, add_assoc, ← add_div, sub_add_cancel]

theorem polylog_reg (ha : IsKZ A) (hl : On Legal P) (hs : On Safe P) :
    RegAt (polylog P) (mergedValue A P) := by
  unfold polylog
  refine (hl.and hs).induct ?_ ?_ ?_ ?_
  · apply RegAt.of_tendsto; simp
  · intro w hw; simpa using ha.reg_safe hw.1 hw.2
  · intro _ _ h g; simpa [Pi.add_def] using h.add g
  · intro _ h; simpa [Pi.neg_def] using h.neg

/-- Merging legal safe words in a kernel element gives a relation mod 2. -/
theorem confluence (ha : IsKZ A) (hl : On Legal P) (hsafe : On Safe P)
    (hs : On (fun w => w.length = n) P) (hk : P ∈ kernel Y) :
    mergedValue A P ∈ evenSpace A n := by
  obtain ⟨F,hf⟩ := ha.path
  obtain ⟨x,hx,rx⟩ := (polylog_expansion ha hf hl hs hk).reg ha hf
  have hr : RegAt (polylog P) (x + initial A P) := by
    simpa [Pi.add_def] using rx.add (RegAt.of_tendsto (tendsto_const_nhds (x := initial A P)))
  rw [(polylog_reg ha hl hsafe).unique hr]
  exact add_mem hx (hs.initial_even hk)

/-- Combine with the combinatorial reduction. -/
theorem code_reduction (ha : IsKZ A) {s : List ℕ} (hs : ∀ k ∈ s, 0 < k)
    (S : Submodule ℤ ℂ) (he : evenSpace A s.sum ≤ S)
    (hg : ∀ w, Good s.length s.sum (odds s) w → A (w.map merge) ∈ S) :
    A (code s) ∈ S := by
  obtain ⟨w,hw,hn,hl,hsafe,P,hP,hk⟩ := reduction hs
  have h := he (confluence ha
    ((On.single hl).sub (hP.mono fun _ g => g.legal))
    ((On.single hsafe).sub (hP.mono fun _ g => g.guard.safe))
    ((On.single hn).sub (hP.mono fun _ g => g.len)) hk)
  rw [map_sub,merged_word,hw] at h
  exact (S.sub_mem_iff_left (hP.merged_mem S hg)).mp h

end Confluence

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
