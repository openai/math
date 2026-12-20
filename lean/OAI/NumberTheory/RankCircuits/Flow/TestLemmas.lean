module

public import OAI.NumberTheory.RankCircuits.Flow.Test

/-! API for flow test syntax and recoverability (see `Flow.Test`). -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow

variable {P : Ports} {Ω X Y Z A : Type} {ι : Type*} {d e : ℝ}

namespace Test

variable {r : Read P Ω} {S T U : Test P Ω} {a b : Ω}


@[simp] theorem notMem_zero : r ∉ (0 : Test P Ω) := Multiset.notMem_zero _
@[simp] theorem mem_singleton {s} : r ∈ ({s} : Test P Ω) ↔ r = s := Multiset.mem_singleton

@[simp] theorem mem_exact {f : Ω → A} : r ∈ (exact d f : Test P Ω) ↔ r = .exact d f :=
  mem_singleton
@[simp] theorem mem_probe {p f} : r ∈ probe d p f ↔ r = .probe d p f := mem_singleton

@[simp] theorem mem_add : r ∈ S + T ↔ r ∈ S ∨ r ∈ T := Multiset.mem_add

@[simp] theorem mem_sum {s : Finset ι} {T : ι → Test P Ω} :
    r ∈ (∑ i ∈ s, T i) ↔ ∃ i ∈ s, r ∈ T i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [ha, ih]

@[simp] theorem mem_pull {f : Ω → X} {T : Test P X} :
    r ∈ T.pull f ↔ ∃ s ∈ T, s.pull f = r := Multiset.mem_map

@[simp] theorem mem_retime {h} : r ∈ T.retime h ↔ ∃ s ∈ T, s.retime h = r := Multiset.mem_map

section
variable (r S T d e)


section
variable (g : X → Ω)

@[simp] theorem zero_pull : (0 : Test P Ω).pull g = 0 := rfl
@[simp] theorem singleton_pull :
    ({r} : Test P Ω).pull g = {r.pull g} := rfl

@[simp] theorem exact_pull (f : Ω → A) :
    (exact d f : Test P Ω).pull g = exact d (f ∘ g) := rfl

@[simp] theorem probe_pull (p : P.Label) (f : Ω → P.Val p) :
    (probe d p f).pull g = probe d p (f ∘ g) := rfl

@[simp] theorem add_pull :
    (S + T).pull g = S.pull g + T.pull g :=
  Multiset.map_add _ _ _

@[simp] theorem sum_pull (s : Finset ι) (T : ι → Test P Ω) :
    (∑ i ∈ s, T i).pull g = ∑ i ∈ s, (T i).pull g := by
  let l : Test P Ω →+ Test P X := ⟨⟨(·.pull g), rfl⟩, fun _ _ ↦ add_pull ..⟩
  exact map_sum l T s

end

section
variable (g : ℝ → ℝ)

@[simp] theorem zero_retime : (0 : Test P Ω).retime g = 0 := rfl
@[simp] theorem singleton_retime :
    ({r} : Test P Ω).retime g = {r.retime g} := rfl

@[simp] theorem exact_retime (f : Ω → A) :
    (exact d f : Test P Ω).retime g = exact (g d) f := rfl

@[simp] theorem probe_retime (p : P.Label) (f : Ω → P.Val p) :
    (probe d p f).retime g = probe (g d) p f := rfl

@[simp] theorem add_retime :
    (S + T).retime g = S.retime g + T.retime g :=
  Multiset.map_add _ _ _

@[simp] theorem sum_retime (s : Finset ι) (T : ι → Test P Ω) :
    (∑ i ∈ s, T i).retime g = ∑ i ∈ s, (T i).retime g := by
  let l : Test P Ω →+ Test P Ω := ⟨⟨(·.retime g), rfl⟩, fun _ _ ↦ add_retime ..⟩
  exact map_sum l T s

end

section
variable (g : ℝ)

@[simp] theorem zero_shift : (0 : Test P Ω).shift g = 0 := rfl
@[simp] theorem singleton_shift :
    ({r} : Test P Ω).shift g = {r.retime (· + g)} := rfl

@[simp] theorem exact_shift (f : Ω → A) :
    (exact d f : Test P Ω).shift g = exact (d + g) f := rfl

@[simp] theorem probe_shift (p : P.Label) (f : Ω → P.Val p) :
    (probe d p f).shift g = probe (d + g) p f := rfl

@[simp] theorem add_shift :
    (S + T).shift g = S.shift g + T.shift g :=
  Multiset.map_add _ _ _

@[simp] theorem sum_shift (s : Finset ι) (T : ι → Test P Ω) :
    (∑ i ∈ s, T i).shift g = ∑ i ∈ s, (T i).shift g := by
  let l : Test P Ω →+ Test P Ω := ⟨⟨(·.shift g), rfl⟩, fun _ _ ↦ add_shift ..⟩
  exact map_sum l T s

end

@[simp] theorem pull_id : T.pull id = T := Multiset.map_id _
@[simp] theorem retime_id : T.retime id = T := Multiset.map_id _

@[simp] theorem pull_pull (f : X → Ω) (g : Y → X) :
    (T.pull f).pull g = T.pull (f ∘ g) :=
  Multiset.map_map _ _ _

@[simp] theorem retime_retime (f g) :
    (T.retime f).retime g = T.retime (g ∘ f) :=
  Multiset.map_map _ _ _

@[simp] theorem pull_retime (f : X → Ω) (g) :
    (T.pull f).retime g = (T.retime g).pull f :=
  (Multiset.map_map _ _ _).trans (Multiset.map_map (·.pull f) (·.retime g) T.reads).symm

@[simp] theorem pull_shift (f : X → Ω) :
    (T.pull f).shift d = (T.shift d).pull f :=
  pull_retime ..

@[simp] theorem shift_zero : T.shift 0 = T := by
  simp only [shift, add_zero]; exact T.retime_id

@[simp] theorem shift_shift :
    (T.shift d).shift e = T.shift (d + e) := by
  simp [shift, Function.comp_def, add_assoc]

end

/-! Boundedness -/

@[simp] theorem bounded_zero : (0 : Test P Ω).Bounded d := by simp [Bounded]

@[simp] theorem bounded_singleton :
    ({r} : Test P Ω).Bounded d ↔ r.depth ≤ d := by simp [Bounded]

@[simp] theorem bounded_exact {f : Ω → A} :
    (exact e f : Test P Ω).Bounded d ↔ e ≤ d := bounded_singleton

@[simp] theorem bounded_probe {p : P.Label} {f : Ω → P.Val p} :
    (probe e p f).Bounded d ↔ e ≤ d := bounded_singleton

theorem Bounded.mono (h : T.Bounded d) (l : d ≤ e) : T.Bounded e :=
  fun r m ↦ (h r m).trans l

@[simp] theorem bounded_add :
    (S + T).Bounded d ↔ S.Bounded d ∧ T.Bounded d := by
  simp [Bounded, or_imp, forall_and]

@[simp] theorem bounded_sum {s : Finset ι} {T : ι → Test P Ω} :
    (∑ i ∈ s, T i).Bounded d ↔ ∀ i ∈ s, (T i).Bounded d := by
  constructor
  · exact fun h i m r n ↦ h r (mem_sum.mpr ⟨i, m, n⟩)
  · intro h r n
    obtain ⟨i, m, n⟩ := mem_sum.mp n
    exact h i m r n

@[simp] theorem bounded_pull {f : X → Ω} :
    (T.pull f).Bounded d ↔ T.Bounded d := by
  constructor
  · exact fun h r m ↦ h (r.pull f) (mem_pull.mpr ⟨r, m, rfl⟩)
  · intro h r m
    obtain ⟨s, ms, rfl⟩ := mem_pull.mp m
    exact h s ms

theorem Bounded.retime (h : T.Bounded d) {g} (hg : Monotone g) :
    (T.retime g).Bounded (g d) := by
  intro r m
  obtain ⟨s, ms, rfl⟩ := mem_retime.mp m
  exact hg (h s ms)

theorem Bounded.shift (h : T.Bounded d) (e) :
    (T.shift e).Bounded (d + e) :=
  h.retime (fun _ _ l ↦ add_le_add_left l _)


@[elab_as_elim] theorem induction {motive : Test P Ω → Prop} (T : Test P Ω)
    (zero : motive 0) (step : ∀ r T, motive T → motive ({r} + T)) : motive T := by
  change Multiset (Read P Ω) at T
  induction T using Multiset.induction_on with
  | empty => exact zero
  | @cons r t ih =>
    have e : r ::ₘ t = {r} + t := by simp
    rw [e]
    exact step r t ih

theorem exists_bounded (T : Test P Ω) : ∃ d, T.Bounded d := by
  induction T using induction with
  | zero => exact ⟨0, bounded_zero⟩
  | step r T ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨max r.depth d, bounded_add.mpr
      ⟨bounded_singleton.mpr (le_max_left ..), h.mono (le_max_right ..)⟩⟩

/-! Recoverability -/

theorem can_exact {f : Ω → A} :
    T.Can (.exact d f) ↔ T.Determines d f := by
  constructor
  · intro h
    cases h with
    | determined h => exact h
  · exact fun h ↦ .determined h

theorem Agree.mono (l : d ≤ e) (h : T.Agree d a b) : T.Agree e a b :=
  fun _ k _ _ m ↦ h (l.trans k) m

theorem Determines.mono {f : Ω → A} (l : d ≤ e) (h : T.Determines e f) :
    T.Determines d f :=
  fun _ _ m ↦ h (m.mono l)

theorem Can.lower (l : d ≤ r.depth) (h : T.Can r) :
    T.Can ⟨d, r.band, r.fn⟩ := by
  induction h with
  | determined h => exact .determined (h.mono l)
  | givenProbe k m => exact .givenProbe (l.trans k) m
  | subProbe _ _ i j => exact .subProbe (i l) (j l)

theorem can_of_mem (m : r ∈ T) : T.Can r := by
  obtain ⟨d, B, f⟩ := r
  cases B with
  | exact A => exact .determined (fun _ _ a ↦ a le_rfl m)
  | probe p => exact .givenProbe le_rfl m

theorem Agree.of_le (l : S ≤ T) (h : T.Agree d a b) : S.Agree d a b :=
  fun _ k _ _ m ↦ (can_exact.mp (l m)) (h.mono k)

theorem Can.of_le (l : S ≤ T) (h : S.Can r) : T.Can r := by
  induction h with
  | determined h => exact .determined fun _ _ a ↦ h (a.of_le l)
  | givenProbe k m => exact (l m).lower k
  | subProbe _ _ i j => exact .subProbe i j

instance : Preorder (Test P Ω) where
  le_refl _ := fun _ ↦ can_of_mem
  le_trans _ _ _ h k := fun _ m ↦ (h m).of_le k

@[simp] theorem singleton_le : ({r} : Test P Ω) ≤ T ↔ T.Can r :=
  ⟨fun h ↦ h (by simp), fun h _ m ↦ mem_singleton.mp m ▸ h⟩

@[simp] theorem exact_le {f : Ω → A} : exact d f ≤ T ↔ T.Determines d f :=
  singleton_le.trans can_exact

@[simp] theorem probe_le {p : P.Label} {f : Ω → P.Val p} :
    probe d p f ≤ T ↔ T.Can (.probe d p f) :=
  singleton_le

theorem Agree.eq {f : Ω → A} (h : T.Agree d a b) (l : exact d f ≤ T) :
    f a = f b :=
  exact_le.mp l h

theorem exact_mono {f : Ω → A} (h : d ≤ e) :
    (exact d f : Test P Ω) ≤ exact e f :=
  exact_le.mpr (fun _ _ a ↦ a h (by simp))

@[simp] theorem nonneg : 0 ≤ T := fun _ m ↦ (notMem_zero m).elim

@[simp] theorem fst_le : S ≤ S + T :=
  fun _ m ↦ can_of_mem (mem_add.mpr (.inl m))
@[simp] theorem snd_le : T ≤ S + T :=
  fun _ m ↦ can_of_mem (mem_add.mpr (.inr m))

@[simp] theorem add_le : S + T ≤ U ↔ S ≤ U ∧ T ≤ U :=
  ⟨fun h ↦ ⟨fst_le.trans h, snd_le.trans h⟩,
   fun h _ m ↦ (mem_add.mp m).elim (fun a ↦ h.1 a) (fun a ↦ h.2 a)⟩

instance : AddLeftMono (Test P Ω) :=
  ⟨fun _ _ _ h ↦ add_le.mpr ⟨fst_le, h.trans snd_le⟩⟩

theorem le_sum {s : Finset ι} {T : ι → Test P Ω} {i} (m : i ∈ s) :
    T i ≤ ∑ i ∈ s, T i :=
  fun _ h ↦ can_of_mem (mem_sum.mpr ⟨i, m, h⟩)

theorem le_total [Fintype ι] (T : ι → Test P Ω) (i : ι) :
    T i ≤ ∑ i, T i := le_sum (Finset.mem_univ i)

@[simp] theorem sum_le {s : Finset ι} {T : ι → Test P Ω} :
    (∑ i ∈ s, T i) ≤ U ↔ ∀ i ∈ s, T i ≤ U := by
  constructor
  · exact fun h _ m ↦ (le_sum m).trans h
  · intro h r m
    obtain ⟨i, a, b⟩ := mem_sum.mp m
    exact h i a b

theorem Agree.pull {f : X → Ω} {x y} (h : (T.pull f).Agree d x y) :
    T.Agree d (f x) (f y) :=
  fun _ l _ g m ↦ h l (f := g ∘ f) (mem_pull.mpr ⟨_, m, rfl⟩)

theorem Can.pull (f : X → Ω) (h : T.Can r) :
    (T.pull f).Can (r.pull f) := by
  induction h with
  | determined h => exact .determined (fun _ _ a ↦ h a.pull)
  | givenProbe k m => exact .givenProbe k (mem_pull.mpr ⟨_, m, rfl⟩)
  | @subProbe d p g g' _ _ i j =>
    exact Can.subProbe (f := g ∘ f) (g := g' ∘ f) i j

theorem pull_mono (h : S ≤ T) (f : X → Ω) : S.pull f ≤ T.pull f := by
  intro r m
  obtain ⟨s, n, rfl⟩ := mem_pull.mp m
  exact (h n).pull f

theorem pull_le {f : X → Ω} {U : Test P X}
    (h : ∀ r ∈ T, U.Determines r.depth (r.fn ∘ f)) :
    T.pull f ≤ U := by
  intro r m
  obtain ⟨s, n, rfl⟩ := mem_pull.mp m
  exact .determined (h s n)

theorem Bounded.pull_le (b : T.Bounded d) {f : X → Ω} {U : Test P X}
    (h : U.Determines d f) : T.pull f ≤ U :=
  Test.pull_le (fun r m _ _ a ↦ congrArg r.fn (h (a.mono (b r m))))

@[simp] theorem pull_const (x : Ω) (U : Test P X) :
    T.pull (fun _ ↦ x) ≤ U :=
  pull_le (fun _ _ _ _ _ ↦ rfl)

theorem Agree.retime {g} (hg : Monotone g) (h : (T.retime g).Agree (g d) a b) :
    T.Agree d a b :=
  fun _ l _ _ m ↦ h (hg l) (mem_retime.mpr ⟨_, m, rfl⟩)

theorem Can.retime {g} (hg : Monotone g) (h : T.Can r) :
    (T.retime g).Can (r.retime g) := by
  induction h with
  | determined h => exact .determined (fun _ _ a ↦ h (a.retime hg))
  | givenProbe k m => exact .givenProbe (hg k) (mem_retime.mpr ⟨_, m, rfl⟩)
  | subProbe _ _ i j => exact .subProbe i j

theorem retime_mono {g} (hg : Monotone g) (h : S ≤ T) : S.retime g ≤ T.retime g := by
  intro r m
  obtain ⟨s, n, rfl⟩ := mem_retime.mp m
  exact (h n).retime hg

theorem retime_le_retime (T : Test P Ω) {f g} (l : f ≤ g) :
    T.retime f ≤ T.retime g := by
  intro r m
  obtain ⟨s, n, rfl⟩ := mem_retime.mp m
  have h : s.retime g ∈ T.retime g := mem_retime.mpr ⟨_, n, rfl⟩
  exact (can_of_mem h).lower (r := s.retime g) (l s.depth)

theorem shift_mono (h : S ≤ T) (d) : S.shift d ≤ T.shift d :=
  retime_mono (fun _ _ k ↦ add_le_add_left k d) h

theorem le_shift (T : Test P Ω) (l : 0 ≤ d) : T ≤ T.shift d :=
  (T.retime_id.ge).trans (retime_le_retime T (fun _ ↦ le_add_of_nonneg_right l))

/-! Additive tests -/

variable [AddCommGroup Ω]

theorem Additive.retime (h : T.Additive) {g} (hg : Monotone g) :
    (T.retime g).Additive := by
  unfold Test.Additive
  simpa only [pull_retime, add_retime] using retime_mono hg h

theorem Additive.shift (h : T.Additive) (d) : (T.shift d).Additive :=
  h.retime (fun _ _ l ↦ add_le_add_left l d)

@[simp] theorem additive_zero : (0 : Test P Ω).Additive := by simp [Additive]

theorem Additive.sub (h : T.Additive) {f g : X → Ω} {U : Test P X}
    (hf : T.pull f ≤ U) (hg : T.pull g ≤ U) :
    T.pull (f - g) ≤ U := by
  have l := pull_mono h (fun x ↦ (f x, g x))
  rw [pull_pull, add_pull, pull_pull, pull_pull] at l
  exact l.trans (add_le.mpr ⟨hf, hg⟩)

theorem Additive.neg (h : T.Additive) {f : X → Ω} {U : Test P X}
    (hf : T.pull f ≤ U) : T.pull (-f) ≤ U := by
  rw [← zero_sub f]
  exact h.sub (pull_const 0 _) hf

theorem Additive.plus (h : T.Additive) {f g : X → Ω} {U : Test P X}
    (hf : T.pull f ≤ U) (hg : T.pull g ≤ U) :
    T.pull (f + g) ≤ U := by
  rw [← sub_neg_eq_add]
  exact h.sub hf (h.neg hg)

theorem Additive.pull [AddCommGroup X] (h : T.Additive) (f : X →+ Ω) :
    (T.pull f).Additive := by
  have e : f ∘ (fun x : X × X ↦ x.1 - x.2) = (f ∘ Prod.fst) - (f ∘ Prod.snd) :=
    funext fun x ↦ map_sub f _ _
  rw [Test.Additive, pull_pull, pull_pull, pull_pull, e]
  exact h.sub fst_le snd_le

theorem Additive.add (h : S.Additive) (k : T.Additive) : (S + T).Additive := by
  rw [Test.Additive, add_pull, add_pull, add_pull, add_add_add_comm]
  exact add_le_add h k

theorem additive_sum {s : Finset ι} {T : ι → Test P Ω} (h : ∀ i ∈ s, (T i).Additive) :
    (∑ i ∈ s, T i).Additive :=
  Finset.sum_induction _ Additive (fun _ _ ↦ Additive.add) additive_zero h

@[simp] theorem additive_exact_id :
    (exact d id : Test P Ω).Additive := by
  rw [Additive, exact_pull, exact_pull, exact_pull, exact_le]
  intro a b h
  have u : a.1 = b.1 := h.eq (f := id ∘ Prod.fst) fst_le
  have v : a.2 = b.2 := h.eq (f := id ∘ Prod.snd) snd_le
  exact congrArg₂ (· - ·) u v

theorem additive_exact [AddCommGroup A] (d) (f : Ω →+ A) :
    (exact d f : Test P Ω).Additive :=
  (additive_exact_id (P := P) (d := d)).pull f

@[simp] theorem additive_probe_id {p : P.Label} : (probe d p id).Additive := by
  rw [Additive, probe_pull, probe_pull, probe_pull, probe_le]
  exact Can.subProbe (f := id ∘ Prod.fst) (g := id ∘ Prod.snd)
    (probe_le.mp fst_le) (probe_le.mp snd_le)

theorem additive_probe (d) (p : P.Label) (f : Ω →+ P.Val p) :
    (probe d p f).Additive :=
  (additive_probe_id (d := d) (p := p)).pull f

end Test
end OAI.NumberTheory.RankCircuits.Flow
