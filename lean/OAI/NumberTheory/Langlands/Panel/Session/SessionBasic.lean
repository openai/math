module

public import OAI.NumberTheory.Langlands.SessionMove
public import OAI.NumberTheory.Langlands.EvalBasic
public import OAI.NumberTheory.Langlands.Split.SplitLength
import OAI.NumberTheory.Langlands.PagesProd

/-!
# Session bookkeeping

Helpers for clean layouts, compatibility, lengths and amplitude bounds.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace OAI.NumberTheory.Langlands.Panel.Session

variable {τ : Type} {U : UFrame τ} {Ω : τ → Type} {S : Session U Ω}
  {ι κ μ : τ → Type} {L L' L'' : S.Layouts ι} {M : S.Layouts κ} {N : S.Layouts μ}
  {f : ∀ i, ι i → κ i} {g : ∀ i, κ i → μ i}
  {Y : ∀ i, S.C i} {R : ∀ i, RelA (S.X i) (Y i)}

/-! ## Defects and lengths -/

theorem Clean.bound (h : S.Clean L) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ i in U.f, (L i).defect (len _) ≤ ε :=
  (show Tendsto _ _ _ from h).eventually (ge_mem_nhds hp)

theorem Clean.of_bound
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, (L i).defect (len _) ≤ ε) :
    S.Clean L :=
  tendsto_order.2 ⟨fun _ hx => .of_forall fun i => hx.trans_le ((L i).defect_nonneg _),
    fun _ hx =>
      (h _ (half_pos hx)).mono fun _ hi => lt_of_le_of_lt hi (half_lt_self hx)⟩

theorem Clean.of_rate {ε : τ → ℝ} (he : Tendsto ε U.f (𝓝 0))
    (h : ∀ᶠ i in U.f, (L i).defect (len _) ≤ ε i) :
    S.Clean L :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (.of_forall fun i => (L i).defect_nonneg _) h

theorem clean_split (S : Session U Ω) (t : ∀ i, Split (S.X i) (ι i)) :
    S.Clean fun i => (t i).layout :=
  Clean.of_bound fun _ hp => .of_forall fun i => by rw [Layout.defect_layout]; exact hp.le

theorem Clean.fine (h : S.Clean L) {η : ℝ} (hp : 0 < η) (he : η ≤ 1) :
    ∀ᶠ i in U.f, (L i).Fine η := by
  filter_upwards [h.bound (pow_pos hp 4), S.size] with i hi hs
  exact ⟨hp, he, hs, hi⟩

theorem Clean.map (h : S.Clean L) (f : ∀ i, ι i → κ i) :
    S.Clean fun i => (L i).map (f i) :=
  h

theorem Clean.post (h : S.Clean L) (hr : S.Good R) (hy : S.Suitable Y) :
    (S.focus Y hy).Clean fun i => (L i).post (R i) :=
  Clean.of_rate (by simpa only [add_zero] using Filter.Tendsto.add h hr)
    (.of_forall fun i => (L i).defect_post _ _)

variable (S)

/-- Limiting root length. -/
def mass : ℝ := rk (⊤ : S.cuts.lat)

theorem mass_nonneg : 0 ≤ S.mass := rk_nonneg _

theorem tendsto_len : Tendsto (fun i => len _ (S.X i)) U.f (𝓝 S.mass) := by
  have h := S.cuts.lim.tendsto_rk ⊤
  rw [show S.cuts.lim ⊤ = ⊤ by simp] at h
  refine h.congr fun i => ?_
  change 1 * rk (⊤ : Sb ((S.P i).J (S.X i))) = _
  simp [(S.P i).len_J]

theorem mass_le : S.mass ≤ 16 :=
  le_of_tendsto S.tendsto_len S.size

theorem mass_eq {r} (h : Tendsto (fun i => len _ (S.X i)) U.f (𝓝 r)) :
    S.mass = r :=
  tendsto_nhds_unique S.tendsto_len h

variable {S}

theorem Clean.tendsto_obj (h : S.Clean L) :
    Tendsto (fun i => len _ (L i).obj) U.f (𝓝 S.mass) := by
  apply S.tendsto_len.congr_dist
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => dist_nonneg)
    (fun i => by rw [dist_comm, Real.dist_eq]; exact (L i).pack.variation_le_defect _)

theorem Clean.blocks [∀ i, Fintype (ι i)] (h : S.Clean L) :
    Tendsto (fun i => ∑ j, len _ ((L i).split.block j).obj) U.f (𝓝 S.mass) :=
  h.tendsto_obj.congr fun i => (L i).split.len_eq _

theorem Good.mass (h : S.Good R) (hy : S.Suitable Y) :
    (S.focus Y hy).mass = S.mass := by
  apply (S.focus Y hy).mass_eq
  apply S.tendsto_len.congr_dist
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => dist_nonneg)
    (fun i => by rw [Real.dist_eq]; exact (R i).variation_le_defect _)

/-! ## Alignment -/

theorem Aligns.refl : S.Aligns L L :=
  fun _ hp => .of_forall fun _ => .refl hp.le

theorem Aligns.of_rate {ε : τ → ℝ} (he : Tendsto ε U.f (𝓝 0))
    (h : ∀ᶠ i in U.f, (L i).Aligns (len _) (L' i) (ε i)) :
    S.Aligns L L' := by
  intro _ hp
  filter_upwards [h, he.eventually (ge_mem_nhds hp)] with i hi he
  exact hi.mono he

theorem Aligns.of_eventuallyEq (h : ∀ᶠ i in U.f, L i = L' i) : S.Aligns L L' := by
  intro _ hp
  filter_upwards [h] with i hi
  rw [hi]
  exact .refl hp.le

theorem Aligns.symm (h : S.Aligns L L') : S.Aligns L' L :=
  fun _ hp => (h _ hp).mono fun _ hi => hi.symm

theorem Aligns.trans (h : S.Aligns L L') (h' : S.Aligns L' L'') :
    S.Aligns L L'' := by
  intro ε hp
  filter_upwards [h _ (half_pos hp), h' _ (half_pos hp)] with i hi hi'
  simpa using hi.trans hi'

theorem Aligns.map (h : S.Aligns L L') (f : ∀ i, ι i → κ i) :
    S.Aligns (fun i => (L i).map (f i)) (fun i => (L' i).map (f i)) :=
  fun _ hp => (h _ hp).mono fun _ hi => hi.map _

theorem Aligns.post (h : S.Aligns L L') (R : ∀ i, RelA (S.X i) (Y i)) (hy : S.Suitable Y) :
    (S.focus Y hy).Aligns (fun i => (L i).post (R i)) (fun i => (L' i).post (R i)) :=
  fun _ hp => (h _ hp).mono fun _ hi => hi.post _

theorem Aligns.clean (h : S.Aligns L L') (hL : S.Clean L) : S.Clean L' := by
  apply Clean.of_bound
  intro ε hp
  filter_upwards [hL.bound (half_pos hp), h (ε / 6) (by positivity)] with i h₁ h₂
  exact h₂.symm.defect_le.trans (by linarith)

theorem Aligns.clean_iff (h : S.Aligns L L') : S.Clean L ↔ S.Clean L' :=
  ⟨h.clean, h.symm.clean⟩

@[simp] theorem refines_id : S.Refines L L' (fun _ => id) ↔ S.Aligns L L' := .rfl

theorem Aligns.refines (h : S.Aligns L L') : S.Refines L L' (fun _ => id) := h

theorem Refines.aligns (h : S.Refines L M f) :
    S.Aligns (fun i => (L i).map (f i)) M := h

theorem Refines.refl : S.Refines L L (fun _ => id) :=
  Aligns.refl.refines

theorem refines_map (L : S.Layouts ι) (f : ∀ i, ι i → κ i) :
    S.Refines L (fun i => (L i).map (f i)) f :=
  Aligns.refl

theorem Refines.of_rate {ε : τ → ℝ} (he : Tendsto ε U.f (𝓝 0))
    (h : ∀ᶠ i in U.f, (L i).Refines (len _) (M i) (f i) (ε i)) :
    S.Refines L M f :=
  Aligns.of_rate he h

theorem Refines.trans (h : S.Refines L M f) (h' : S.Refines M N g) :
    S.Refines L N (fun i => g i ∘ f i) :=
  (h.aligns.map g).trans h'.aligns

theorem Refines.map (h : S.Refines L M f) (g : ∀ i, κ i → μ i) :
    S.Refines L (fun i => (M i).map (g i)) (fun i => g i ∘ f i) :=
  h.trans (refines_map M g)

theorem Refines.post (h : S.Refines L M f) (R : ∀ i, RelA (S.X i) (Y i)) (hy : S.Suitable Y) :
    (S.focus Y hy).Refines (fun i => (L i).post (R i)) (fun i => (M i).post (R i)) f :=
  h.aligns.post R hy

theorem Refines.clean_iff (h : S.Refines L M f) : S.Clean L ↔ S.Clean M :=
  h.aligns.clean_iff

theorem Refines.clean (h : S.Refines L M f) (hL : S.Clean L) : S.Clean M :=
  h.clean_iff.mp hL

/-- Trivial layouts. -/
def triv (S : Session U Ω) : S.Layouts (fun _ => Unit) :=
  fun i => Layout.triv (S.X i)

theorem clean_triv (S : Session U Ω) : S.Clean S.triv :=
  S.clean_split _

theorem Clean.refines_triv (h : S.Clean L) : S.Refines L S.triv (fun _ _ => ()) :=
  fun _ hp => (h.bound hp).mono fun i => (L i).refines_triv

/-! ## Amplitude bounds -/

variable {x : ∀ i, ι i → BookPoint (Ω i)} {z : ∀ i, BookPoint (Ω i)}

theorem Calm.comp (h : S.Calm x) (f : ∀ i, κ i → ι i) :
    S.Calm (fun i => x i ∘ f i) := by
  obtain ⟨A, h⟩ := h
  exact ⟨A, h.mono fun _ hi => hi.comp _⟩

theorem Calm.mild (h : S.Calm x) (j : ∀ i, ι i) :
    S.Mild (fun i => x i (j i)) := by
  obtain ⟨A, h⟩ := h
  exact ⟨A, h.mono fun _ hi => hi.2 _⟩

theorem Mild.calm (h : S.Mild z) :
    S.Calm (fun i (_ : ι i) => z i) := by
  obtain ⟨A, h⟩ := h
  exact ⟨A, h.mono fun i hi => (S.P i).calm_const hi⟩

theorem Calm.of_amp {A : ℝ} (h : ∀ᶠ i in U.f, ∀ j, (S.P i).amp (x i j) ≤ A) :
    S.Calm x :=
  ⟨max 0 A, h.mono fun _ hi => ⟨le_max_left .., fun j => (hi j).trans (le_max_right ..)⟩⟩

theorem Calm.of_energy {A : ℝ}
    (h : ∀ᶠ i in U.f, ∀ j, (S.P i).rate * (x i j).energy ≤ A) :
    S.Calm x :=
  Calm.of_amp (A := √A) (h.mono fun _ hi j => Real.sqrt_le_sqrt (hi j))

theorem Mild.of_energy {A : ℝ}
    (h : ∀ᶠ i in U.f, (S.P i).rate * (z i).energy ≤ A) :
    S.Mild z :=
  ⟨√A, h.mono fun _ hi => Real.sqrt_le_sqrt hi⟩

theorem Calm.mono {y : ∀ i, ι i → BookPoint (Ω i)} (h : S.Calm x)
    (hy : ∀ᶠ i in U.f, ∀ j, (y i j).energy ≤ (x i j).energy) :
    S.Calm y := by
  obtain ⟨A, h⟩ := h
  apply Calm.of_amp (A := A)
  filter_upwards [h, hy] with i hi hy j
  exact ((S.P i).amp_mono (hy j)).trans (hi.2 j)

theorem Mild.mono {w : ∀ i, BookPoint (Ω i)} (h : S.Mild z)
    (hw : ∀ᶠ i in U.f, (w i).energy ≤ (z i).energy) :
    S.Mild w := by
  obtain ⟨A, h⟩ := h
  refine ⟨A, ?_⟩
  filter_upwards [h, hw] with i hi hw
  exact ((S.P i).amp_mono hw).trans hi

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

theorem mild_zero (S : Session U Ω) : S.Mild (fun _ => 0) :=
  ⟨0, .of_forall fun _ => by simp⟩

theorem calm_zero (S : Session U Ω) : S.Calm (fun i (_ : ι i) => 0) :=
  S.mild_zero.calm

theorem Calm.comap (h : S.Calm x) (e : ∀ i, ι i → Equiv.Perm (Ω i)) :
    S.Calm (fun i j => (x i j).comap (e i j)) :=
  h.mono (.of_forall fun _ _ => (BookPoint.energy_comap ..).le)

theorem Mild.comap (h : S.Mild z) (e : ∀ i, Equiv.Perm (Ω i)) :
    S.Mild (fun i => (z i).comap (e i)) :=
  h.mono (.of_forall fun _ => (BookPoint.energy_comap ..).le)

theorem Calm.scale (h : S.Calm x) {t : ℝ} (ht : 0 ≤ t) :
    S.Calm (fun i j => (x i j).scale t) := by
  obtain ⟨A, h⟩ := h
  exact ⟨_, h.mono fun _ hi => hi.scale ht⟩

theorem Mild.scale (h : S.Mild z) {t : ℝ} (ht : 0 ≤ t) :
    S.Mild (fun i => (z i).scale t) :=
  (h.calm.scale ht).mild fun _ => ()

end OAI.NumberTheory.Langlands.Panel.Session
