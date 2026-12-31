module

public import OAI.NumberTheory.Langlands.LatticeModifications.InterpolateRetag
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Family

/-!
# API for deformation of paired strings

We work relative to a subring of "analytic" functions into the frame ring.
This already suffices for the family law of trajectories.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

open MGL

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
  {Z : Type} {t : Z → S.clock.Panel → StringTag p}

local notation "K" => Tilt p (Cp p)
local notation "A" => AinfC p
local notation "R" => FrameC p
local notation "J" => Tags.integralDepth p K
local notation "ι" => algebraMap A R

/-- Analytic tags and controlled variation from the center. -/
structure RegularTags (r : Subring (Z → R)) (t : Z → S.clock.Panel → StringTag p)
    (o : Z) (d : Z → ℝ) : Prop where
  tag (i) : (fun z => ι (t z i).α) ∈ r
  deep : ∃ b > 0, ∀ z, b ≤ d z
  small (z i) : (t o i).α - (t z i).α ∈ J (d z)

/-- Pairs with chosen analytic representatives (no requirement on
the arbitrary choices used to define the paths). -/
structure RegularPairs (r : Subring (Z → R))
    (L : ∀ z, (a.play l (t z)).Pair) : Prop where
  presents (s : Bool) : ∃ X : Z → l.Plate a s, Family r X ∧
    ∀ z, (a.play l (t z)).Presents (X z) ((L z).string s) ∧ toAuto (X z).h = (L z).label

/-- Family through a given pose at `o`, preserving center contact. -/
structure ExtendsPair (r : Subring (Z → R)) (o : Z) (d : Z → ℝ)
    (L₀ : (a.play l (t o)).Pair) (L : ∀ z, (a.play l (t z)).Pair) : Prop
    extends RegularPairs r L where
  center : L o = L₀
  touch (z) : Touch (Fr.ideal p (d z)) L₀ (L z)

/-- Box extension criterion. `dc` are deeper (or equal) depths at the center.
`w` are the requested variable box depths. `e` gives retained contact with the center.
Stretching (or interpolation) means that each scalar of depth `dc i` can be
extended analytically with depth varying at least as `w _ i`.
-/
structure Stretch {n : ℕ} {E : Type} {P : Profile n E}
    (r : Subring (Z → R)) (o : Z) (d : Z → ℝ) (dc : P.BoxIdx → ℝ)
    (w : Z → P.BoxIdx → ℝ) (e : Z → ℝ) : Prop where
  native : Profile.Native (p : ℝ) dc
  native_w (z) : Profile.Native (p : ℝ) (w z)
  deep : ∃ b > 0, ∀ z, b ≤ e z
  cut_d (z) : e z ≤ d z
  cut_w (z i) : e z ≤ w z i
  cut_o (z i) : e z ≤ w o i
  interp (i x) : x ∈ J (dc i) → ∃ f : Z → A, f o = x ∧
    (fun z => ι (f z)) ∈ r ∧ ∀ z, f z ∈ J (w z i)

def CanStretch (r : Subring (Z → R)) (o : Z) (d : Z → ℝ)
    (L : ∀ z, (a.play l (t z)).Pair) : Prop :=
  ∀ (dc : (a.profile false).BoxIdx → ℝ) w e, Stretch r o d dc w e →
  ∀ M₀ : (a.play l (t o)).Pair,
  Tags.String.Box (Fr.ideal p) dc ((L o).string false) (M₀.string false) →
  ∃ M : ∀ z, (a.play l (t z)).Pair,
    ExtendsPair r o e M₀ M ∧
    ∀ z, Tags.String.Box (Fr.ideal p) (w z) ((L z).string false) ((M z).string false)

/-- Deformation through any pose at the center; if ordinary we can extend any
perturbations (individually and simultaneously relative to the baseline). -/
def DeformLaw : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape} {Z : Type}
    {r : Subring (Z → FrameC p)} {t : Z → S.clock.Panel → StringTag p}
    {o : Z} {d : Z → ℝ} {s : Set S.Leg},
  UniformRing r → RegularTags r t o d → a.Concord s →
  (∀ z i, i ∈ s → t z (.inl i) = t o (.inl i)) →
  ∀ L₀ : (a.play l (t o)).Pair,
    ∃ L : ∀ z, (a.play l (t z)).Pair, ExtendsPair r o d L₀ L ∧
      (a.Ordinary → CanStretch r o d L)

/-! Agreement and tag-contact helpers. -/

variable {u v w : S.clock.Panel → StringTag p} {d : ℝ}

/-- Associated through depth. -/
def TagContact (d : ℝ) (u v : S.clock.Panel → StringTag p) : Prop :=
  ∀ i, ∃ c : Aˣ, (u i).α - c.val * (v i).α ∈ J d

lemma TagContact.symm (h : TagContact d u v) : TagContact d v u := by
  intro i
  obtain ⟨c, hc⟩ := h i
  refine ⟨c⁻¹, ?_⟩
  simpa [mul_sub] using neg_mem (Ideal.mul_mem_left _ (c⁻¹).val hc)

lemma TagContact.trans (h : TagContact d u v) (h' : TagContact d v w) :
    TagContact d u w := by
  intro i
  obtain ⟨c, hc⟩ := h i
  obtain ⟨b, hb⟩ := h' i
  refine ⟨c * b, ?_⟩
  simpa [mul_sub, mul_assoc] using add_mem hc (Ideal.mul_mem_left _ c.val hb)

lemma TagContact.mono (h : TagContact d u v) {d' : ℝ} (hle : d' ≤ d) :
    TagContact d' u v := by
  have hJ : J d ≤ J d' := by
    rw [← Tags.comap_depth, ← Tags.comap_depth]
    exact Ideal.comap_mono (Tags.completeDepth_depth.anti hle)
  exact fun i => (h i).imp fun _ hc => hJ hc

lemma TagContact.of_assoc (h : ∀ i, Associated (u i).α (v i).α) : TagContact d u v := by
  intro i
  obtain ⟨c, hc⟩ := (h i).symm
  exact ⟨c, by rw [← hc, mul_comm, sub_self]; exact zero_mem _⟩

lemma RegularTags.contact {r : Subring (Z → R)} {o : Z} {δ : Z → ℝ}
    (h : RegularTags r t o δ) (z : Z) : TagContact (δ z) (t o) (t z) :=
  fun i => ⟨1, by simpa using h.small z i⟩

variable {L : (a.play l u).Pair} {M : (a.play l v).Pair}
  {s : Bool} {X Y : l.Plate a s}

lemma Touch.plate_close {I : Ideal R} (h : Touch I L M)
    (hX : (a.play l u).Presents X (L.string s))
    (hY : (a.play l v).Presents Y (M.string s)) (i) :
    Coset.Close I (X.lat i) (Y.lat i) := by
  unfold Plate.lat
  rw [hX.vertex, hY.vertex]
  exact h.lat s i

lemma Touch.plate_near (h : Touch (Fr.ideal p d) L M) (hd : 0 < d) (tag : TagContact d u v)
    (hX : (a.play l u).Presents X (L.string s))
    (hY : (a.play l v).Presents Y (M.string s)) :
    X.Near Y (fun _ => d) := by
  refine ⟨fun i => ?_, ?_, fun _ => ⟨d, hd, h.plate_close hX hY _⟩⟩
  · rw [hX.z, hY.z, Tag.z_val, Tag.z_val]
    obtain ⟨c, hc⟩ := tag i
    refine ⟨c, ?_⟩
    rw [← Tags.comap_depth, Ideal.mem_comap, map_sub, map_mul, mul_comm] at hc
    exact hc
  · rintro (i|i)
    · exact h.plate_close hX hY _
    · erw [Plate.post, Plate.post, Plate.ap, Plate.ap, hX.aux, hY.aux]
      exact h.aux s i

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
