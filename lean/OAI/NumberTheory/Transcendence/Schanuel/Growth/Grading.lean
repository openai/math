module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Morphisms

/-!
# Kernel and quotient gradings of limit states
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter
open scoped Alphabet unitInterval

section

@[expose] section

variable {ι : Type*} {X Q K : ι → Type}

variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]

/-- Family of good charts. -/
def Tile (e : ∀ i, X i ≃ Q i × K i) : Prop := ∀ i, GoodChart (e i)

namespace Tile

theorem refl : Tile (fun i => Equiv.refl (Q i × K i)) := fun _ => GoodChart.refl

theorem diff : Tile (fun i => diffChart (X i)) := fun _ => GoodChart.diff

variable {Y R L : ι → Type}
variable [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (R i)] [∀ i, AddCommGroup (L i)]

theorem zip {e : ∀ i, X i ≃ Q i × K i} {d : ∀ i, Y i ≃ R i × L i}
    (he : Tile e) (hd : Tile d) : Tile (fun i => zipChart (e i) (d i)) :=
  fun i => (he i).zip (hd i)

end Tile
end

namespace StateFamily

variable {ι : Type*} {B : ScaledFamily ι} {X Q K : ι → Type}

variable [StateSpace.Facts]

@[expose] def gradeQuotient (e : ∀ i, X i ≃ Q i × K i) (x : StateFamily B X) : StateFamily B Q :=
  fun i => StateSpace.gradeQuotient (e i) (x i)

@[expose] def gradeKernel (e : ∀ i, X i ≃ Q i × K i) (x : StateFamily B X) : StateFamily B K :=
  fun i => StateSpace.gradeKernel (e i) (x i)

theorem length_grade (e : ∀ i, X i ≃ Q i × K i) (x : StateFamily B X) :
    length (gradeQuotient e x) + length (gradeKernel e x) = length x := by
  simp only [length, gradeQuotient, gradeKernel, ← Scale.eval_add, StateSpace.grade_length]

variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]

variable {x y : StateFamily B X} {e : ∀ i, X i ≃ Q i × K i} {l u : ℝ}

theorem Caps.gradeQuotient (hx : Caps l u x) (he : Tile e) : Caps l u (gradeQuotient e x) :=
  hx.mono fun i h => h.gradeQuotient (he i)

theorem Bounded.gradeQuotient (hx : x.Bounded) (he : Tile e) : (gradeQuotient e x).Bounded := by
  obtain ⟨_, _, hx⟩ := hx
  exact ⟨_, _, hx.gradeQuotient he⟩

theorem Caps.gradeKernel (hx : Caps l u x) (he : Tile e) : Caps l u (gradeKernel e x) :=
  hx.mono fun i h => h.gradeKernel (he i)

theorem Bounded.gradeKernel (hx : x.Bounded) (he : Tile e) : (gradeKernel e x).Bounded := by
  obtain ⟨_, _, hx⟩ := hx
  exact ⟨_, _, hx.gradeKernel he⟩

theorem D_grade (he : Tile e) (hx : x.Bounded) (hy : y.Bounded) :
    D (gradeQuotient e x) (gradeQuotient e y) + D (gradeKernel e x) (gradeKernel e y) ≤ D x y := by
  simp only [D, defect, ← Scale.eval_add]
  obtain ⟨_, _, hx, hy⟩ := hx.pair hy
  apply B.eval_mono
  filter_upwards [hx, hy] with i hx hy
  have h : Triangular (e i) (e i) id id id :=
    ⟨fun _ => 0, by simp⟩
  exact StateSpace.defect_grade (he i) h hy.lower hx

omit [StateSpace.Facts] in
private theorem zero_pair {a b c : RealGerm B.U} (h : a + b ≤ c)
    (hc : c = 0) (ha : 0 ≤ a) (hb : 0 ≤ b) : a = 0 ∧ b = 0 :=
  ⟨by linarith, by linarith⟩

theorem Equivalent.grade (h : x.Equivalent y) (he : Tile e) (hx : x.Bounded) (hy : y.Bounded) :
    (gradeQuotient e x).Equivalent (gradeQuotient e y) ∧ (gradeKernel e x).Equivalent (gradeKernel e y) := by
  have h₁ := zero_pair (D_grade he hx hy) h.le (D_nonneg ..) (D_nonneg ..)
  have h₂ := zero_pair (D_grade he hy hx) h.ge (D_nonneg ..) (D_nonneg ..)
  exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩

theorem Admissible.grade (hx : x.Admissible) (he : Tile e) :
    (gradeQuotient e x).Admissible ∧ (gradeKernel e x).Admissible := by
  have h₁ := hx.equivalent.grade he hx.bounded hx.bounded
  have hn :
      defect (fun _ a => -a) (gradeQuotient e x) (gradeQuotient e x) +
      defect (fun _ a => -a) (gradeKernel e x) (gradeKernel e x) ≤
      defect (fun _ a => -a) x x := by
    simp only [defect, ← Scale.eval_add]
    obtain ⟨_, _, hc⟩ := hx.bounded
    apply B.eval_mono
    filter_upwards [hc] with i hi
    have h : Triangular (e i) (e i) Neg.neg Neg.neg Neg.neg :=
      (he i).triangular (he i) (-AddMonoidHom.id _) Neg.neg Neg.neg
        (by simp) (by simp)
    exact StateSpace.defect_grade (he i) h hi.lower hi
  have h₂ := zero_pair hn hx.self_neg (defect_nonneg ..) (defect_nonneg ..)
  exact ⟨⟨hx.bounded.gradeQuotient he, h₁.1.le, h₂.1⟩, ⟨hx.bounded.gradeKernel he, h₁.2.le, h₂.2⟩⟩

theorem Admissible.gradeQuotient (hx : x.Admissible) (he : Tile e) : (gradeQuotient e x).Admissible :=
  (hx.grade he).1

theorem Admissible.gradeKernel (hx : x.Admissible) (he : Tile e) : (gradeKernel e x).Admissible :=
  (hx.grade he).2

end StateFamily

variable {ι : Type*} {B : ScaledFamily ι} {X Q K : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

namespace LimitState

/-- Quotient in a flag. -/
def gradeQuotient [∀ i, AddCommGroup (Q i)] [∀ i, Alphabet (Q i)]
    [∀ i, AddCommGroup (K i)] [∀ i, Alphabet (K i)]
    (e : ∀ i, X i ≃ Q i × K i) (a : LimitState B X) : LimitState B Q :=
  (StateFamily.gradeQuotient e a.rep).obj

/-- Kernel in a flag. -/
def gradeKernel [∀ i, AddCommGroup (Q i)] [∀ i, Alphabet (Q i)]
    [∀ i, AddCommGroup (K i)] [∀ i, Alphabet (K i)]
    (e : ∀ i, X i ≃ Q i × K i) (a : LimitState B X) : LimitState B K :=
  (StateFamily.gradeKernel e a.rep).obj

end LimitState

variable [∀ i, AddCommGroup (Q i)] [∀ i, Alphabet (Q i)]
variable [∀ i, AddCommGroup (K i)] [∀ i, Alphabet (K i)]
variable {e : ∀ i, X i ≃ Q i × K i}

namespace StateFamily

theorem Represents.gradeQuotient {x : StateFamily B X} {a : LimitState B X} (hx : x.Represents a) (he : Tile e) :
    (gradeQuotient e x).Represents (a.gradeQuotient e) :=
  (a.live_rep.gradeQuotient he).represents.congr (hx.live.gradeQuotient he)
    ((hx.equivalent a.represents).grade he hx.live.bounded a.live_rep.bounded).1

theorem Represents.gradeKernel {x : StateFamily B X} {a : LimitState B X} (hx : x.Represents a) (he : Tile e) :
    (gradeKernel e x).Represents (a.gradeKernel e) :=
  (a.live_rep.gradeKernel he).represents.congr (hx.live.gradeKernel he)
    ((hx.equivalent a.represents).grade he hx.live.bounded a.live_rep.bounded).2

end StateFamily

namespace LimitState

theorem length_grade (he : Tile e) (a : LimitState B X) :
    length (gradeQuotient e a) + length (gradeKernel e a) = length a := by
  rw [← (a.represents.gradeQuotient he).length_eq, ← (a.represents.gradeKernel he).length_eq,
    ← a.represents.length_eq]
  exact StateFamily.length_grade ..

theorem D_grade (he : Tile e) (a b : LimitState B X) :
    D (gradeQuotient e a) (gradeQuotient e b) + D (gradeKernel e a) (gradeKernel e b) ≤ D a b := by
  rw [← (a.represents.gradeQuotient he).D_eq (b.represents.gradeQuotient he),
    ← (a.represents.gradeKernel he).D_eq (b.represents.gradeKernel he), ← a.represents.D_eq b.represents]
  exact StateFamily.D_grade he a.live_rep.bounded b.live_rep.bounded

theorem D_gradeQuotient (he : Tile e) (a b : LimitState B X) :
    D (gradeQuotient e a) (gradeQuotient e b) ≤ D a b :=
  (le_add_of_nonneg_right (D_nonneg ..)).trans (D_grade he a b)

theorem D_gradeKernel (he : Tile e) (a b : LimitState B X) :
    D (gradeKernel e a) (gradeKernel e b) ≤ D a b :=
  (le_add_of_nonneg_left (D_nonneg ..)).trans (D_grade he a b)

theorem gradeQuotient_mono (he : Tile e) {a b : LimitState B X} (h : a ≤ b) :
    gradeQuotient e a ≤ gradeQuotient e b :=
  le_def.mpr (le_antisymm ((D_gradeQuotient he a b).trans_eq (le_def.mp h)) (D_nonneg ..))

theorem gradeQuotient_shift (he : Tile e) (a : LimitState B X) (s : ℝ) :
    gradeQuotient e (shift a s) = shift (gradeQuotient e a) s :=
  ((a.represents.shift s).gradeQuotient he).unique ((a.represents.gradeQuotient he).shift s)
    (funext fun _ => StateSpace.gradeQuotient_shift ..)

theorem gradeKernel_mono (he : Tile e) {a b : LimitState B X} (h : a ≤ b) :
    gradeKernel e a ≤ gradeKernel e b :=
  le_def.mpr (le_antisymm ((D_gradeKernel he a b).trans_eq (le_def.mp h)) (D_nonneg ..))

theorem gradeKernel_shift (he : Tile e) (a : LimitState B X) (s : ℝ) :
    gradeKernel e (shift a s) = shift (gradeKernel e a) s :=
  ((a.represents.shift s).gradeKernel he).unique ((a.represents.gradeKernel he).shift s)
    (funext fun _ => StateSpace.gradeKernel_shift ..)

variable (B) in
theorem gradeQuotient_anchor (he : Tile e) (s : ℝ) :
    gradeQuotient e (anchor B X s) = anchor B Q s :=
  ((StateFamily.represents_anchor B X s).gradeQuotient he).unique (StateFamily.represents_anchor B Q s)
    (funext fun _ => StateSpace.gradeQuotient_anchor ..)

theorem Band.gradeQuotient {l u : ℝ} {a : LimitState B X} (ha : Band l u a) (he : Tile e) :
    Band l u (gradeQuotient e a) :=
  ⟨ha.ordered, by rw [← gradeQuotient_anchor B he]; exact gradeQuotient_mono he ha.lower,
    by rw [← gradeQuotient_anchor B he]; exact gradeQuotient_mono he ha.upper⟩

variable (B) in
theorem gradeKernel_anchor (he : Tile e) (s : ℝ) :
    gradeKernel e (anchor B X s) = anchor B K s :=
  ((StateFamily.represents_anchor B X s).gradeKernel he).unique (StateFamily.represents_anchor B K s)
    (funext fun _ => StateSpace.gradeKernel_anchor ..)

theorem Band.gradeKernel {l u : ℝ} {a : LimitState B X} (ha : Band l u a) (he : Tile e) :
    Band l u (gradeKernel e a) :=
  ⟨ha.ordered, by rw [← gradeKernel_anchor B he]; exact gradeKernel_mono he ha.lower,
    by rw [← gradeKernel_anchor B he]; exact gradeKernel_mono he ha.upper⟩

variable {Y R L : ι → Type} {d : ∀ i, Y i ≃ R i × L i}
variable [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (R i)] [∀ i, AddCommGroup (L i)]
variable [∀ i, Alphabet (Y i)] [∀ i, Alphabet (R i)] [∀ i, Alphabet (L i)]

theorem gradeQuotient_zip (he : Tile e) (hd : Tile d) (a : LimitState B X) (b : LimitState B Y) :
    gradeQuotient (fun i => zipChart (e i) (d i)) (pack a b) =
      pack (gradeQuotient e a) (gradeQuotient d b) :=
  ((a.represents.pack b.represents).gradeQuotient (he.zip hd)).unique ((a.represents.gradeQuotient he).pack (b.represents.gradeQuotient hd))
    (funext fun _ => StateSpace.gradeQuotient_zip ..)

theorem gradeKernel_zip (he : Tile e) (hd : Tile d) (a : LimitState B X) (b : LimitState B Y) :
    gradeKernel (fun i => zipChart (e i) (d i)) (pack a b) =
      pack (gradeKernel e a) (gradeKernel d b) :=
  ((a.represents.pack b.represents).gradeKernel (he.zip hd)).unique ((a.represents.gradeKernel he).pack (b.represents.gradeKernel hd))
    (funext fun _ => StateSpace.gradeKernel_zip ..)

end LimitState

end

/-! ## Universal properties

Quotient and kernel are characterized by mapping out and
mapping in, respectively. In fact the corresponding defects are unchanged.
-/

namespace StateFamily

variable {ι : Type*} {B : ScaledFamily ι} {X Q K Y : ι → Type}

variable [StateSpace.Facts]

variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]

variable {e : ∀ i, X i ≃ Q i × K i}

omit [∀ i, AddCommGroup (X i)] in
theorem defect_gradeQuotient_out (e : ∀ i, X i ≃ Q i × K i) (f : ∀ i, Q i → Y i)
    (x : StateFamily B X) (y : StateFamily B Y) :
    defect f (gradeQuotient e x) y ≤ defect (fun i p => f i (e i p).1) x y :=
  B.eval_mono (Eventually.of_forall fun i => StateSpace.defect_gradeQuotient_out (e i) (x i) (y i) (f i))

variable [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]

omit [∀ i, AddCommGroup (Y i)] in
theorem defect_gradeKernel_in (he : Tile e) (f : ∀ i, Y i → K i)
    (x : StateFamily B X) (y : StateFamily B Y) :
    defect f y (gradeKernel e x) ≤ defect (fun i p => (e i).symm (0, f i p)) y x :=
  B.eval_mono (Eventually.of_forall fun i => StateSpace.defect_gradeKernel_in (he i) (y i) (x i) (f i))

end StateFamily

namespace Tile

variable {ι : Type*} {B : ScaledFamily ι} {X Q K : ι → Type}

variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]

variable {e : ∀ i, X i ≃ Q i × K i} (B)

theorem quasi_proj (he : Tile e) : B.QuasiAdditive (fun i p => (e i p).1) :=
  .of_additive (fun i => (he i).add)

theorem quasi_incl (he : Tile e) : B.QuasiAdditive (fun i p => (e i).symm (0, p)) :=
  .addHom (fun i => (he i).incl)

end Tile

namespace LimitState

variable {ι : Type*} {B : ScaledFamily ι} {X Q K Y : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]
variable [∀ i, AddCommGroup (Y i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Q i)] [∀ i, Alphabet (K i)] [∀ i, Alphabet (Y i)]

variable {e : ∀ i, X i ≃ Q i × K i}

theorem map_proj (he : Tile e) (a : LimitState B X) :
    Map (fun i p => (e i p).1) a (gradeQuotient e a) := by
  apply map_of_nonpos (he.quasi_proj B)
  rw [← a.represents.defect_eq (a.represents.gradeQuotient he) (he.quasi_proj B), ← a.live_rep.D_self]
  obtain ⟨_, _, h⟩ := a.live_rep.bounded
  exact B.eval_mono (h.mono fun i hi => StateSpace.defect_gradeQuotient_in (he i) hi)

theorem map_incl (he : Tile e) (a : LimitState B X) :
    Map (fun i p => (e i).symm (0, p)) (gradeKernel e a) a := by
  apply map_of_nonpos (he.quasi_incl B)
  rw [← (a.represents.gradeKernel he).defect_eq a.represents (he.quasi_incl B), ← a.live_rep.D_self]
  obtain ⟨_, _, h⟩ := a.live_rep.bounded
  exact B.eval_mono (h.mono fun i hi => StateSpace.defect_gradeKernel_out (he i) hi)

theorem defect_gradeQuotient (he : Tile e) {f : ∀ i, Q i → Y i}
    (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    defect f (gradeQuotient e a) b = defect (fun i p => f i (e i p).1) a b := by
  apply le_antisymm _ ((map_proj he a).defect_comp_le hf b)
  rw [← (a.represents.gradeQuotient he).defect_eq b.represents hf, ← defect_rep]
  exact StateFamily.defect_gradeQuotient_out e f a.rep b.rep

theorem defect_gradeKernel (he : Tile e) {f : ∀ i, Y i → K i}
    (hf : B.QuasiAdditive f) (a : LimitState B X) (b : LimitState B Y) :
    defect f b (gradeKernel e a) = defect (fun i p => (e i).symm (0, f i p)) b a := by
  apply le_antisymm _ ((map_incl he a).defect_precomp_le f b)
  rw [← b.represents.defect_eq (a.represents.gradeKernel he) hf, ← defect_rep]
  exact StateFamily.defect_gradeKernel_in he f a.rep b.rep

end LimitState

namespace Tile

variable {ι : Type*} {B : ScaledFamily ι} {X Q K Y : ι → Type}

variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]
variable [∀ i, AddCommGroup (Y i)]

variable {e : ∀ i, X i ≃ Q i × K i}

theorem quasi_of_proj (he : Tile e) {f : ∀ i, Q i → Y i}
    (h : B.QuasiAdditive (fun i p => f i (e i p).1)) : B.QuasiAdditive f := by
  have := h.map_add
    (fun i (p : Q i × Q i) => (e i).symm (p.1, 0))
    (fun i p => (e i).symm (p.2, 0))
  simpa only [Scale.QuasiAdditive, show ∀ i x y, (e i (x+y)).1 = (e i x).1 + (e i y).1 from
      fun i => (he i).add, Equiv.apply_symm_apply] using this

theorem quasi_of_incl (he : Tile e) {f : ∀ i, Y i → K i}
    (h : B.QuasiAdditive (fun i p => (e i).symm (0, f i p))) : B.QuasiAdditive f := by
  apply (he.quasi_incl B).near_of_map (k := fun i x => (e i x).2)
    (.of_forall fun _ _ => by simp)
  apply Scale.Near.congr_right h
  intro i p
  exact (map_add (he i).incl ..).symm

end Tile

namespace LimitState

variable {ι : Type*} {B : ScaledFamily ι} {X Q K Y : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]
variable [∀ i, AddCommGroup (Y i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Q i)] [∀ i, Alphabet (K i)] [∀ i, Alphabet (Y i)]

variable {e : ∀ i, X i ≃ Q i × K i} {a : LimitState B X} {b : LimitState B Y}

theorem map_gradeQuotient (he : Tile e) {f : ∀ i, Q i → Y i} :
    Map f (gradeQuotient e a) b ↔ Map (fun i p => f i (e i p).1) a b :=
  ⟨fun h => h.comp (map_proj he a),
    fun h => let hf := he.quasi_of_proj h.quasi; ⟨hf, (defect_gradeQuotient he hf a b).trans h.vanishes⟩⟩

theorem map_gradeKernel (he : Tile e) {f : ∀ i, Y i → K i} :
    Map f b (gradeKernel e a) ↔ Map (fun i p => (e i).symm (0, f i p)) b a :=
  ⟨fun h => (map_incl he a).comp h,
    fun h => let hf := he.quasi_of_incl h.quasi; ⟨hf, (defect_gradeKernel he hf a b).trans h.vanishes⟩⟩

theorem le_gradeQuotient (he : Tile e) {q : LimitState B Q} :
    q ≤ gradeQuotient e a ↔ Map (fun i p => (e i p).1) a q :=
  map_id_iff.symm.trans (map_gradeQuotient he)

theorem gradeKernel_le (he : Tile e) {k : LimitState B K} :
    gradeKernel e a ≤ k ↔ Map (fun i p => (e i).symm (0, p)) k a :=
  map_id_iff.symm.trans (map_gradeKernel he)

@[simp] theorem gradeQuotient_pack (q : LimitState B Q) (k : LimitState B K) :
    gradeQuotient (fun _ => Equiv.refl _) (pack q k) = q := by
  apply le_antisymm
  · exact le_of_map_id ((map_proj Tile.refl (pack q k)).comp (map_inl q k))
  · exact (le_gradeQuotient Tile.refl).mpr (map_fst q k)

@[simp] theorem gradeKernel_pack (q : LimitState B Q) (k : LimitState B K) :
    gradeKernel (fun _ => Equiv.refl _) (pack q k) = k := by
  apply le_antisymm
  · exact (gradeKernel_le Tile.refl).mpr (map_inr q k)
  · exact le_of_map_id ((map_snd q k).comp (map_incl Tile.refl (pack q k)))

variable {R L : ι → Type} {d : ∀ i, Y i ≃ R i × L i}
variable [∀ i, AddCommGroup (R i)] [∀ i, AddCommGroup (L i)]
variable [∀ i, Alphabet (R i)] [∀ i, Alphabet (L i)]

variable {f : ∀ i, X i → Y i}

theorem Map.gradeQuotient (hf : Map f a b) (he : Tile e) (hd : Tile d) {g : ∀ i, Q i → R i}
    (h : B.Near (fun i p => (d i (f i p)).1) (fun i p => g i (e i p).1)) :
    Map g (gradeQuotient e a) (gradeQuotient d b) :=
  (map_gradeQuotient he).mpr (((map_proj hd b).comp hf).of_near h)

theorem Map.gradeKernel (hf : Map f a b) (he : Tile e) (hd : Tile d) {g : ∀ i, K i → L i}
    (h : B.Near (fun i p => f i ((e i).symm (0, p))) (fun i p => (d i).symm (0, g i p))) :
    Map g (gradeKernel e a) (gradeKernel d b) :=
  (map_gradeKernel hd).mpr ((hf.comp (map_incl he a)).of_near h)
