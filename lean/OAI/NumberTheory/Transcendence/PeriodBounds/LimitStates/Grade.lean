module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Arrows

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

variable [Digit]

open Filter
open scoped Alphabet unitInterval

section

@[expose] section
omit [Digit]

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

namespace Raw

variable {ι : Type*} {B : Batch ι} {X Q K : ι → Type}

variable [Arena.Facts]

@[expose] def gradeQ (e : ∀ i, X i ≃ Q i × K i) (x : Raw B X) : Raw B Q :=
  fun i => Arena.gradeQ (e i) (x i)

@[expose] def gradeK (e : ∀ i, X i ≃ Q i × K i) (x : Raw B X) : Raw B K :=
  fun i => Arena.gradeK (e i) (x i)

theorem length_grade (e : ∀ i, X i ≃ Q i × K i) (x : Raw B X) :
    length (gradeQ e x) + length (gradeK e x) = length x := by
  simp only [length, gradeQ, gradeK, ← Scale.eval_add, Arena.grade_length]

variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]

variable {x y : Raw B X} {e : ∀ i, X i ≃ Q i × K i} {l u : ℝ}

theorem Caps.gradeQ (hx : Caps l u x) (he : Tile e) : Caps l u (gradeQ e x) :=
  hx.mono fun i h => h.gradeQ (he i)

theorem Bounded.gradeQ (hx : x.Bounded) (he : Tile e) : (gradeQ e x).Bounded := by
  obtain ⟨_, _, hx⟩ := hx
  exact ⟨_, _, hx.gradeQ he⟩

theorem Caps.gradeK (hx : Caps l u x) (he : Tile e) : Caps l u (gradeK e x) :=
  hx.mono fun i h => h.gradeK (he i)

theorem Bounded.gradeK (hx : x.Bounded) (he : Tile e) : (gradeK e x).Bounded := by
  obtain ⟨_, _, hx⟩ := hx
  exact ⟨_, _, hx.gradeK he⟩

theorem D_grade (he : Tile e) (hx : x.Bounded) (hy : y.Bounded) :
    D (gradeQ e x) (gradeQ e y) + D (gradeK e x) (gradeK e y) ≤ D x y := by
  simp only [D, defect, ← Scale.eval_add]
  obtain ⟨_, _, hx, hy⟩ := hx.pair hy
  apply B.eval_mono
  filter_upwards [hx, hy] with i hx hy
  have h : Triangular (e i) (e i) id id id :=
    ⟨fun _ => 0, by simp⟩
  exact Arena.defect_grade (he i) h hy.lower hx

omit [Arena.Facts] in
private theorem zero_pair {a b c : Ht B.U} (h : a + b ≤ c)
    (hc : c = 0) (ha : 0 ≤ a) (hb : 0 ≤ b) : a = 0 ∧ b = 0 :=
  ⟨by linarith, by linarith⟩

theorem Tie.grade (h : x.Tie y) (he : Tile e) (hx : x.Bounded) (hy : y.Bounded) :
    (gradeQ e x).Tie (gradeQ e y) ∧ (gradeK e x).Tie (gradeK e y) := by
  have h₁ := zero_pair (D_grade he hx hy) h.le (D_nonneg ..) (D_nonneg ..)
  have h₂ := zero_pair (D_grade he hy hx) h.ge (D_nonneg ..) (D_nonneg ..)
  exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩

theorem Live.grade (hx : x.Live) (he : Tile e) :
    (gradeQ e x).Live ∧ (gradeK e x).Live := by
  have h₁ := hx.tie.grade he hx.bounded hx.bounded
  have hn :
      defect (fun _ a => -a) (gradeQ e x) (gradeQ e x) +
      defect (fun _ a => -a) (gradeK e x) (gradeK e x) ≤
      defect (fun _ a => -a) x x := by
    simp only [defect, ← Scale.eval_add]
    obtain ⟨_, _, hc⟩ := hx.bounded
    apply B.eval_mono
    filter_upwards [hc] with i hi
    have h : Triangular (e i) (e i) Neg.neg Neg.neg Neg.neg :=
      (he i).triangular (he i) (-AddMonoidHom.id _) Neg.neg Neg.neg
        (by simp) (by simp)
    exact Arena.defect_grade (he i) h hi.lower hi
  have h₂ := zero_pair hn hx.self_neg (defect_nonneg ..) (defect_nonneg ..)
  exact ⟨⟨hx.bounded.gradeQ he, h₁.1.le, h₂.1⟩, ⟨hx.bounded.gradeK he, h₁.2.le, h₂.2⟩⟩

theorem Live.gradeQ (hx : x.Live) (he : Tile e) : (gradeQ e x).Live :=
  (hx.grade he).1

theorem Live.gradeK (hx : x.Live) (he : Tile e) : (gradeK e x).Live :=
  (hx.grade he).2

end Raw

variable {ι : Type*} {B : Batch ι} {X Q K : ι → Type}
variable [Arena.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]

namespace Obj

/-- Quotient in a flag. -/
def gradeQ [∀ i, AddCommGroup (Q i)] [∀ i, Alphabet (Q i)]
    [∀ i, AddCommGroup (K i)] [∀ i, Alphabet (K i)]
    (e : ∀ i, X i ≃ Q i × K i) (a : Obj B X) : Obj B Q :=
  (Raw.gradeQ e a.rep).obj

/-- Kernel in a flag. -/
def gradeK [∀ i, AddCommGroup (Q i)] [∀ i, Alphabet (Q i)]
    [∀ i, AddCommGroup (K i)] [∀ i, Alphabet (K i)]
    (e : ∀ i, X i ≃ Q i × K i) (a : Obj B X) : Obj B K :=
  (Raw.gradeK e a.rep).obj

end Obj

variable [∀ i, AddCommGroup (Q i)] [∀ i, Alphabet (Q i)]
variable [∀ i, AddCommGroup (K i)] [∀ i, Alphabet (K i)]
variable {e : ∀ i, X i ≃ Q i × K i}

namespace Raw

theorem Shows.gradeQ {x : Raw B X} {a : Obj B X} (hx : x.Shows a) (he : Tile e) :
    (gradeQ e x).Shows (a.gradeQ e) :=
  (a.live_rep.gradeQ he).shows.congr (hx.live.gradeQ he)
    ((hx.tie a.shows).grade he hx.live.bounded a.live_rep.bounded).1

theorem Shows.gradeK {x : Raw B X} {a : Obj B X} (hx : x.Shows a) (he : Tile e) :
    (gradeK e x).Shows (a.gradeK e) :=
  (a.live_rep.gradeK he).shows.congr (hx.live.gradeK he)
    ((hx.tie a.shows).grade he hx.live.bounded a.live_rep.bounded).2

end Raw

namespace Obj

theorem length_grade (he : Tile e) (a : Obj B X) :
    length (gradeQ e a) + length (gradeK e a) = length a := by
  rw [← (a.shows.gradeQ he).length_eq, ← (a.shows.gradeK he).length_eq,
    ← a.shows.length_eq]
  exact Raw.length_grade ..

theorem D_grade (he : Tile e) (a b : Obj B X) :
    D (gradeQ e a) (gradeQ e b) + D (gradeK e a) (gradeK e b) ≤ D a b := by
  rw [← (a.shows.gradeQ he).D_eq (b.shows.gradeQ he),
    ← (a.shows.gradeK he).D_eq (b.shows.gradeK he), ← a.shows.D_eq b.shows]
  exact Raw.D_grade he a.live_rep.bounded b.live_rep.bounded

theorem D_gradeQ (he : Tile e) (a b : Obj B X) :
    D (gradeQ e a) (gradeQ e b) ≤ D a b :=
  (le_add_of_nonneg_right (D_nonneg ..)).trans (D_grade he a b)

theorem D_gradeK (he : Tile e) (a b : Obj B X) :
    D (gradeK e a) (gradeK e b) ≤ D a b :=
  (le_add_of_nonneg_left (D_nonneg ..)).trans (D_grade he a b)

theorem gradeQ_mono (he : Tile e) {a b : Obj B X} (h : a ≤ b) :
    gradeQ e a ≤ gradeQ e b :=
  le_def.mpr (le_antisymm ((D_gradeQ he a b).trans_eq (le_def.mp h)) (D_nonneg ..))

theorem gradeQ_shift (he : Tile e) (a : Obj B X) (s : ℝ) :
    gradeQ e (shift a s) = shift (gradeQ e a) s :=
  ((a.shows.shift s).gradeQ he).unique ((a.shows.gradeQ he).shift s)
    (funext fun _ => Arena.gradeQ_shift ..)

theorem gradeK_mono (he : Tile e) {a b : Obj B X} (h : a ≤ b) :
    gradeK e a ≤ gradeK e b :=
  le_def.mpr (le_antisymm ((D_gradeK he a b).trans_eq (le_def.mp h)) (D_nonneg ..))

theorem gradeK_shift (he : Tile e) (a : Obj B X) (s : ℝ) :
    gradeK e (shift a s) = shift (gradeK e a) s :=
  ((a.shows.shift s).gradeK he).unique ((a.shows.gradeK he).shift s)
    (funext fun _ => Arena.gradeK_shift ..)

variable (B) in
theorem gradeQ_anchor (he : Tile e) (s : ℝ) :
    gradeQ e (anchor B X s) = anchor B Q s :=
  ((Raw.shows_anchor B X s).gradeQ he).unique (Raw.shows_anchor B Q s)
    (funext fun _ => Arena.gradeQ_anchor ..)

theorem Band.gradeQ {l u : ℝ} {a : Obj B X} (ha : Band l u a) (he : Tile e) :
    Band l u (gradeQ e a) :=
  ⟨ha.ordered, by rw [← gradeQ_anchor B he]; exact gradeQ_mono he ha.lower,
    by rw [← gradeQ_anchor B he]; exact gradeQ_mono he ha.upper⟩

variable (B) in
theorem gradeK_anchor (he : Tile e) (s : ℝ) :
    gradeK e (anchor B X s) = anchor B K s :=
  ((Raw.shows_anchor B X s).gradeK he).unique (Raw.shows_anchor B K s)
    (funext fun _ => Arena.gradeK_anchor ..)

theorem Band.gradeK {l u : ℝ} {a : Obj B X} (ha : Band l u a) (he : Tile e) :
    Band l u (gradeK e a) :=
  ⟨ha.ordered, by rw [← gradeK_anchor B he]; exact gradeK_mono he ha.lower,
    by rw [← gradeK_anchor B he]; exact gradeK_mono he ha.upper⟩

variable {Y R L : ι → Type} {d : ∀ i, Y i ≃ R i × L i}
variable [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (R i)] [∀ i, AddCommGroup (L i)]
variable [∀ i, Alphabet (Y i)] [∀ i, Alphabet (R i)] [∀ i, Alphabet (L i)]

theorem gradeQ_zip (he : Tile e) (hd : Tile d) (a : Obj B X) (b : Obj B Y) :
    gradeQ (fun i => zipChart (e i) (d i)) (pack a b) =
      pack (gradeQ e a) (gradeQ d b) :=
  ((a.shows.pack b.shows).gradeQ (he.zip hd)).unique ((a.shows.gradeQ he).pack (b.shows.gradeQ hd))
    (funext fun _ => Arena.gradeQ_zip ..)

theorem gradeK_zip (he : Tile e) (hd : Tile d) (a : Obj B X) (b : Obj B Y) :
    gradeK (fun i => zipChart (e i) (d i)) (pack a b) =
      pack (gradeK e a) (gradeK d b) :=
  ((a.shows.pack b.shows).gradeK (he.zip hd)).unique ((a.shows.gradeK he).pack (b.shows.gradeK hd))
    (funext fun _ => Arena.gradeK_zip ..)

end Obj

end

namespace Raw

variable {ι : Type*} {B : Batch ι} {X Q K Y : ι → Type}

variable [Arena.Facts]

variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]

variable {e : ∀ i, X i ≃ Q i × K i}

omit [∀ i, AddCommGroup (X i)] in
theorem defect_gradeQ_out (e : ∀ i, X i ≃ Q i × K i) (f : ∀ i, Q i → Y i)
    (x : Raw B X) (y : Raw B Y) :
    defect f (gradeQ e x) y ≤ defect (fun i p => f i (e i p).1) x y :=
  B.eval_mono (Eventually.of_forall fun i => Arena.defect_gradeQ_out (e i) (x i) (y i) (f i))

variable [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]

omit [∀ i, AddCommGroup (Y i)] in
theorem defect_gradeK_in (he : Tile e) (f : ∀ i, Y i → K i)
    (x : Raw B X) (y : Raw B Y) :
    defect f y (gradeK e x) ≤ defect (fun i p => (e i).symm (0, f i p)) y x :=
  B.eval_mono (Eventually.of_forall fun i => Arena.defect_gradeK_in (he i) (y i) (x i) (f i))

end Raw

namespace Tile

variable {ι : Type*} {B : Batch ι} {X Q K : ι → Type}

variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]

variable {e : ∀ i, X i ≃ Q i × K i} (B)

theorem quasi_proj (he : Tile e) : B.QuasiAdditive (fun i p => (e i p).1) :=
  .of_additive (fun i => (he i).add)

theorem quasi_incl (he : Tile e) : B.QuasiAdditive (fun i p => (e i).symm (0, p)) :=
  .addHom (fun i => (he i).incl)

end Tile

namespace Obj

variable {ι : Type*} {B : Batch ι} {X Q K Y : ι → Type}
variable [Arena.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]
variable [∀ i, AddCommGroup (Y i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Q i)] [∀ i, Alphabet (K i)] [∀ i, Alphabet (Y i)]

variable {e : ∀ i, X i ≃ Q i × K i}

theorem map_proj (he : Tile e) (a : Obj B X) :
    Map (fun i p => (e i p).1) a (gradeQ e a) := by
  apply map_of_nonpos (he.quasi_proj B)
  rw [← a.shows.defect_eq (a.shows.gradeQ he) (he.quasi_proj B), ← a.live_rep.D_self]
  obtain ⟨_, _, h⟩ := a.live_rep.bounded
  exact B.eval_mono (h.mono fun i hi => Arena.defect_gradeQ_in (he i) hi)

theorem map_incl (he : Tile e) (a : Obj B X) :
    Map (fun i p => (e i).symm (0, p)) (gradeK e a) a := by
  apply map_of_nonpos (he.quasi_incl B)
  rw [← (a.shows.gradeK he).defect_eq a.shows (he.quasi_incl B), ← a.live_rep.D_self]
  obtain ⟨_, _, h⟩ := a.live_rep.bounded
  exact B.eval_mono (h.mono fun i hi => Arena.defect_gradeK_out (he i) hi)

theorem defect_gradeQ (he : Tile e) {f : ∀ i, Q i → Y i}
    (hf : B.QuasiAdditive f) (a : Obj B X) (b : Obj B Y) :
    defect f (gradeQ e a) b = defect (fun i p => f i (e i p).1) a b := by
  apply le_antisymm _ ((map_proj he a).defect_comp_le hf b)
  rw [← (a.shows.gradeQ he).defect_eq b.shows hf, ← defect_rep]
  exact Raw.defect_gradeQ_out e f a.rep b.rep

theorem defect_gradeK (he : Tile e) {f : ∀ i, Y i → K i}
    (hf : B.QuasiAdditive f) (a : Obj B X) (b : Obj B Y) :
    defect f b (gradeK e a) = defect (fun i p => (e i).symm (0, f i p)) b a := by
  apply le_antisymm _ ((map_incl he a).defect_precomp_le f b)
  rw [← b.shows.defect_eq (a.shows.gradeK he) hf, ← defect_rep]
  exact Raw.defect_gradeK_in he f a.rep b.rep

end Obj

namespace Tile

variable {ι : Type*} {B : Batch ι} {X Q K Y : ι → Type}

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

namespace Obj

variable {ι : Type*} {B : Batch ι} {X Q K Y : ι → Type}
variable [Arena.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]
variable [∀ i, AddCommGroup (Y i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Q i)] [∀ i, Alphabet (K i)] [∀ i, Alphabet (Y i)]

variable {e : ∀ i, X i ≃ Q i × K i} {a : Obj B X} {b : Obj B Y}

theorem map_gradeQ (he : Tile e) {f : ∀ i, Q i → Y i} :
    Map f (gradeQ e a) b ↔ Map (fun i p => f i (e i p).1) a b :=
  ⟨fun h => h.comp (map_proj he a),
    fun h => let hf := he.quasi_of_proj h.quasi; ⟨hf, (defect_gradeQ he hf a b).trans h.vanishes⟩⟩

theorem map_gradeK (he : Tile e) {f : ∀ i, Y i → K i} :
    Map f b (gradeK e a) ↔ Map (fun i p => (e i).symm (0, f i p)) b a :=
  ⟨fun h => (map_incl he a).comp h,
    fun h => let hf := he.quasi_of_incl h.quasi; ⟨hf, (defect_gradeK he hf a b).trans h.vanishes⟩⟩

theorem le_gradeQ (he : Tile e) {q : Obj B Q} :
    q ≤ gradeQ e a ↔ Map (fun i p => (e i p).1) a q :=
  map_id_iff.symm.trans (map_gradeQ he)

theorem gradeK_le (he : Tile e) {k : Obj B K} :
    gradeK e a ≤ k ↔ Map (fun i p => (e i).symm (0, p)) k a :=
  map_id_iff.symm.trans (map_gradeK he)

@[simp] theorem gradeQ_pack (q : Obj B Q) (k : Obj B K) :
    gradeQ (fun _ => Equiv.refl _) (pack q k) = q := by
  apply le_antisymm
  · exact le_of_map_id ((map_proj Tile.refl (pack q k)).comp (map_inl q k))
  · exact (le_gradeQ Tile.refl).mpr (map_fst q k)

@[simp] theorem gradeK_pack (q : Obj B Q) (k : Obj B K) :
    gradeK (fun _ => Equiv.refl _) (pack q k) = k := by
  apply le_antisymm
  · exact (gradeK_le Tile.refl).mpr (map_inr q k)
  · exact le_of_map_id ((map_snd q k).comp (map_incl Tile.refl (pack q k)))

variable {R L : ι → Type} {d : ∀ i, Y i ≃ R i × L i}
variable [∀ i, AddCommGroup (R i)] [∀ i, AddCommGroup (L i)]
variable [∀ i, Alphabet (R i)] [∀ i, Alphabet (L i)]

variable {f : ∀ i, X i → Y i}

theorem Map.gradeQ (hf : Map f a b) (he : Tile e) (hd : Tile d) {g : ∀ i, Q i → R i}
    (h : B.Near (fun i p => (d i (f i p)).1) (fun i p => g i (e i p).1)) :
    Map g (gradeQ e a) (gradeQ d b) :=
  (map_gradeQ he).mpr (((map_proj hd b).comp hf).of_near h)

theorem Map.gradeK (hf : Map f a b) (he : Tile e) (hd : Tile d) {g : ∀ i, K i → L i}
    (h : B.Near (fun i p => f i ((e i).symm (0, p))) (fun i p => (d i).symm (0, g i p))) :
    Map g (gradeK e a) (gradeK d b) :=
  (map_gradeK hd).mpr ((hf.comp (map_incl he a)).of_near h)
