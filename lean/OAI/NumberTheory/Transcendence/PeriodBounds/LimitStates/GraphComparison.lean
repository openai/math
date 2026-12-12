module

public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Relabel

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates

variable [Digit]

open Filter OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped Alphabet unitInterval

variable {ι : Type*} {B : Batch ι} {X Y Z W : ι → Type}
variable [Arena.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
variable [∀ i, AddCommGroup (W i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, Alphabet (Z i)]
variable [∀ i, Alphabet (W i)]

namespace Obj

/-- Lower (quotient) output of graph comparator. -/
def boxQ (f : ∀ i, X i → Y i) (a : Obj B X) (b : Obj B Y) : Obj B Y :=
  gradeQ (fun _ => Equiv.refl _) (relabel (fun i => mixQuot (f i)) (pack a b))

/-- Upper (kernel) output of graph comparator. -/
def boxK (f : ∀ i, X i → Y i) (a : Obj B X) (b : Obj B Y) : Obj B X :=
  gradeK (fun _ => Equiv.refl _) (relabel (fun i => mixQuot (f i)) (pack a b))

variable {f : ∀ i, X i → Y i}

theorem boxQ_def (f : ∀ i, X i → Y i) (a : Obj B X) (b : Obj B Y) :
    boxQ f a b =
      gradeQ (fun _ => Equiv.refl _) (relabel (fun i => mixQuot (f i)) (pack a b)) := by
  rfl

theorem boxK_def (f : ∀ i, X i → Y i) (a : Obj B X) (b : Obj B Y) :
    boxK f a b =
      gradeK (fun _ => Equiv.refl _) (relabel (fun i => mixQuot (f i)) (pack a b)) := by
  rfl

variable {a a' : Obj B X} {b b' : Obj B Y} {c : Obj B Z}

theorem le_boxQ (hf : B.QuasiAdditive f) :
    b' ≤ boxQ f a b ↔ Map f a b' ∧ b' ≤ b := by
  rw [boxQ, le_gradeQ Tile.refl, map_from_relabel hf.mix, ← map_id_iff]
  exact map_row_iff (f := f) (g := fun _ => id)

theorem boxK_le (hf : B.QuasiAdditive f) :
    boxK f a b ≤ a' ↔ a ≤ a' ∧ Map f a' b := by
  rw [boxK, gradeK_le Tile.refl, map_to_relabel hf.mix]
  simp only [Equiv.refl_symm, Equiv.refl_apply, mixQuot_symm_apply, add_zero,
    map_to_pack, map_neg_iff, map_id_iff']

theorem boxQ_le (hf : B.QuasiAdditive f) (a : Obj B X) (b : Obj B Y) : boxQ f a b ≤ b :=
  ((le_boxQ hf).mp le_rfl).2

theorem le_boxK (hf : B.QuasiAdditive f) (a : Obj B X) (b : Obj B Y) : a ≤ boxK f a b :=
  ((boxK_le hf).mp le_rfl).1

theorem map_boxQ (hf : B.QuasiAdditive f) (a : Obj B X) (b : Obj B Y) :
    Map f a (boxQ f a b) :=
  ((le_boxQ hf).mp le_rfl).1

theorem map_boxK (hf : B.QuasiAdditive f) (a : Obj B X) (b : Obj B Y) :
    Map f (boxK f a b) b :=
  ((boxK_le hf).mp le_rfl).2

theorem map_from_boxQ (hf : B.QuasiAdditive f) {g : ∀ i, Y i → Z i} :
    Map g (boxQ f a b) c ↔ Map (fun i p => g i (f i p)) a c ∧ Map g b c := by
  refine ⟨fun h => ⟨h.comp (map_boxQ hf ..), h.mono_left (boxQ_le hf ..)⟩, ?_⟩
  rintro ⟨h, k⟩
  rw [boxQ, map_gradeQ Tile.refl, map_from_relabel hf.mix]
  exact (h.row k).of_near
    ((k.quasi.map_add (fun i (p : X i × Y i) => f i p.1) (fun _ p => p.2)).symm)

theorem map_to_boxK (hf : B.QuasiAdditive f) {g : ∀ i, Z i → X i} :
    Map g c (boxK f a b) ↔ Map g c a ∧ Map (fun i p => f i (g i p)) c b := by
  rw [boxK, map_gradeK Tile.refl, map_to_relabel hf.mix]
  simp only [Equiv.refl_symm, Equiv.refl_apply, mixQuot_symm_apply, add_zero,
    map_to_pack, map_neg_iff]

theorem defect_from_boxQ (hf : B.QuasiAdditive f) {g : ∀ i, Y i → Z i}
    (hg : B.QuasiAdditive g) (a : Obj B X) (b : Obj B Y) (c : Obj B Z) :
    defect g (boxQ f a b) c = defect (fun i p => g i (f i p.1) + g i p.2) (pack a b) c := by
  rw [boxQ, defect_gradeQ Tile.refl hg]
  simp only [Equiv.refl_apply]
  rw [defect_from_relabel hf.mix (hg.comp .fst)]
  simp only [mixQuot_apply]
  exact defect_near (hg.map_add _ _) _ _

theorem boxQ_neg (hf : B.QuasiAdditive f) (a : Obj B X) (b : Obj B Y) :
    boxQ (fun i p => -f i p) a b = boxQ f a b := by
  apply eq_of_forall_le_iff
  intro z
  rw [le_boxQ hf.neg, le_boxQ hf, map_neg_iff]

theorem boxK_neg (hf : B.QuasiAdditive f) (a : Obj B X) (b : Obj B Y) :
    boxK (fun i p => -f i p) a b = boxK f a b := by
  apply eq_of_forall_ge_iff
  intro z
  rw [boxK_le hf.neg, boxK_le hf, map_neg_iff]

theorem defect_to_boxK (hf : B.QuasiAdditive f) {g : ∀ i, Z i → X i}
    (hg : B.QuasiAdditive g) (a : Obj B X) (b : Obj B Y) (c : Obj B Z) :
    defect g c (boxK f a b) = defect (fun i p => (g i p, f i (g i p))) c (pack a b) := by
  rw [← boxK_neg hf, boxK, defect_gradeK Tile.refl hg, defect_to_relabel hf.neg.mix]
  simp

theorem defect_from_boxQ_le (hf : B.QuasiAdditive f) {g : ∀ i, Y i → Z i}
    (hg : B.QuasiAdditive g) (a : Obj B X) (b : Obj B Y) (c : Obj B Z) :
    defect g (boxQ f a b) c ≤ defect (fun i p => g i (f i p)) a c + defect g b c := by
  rw [defect_from_boxQ hf hg]
  exact defect_row (hg.comp hf) hg ..

theorem defect_to_boxK_le (hf : B.QuasiAdditive f) {g : ∀ i, Z i → X i}
    (hg : B.QuasiAdditive g) (a : Obj B X) (b : Obj B Y) (c : Obj B Z) :
    defect g c (boxK f a b) ≤ defect g c a + defect (fun i p => f i (g i p)) c b := by
  rw [defect_to_boxK hf hg]
  exact defect_col hg (hf.comp hg) ..

theorem defect_via_boxQ (hf : B.QuasiAdditive f) (a : Obj B X) (b : Obj B Y) :
    defect f a b = D b (boxQ f a b) := by
  apply le_antisymm ((map_boxQ hf a b).defect_comp_le .id b)
  simpa only [(map_id_iff'.mpr (le_refl b)).vanishes, add_zero]
    using defect_from_boxQ_le hf Scale.QuasiAdditive.id a b b

theorem defect_via_boxK (hf : B.QuasiAdditive f) (a : Obj B X) (b : Obj B Y) :
    defect f a b = D (boxK f a b) a := by
  apply le_antisymm ((map_boxK hf a b).defect_precomp_le (fun _ p => p) a)
  simpa only [(map_id_iff'.mpr (le_refl a)).vanishes, zero_add]
    using defect_to_boxK_le hf Scale.QuasiAdditive.id a b a

theorem length_boxQ (hf : B.QuasiAdditive f) (a : Obj B X) (b : Obj B Y) :
    length (boxQ f a b) = length b - defect f a b := by
  rw [defect_via_boxQ hf, D_of_le (boxQ_le hf a b), sub_sub_cancel]

theorem length_boxK (hf : B.QuasiAdditive f) (a : Obj B X) (b : Obj B Y) :
    length (boxK f a b) = length a + defect f a b := by
  rw [defect_via_boxK hf, D_of_le (le_boxK hf a b), add_sub_cancel]

theorem Map.boxQ_eq (h : Map f a b) : boxQ f a b = b :=
  le_antisymm (boxQ_le h.quasi ..) ((le_boxQ h.quasi).mpr ⟨h, le_rfl⟩)

theorem Map.boxK_eq (h : Map f a b) : boxK f a b = a :=
  le_antisymm ((boxK_le h.quasi).mpr ⟨le_rfl, h⟩) (le_boxK h.quasi ..)

theorem D_box (hf : B.QuasiAdditive f) (a a' : Obj B X) (b b' : Obj B Y) :
    D (boxQ f a b) (boxQ f a' b') + D (boxK f a b) (boxK f a' b') ≤
      D a a' + D b b' :=
  (D_grade Tile.refl _ _).trans_eq ((D_relabel hf.mix ..).trans (D_pack ..))

theorem D_boxQ (hf : B.QuasiAdditive f) (a a' : Obj B X) (b b' : Obj B Y) :
    D (boxQ f a b) (boxQ f a' b') ≤ D a a' + D b b' :=
  (le_add_of_nonneg_right (D_nonneg ..)).trans (D_box hf ..)

theorem boxQ_mono (hf : B.QuasiAdditive f) (ha : a ≤ a') (hb : b ≤ b') :
    boxQ f a b ≤ boxQ f a' b' :=
  gradeQ_mono Tile.refl (relabel_mono hf.mix (pack_mono ha hb))

theorem boxQ_shift (hf : B.QuasiAdditive f) (a : Obj B X) (b : Obj B Y) (s : ℝ) :
    boxQ f (shift a s) (shift b s) = shift (boxQ f a b) s := by
  rw [boxQ, boxQ, ← shift_pack, relabel_shift hf.mix, gradeQ_shift Tile.refl]

theorem Band.boxQ {l u : ℝ} (ha : Band l u a) (hb : Band l u b) (hf : B.QuasiAdditive f) :
    Band l u (boxQ f a b) :=
  ((ha.pack hb).relabel hf.mix).gradeQ Tile.refl

theorem D_boxK (hf : B.QuasiAdditive f) (a a' : Obj B X) (b b' : Obj B Y) :
    D (boxK f a b) (boxK f a' b') ≤ D a a' + D b b' :=
  (le_add_of_nonneg_left (D_nonneg ..)).trans (D_box hf ..)

theorem boxK_mono (hf : B.QuasiAdditive f) (ha : a ≤ a') (hb : b ≤ b') :
    boxK f a b ≤ boxK f a' b' :=
  gradeK_mono Tile.refl (relabel_mono hf.mix (pack_mono ha hb))

theorem boxK_shift (hf : B.QuasiAdditive f) (a : Obj B X) (b : Obj B Y) (s : ℝ) :
    boxK f (shift a s) (shift b s) = shift (boxK f a b) s := by
  rw [boxK, boxK, ← shift_pack, relabel_shift hf.mix, gradeK_shift Tile.refl]

theorem Band.boxK {l u : ℝ} (ha : Band l u a) (hb : Band l u b) (hf : B.QuasiAdditive f) :
    Band l u (boxK f a b) :=
  ((ha.pack hb).relabel hf.mix).gradeK Tile.refl

theorem boxQ_near (hf : B.QuasiAdditive f) {g : ∀ i, X i → Y i} (h : B.Near f g)
    (a : Obj B X) (b : Obj B Y) :
    boxQ f a b = boxQ g a b := by
  apply eq_of_forall_le_iff
  intro z
  rw [le_boxQ hf, le_boxQ (h.quasi hf), map_near h]

theorem boxQ_inf (hf : B.QuasiAdditive f) (a a' : Obj B X) (b b' : Obj B Y) :
    boxQ f (a ⊓ a') (b ⊓ b') = boxQ f a b ⊓ boxQ f a' b' := by
  rw [boxQ, pack_inf, relabel_inf hf.mix, gradeQ_inf Tile.refl]; rfl

@[simp] theorem boxQ_id (a b : Obj B X) :
    boxQ (fun _ => id) a b = a ⊓ b := by
  apply eq_of_forall_le_iff
  intro z
  rw [le_boxQ (f := fun _ => id) .id, map_id_iff, le_inf_iff]

theorem boxK_near (hf : B.QuasiAdditive f) {g : ∀ i, X i → Y i} (h : B.Near f g)
    (a : Obj B X) (b : Obj B Y) :
    boxK f a b = boxK g a b := by
  apply eq_of_forall_ge_iff
  intro z
  rw [boxK_le hf, boxK_le (h.quasi hf), map_near h]

theorem boxK_sup (hf : B.QuasiAdditive f) (a a' : Obj B X) (b b' : Obj B Y) :
    boxK f (a ⊔ a') (b ⊔ b') = boxK f a b ⊔ boxK f a' b' := by
  rw [boxK, pack_sup, relabel_sup hf.mix, gradeK_sup Tile.refl]; rfl

@[simp] theorem boxK_id (a b : Obj B X) :
    boxK (fun _ => id) a b = a ⊔ b := by
  apply eq_of_forall_ge_iff
  intro z
  rw [boxK_le (f := fun _ => id) .id, map_id_iff, sup_le_iff]

theorem boxQ_restrict (hf : B.QuasiAdditive f) (a : Obj B X) (b b' : Obj B Y) :
    boxQ f a (b ⊓ b') = boxQ f a b ⊓ b' := by
  apply eq_of_forall_le_iff
  intro z
  simp only [le_boxQ hf, le_inf_iff, and_assoc]

theorem boxK_restrict (hf : B.QuasiAdditive f) (a a' : Obj B X) (b : Obj B Y) :
    boxK f (a ⊔ a') b = boxK f a b ⊔ a' := by
  apply eq_of_forall_ge_iff
  intro z
  simp only [boxK_le hf, sup_le_iff]
  tauto

variable {g : ∀ i, Z i → W i} {d : Obj B W}
variable {p : ∀ i, X i → Z i} {q : ∀ i, Y i → W i}

theorem map_boxQ_square (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g)
    (square : B.Near (fun i x => q i (f i x)) (fun i x => g i (p i x)))
    (hp : Map p a c) (hq : Map q b d) :
    Map q (boxQ f a b) (boxQ g c d) :=
  (map_from_boxQ hf).mpr
    ⟨((map_boxQ hg c d).comp hp).of_near square.symm, hq.anti_right (boxQ_le hg ..)⟩

theorem map_boxK_square (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g)
    (square : B.Near (fun i x => q i (f i x)) (fun i x => g i (p i x)))
    (hp : Map p a c) (hq : Map q b d) :
    Map p (boxK f a b) (boxK g c d) :=
  (map_to_boxK hg).mpr
    ⟨hp.mono_left (le_boxK hf ..), (hq.comp (map_boxK hf a b)).of_near square⟩

theorem boxQ_pack (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g)
    (a : Obj B X) (b : Obj B Y) (c : Obj B Z) (d : Obj B W) :
    boxQ (fun i => Prod.map (f i) (g i)) (pack a c) (pack b d) =
      pack (boxQ f a b) (boxQ g c d) := by
  symm
  apply eq_of_length_le
  · exact (le_boxQ (hf.prod hg)).mpr
      ⟨(map_boxQ hf a b).prod (map_boxQ hg c d),
        pack_mono (boxQ_le hf ..) (boxQ_le hg ..)⟩
  · rw [length_boxQ (hf.prod hg), length_pack, defect_pack hf hg,
      length_pack, length_boxQ hf, length_boxQ hg]
    exact le_of_eq (by abel)

theorem boxK_pack (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g)
    (a : Obj B X) (b : Obj B Y) (c : Obj B Z) (d : Obj B W) :
    boxK (fun i => Prod.map (f i) (g i)) (pack a c) (pack b d) =
      pack (boxK f a b) (boxK g c d) := by
  apply eq_of_length_le
  · exact (boxK_le (hf.prod hg)).mpr
      ⟨pack_mono (le_boxK hf ..) (le_boxK hg ..),
        (map_boxK hf a b).prod (map_boxK hg c d)⟩
  · rw [length_boxK (hf.prod hg), length_pack, length_pack, defect_pack hf hg,
      length_boxK hf, length_boxK hg]
    exact le_of_eq (by abel)

end Obj

/-! In the additive case both outputs directly grade in the mixed chart. -/

variable {f : ∀ i, X i → Y i}

omit [Arena.Facts] [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [Digit] in
theorem Tile.mix (hf : ∀ i p r, f i (p + r) = f i p + f i r) :
    Tile (fun i => mixQuot (f i)) := by
  intro i
  have hf0 : f i 0 = 0 := by
    simpa using (hf i 0 0).symm
  exact {
    zero := by simp [hf0]
    add := by simp [hf]; intros; abel
    translate := fun _ _ => rfl }

namespace Obj

theorem boxQ_of_additive (hf : ∀ i p r, f i (p + r) = f i p + f i r)
    (a : Obj B X) (b : Obj B Y) :
    boxQ f a b = gradeQ (fun i => mixQuot (f i)) (pack a b) := by
  apply eq_of_forall_le_iff
  intro z
  rw [le_boxQ (.of_additive hf), le_gradeQ (Tile.mix hf), ← map_id_iff]
  exact (map_row_iff (f := f) (g := fun _ => id)).symm

theorem boxK_of_additive (hf : ∀ i p r, f i (p + r) = f i p + f i r)
    (a : Obj B X) (b : Obj B Y) :
    boxK f a b = gradeK (fun i => mixQuot (f i)) (pack a b) := by
  apply eq_of_forall_ge_iff
  intro z
  rw [boxK_le (.of_additive hf), gradeK_le (Tile.mix hf)]
  simp only [mixQuot_symm_apply, add_zero, map_to_pack, map_id_iff', map_neg_iff]

end Obj

namespace Raw

omit [∀ i, Alphabet (X i)] in
theorem Tie.of_length {x y : Raw B X} (h : D x y = 0) (hle : length y ≤ length x) :
    x.Tie y :=
  ⟨h, by linarith [D_sub x y, D_nonneg y x]⟩

variable {x : Raw B X} {y : Raw B Y} {a : Obj B X} {b : Obj B Y}

/-- For Q output don't need actual additivity or an extra spectator: can
just grade. -/
theorem Shows.boxQ (hx : x.Shows a) (hy : y.Shows b) (hf : B.QuasiAdditive f) :
    (boxQ f x y).Shows (Obj.boxQ f a b) := by
  let c := Obj.boxQ f a b
  refine c.shows.of_tie (hx.live.bounded.boxQ hy.live.bounded f) (Tie.symm ?_)
  apply Tie.of_length
  · apply le_antisymm _ (D_nonneg ..)
    refine (defect_boxQ_out f (fun _ p => p) x y c.rep).trans ?_
    rw [(hx.pack hy).defect_eq c.shows (hf.row .id)]
    exact ((Obj.map_boxQ hf a b).row
      (Obj.map_of_le (Obj.boxQ_le hf a b))).vanishes.le
  · rw [length_boxQ, hy.length_eq, hx.defect_eq hy hf.neg, Obj.defect_neg,
      ← Obj.length_boxQ hf]
    rfl

end Raw
