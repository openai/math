module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.PushPull

/-!
# Adjunction and projection formulas for limit states
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Filter Circuit
open scoped Alphabet unitInterval

namespace LimitState

variable {ι : Type*} {B : ScaledFamily ι} {X Y Z W : ι → Type}
variable [StateSpace.Facts]
variable [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]
variable [∀ i, AddCommGroup (W i)]
variable [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] [∀ i, Alphabet (Z i)]
variable [∀ i, Alphabet (W i)]

variable {a a' : LimitState B X} {b b' : LimitState B Y}
variable {l u : ℝ} {f : ∀ i, X i → Y i}

theorem le_forward_iff (hf : B.QuasiAdditive f) (hb : b ≤ anchor B Y u) :
    b ≤ forward f u a ↔ Map f a b := by
  rw [le_forward hf, and_iff_left hb]

theorem back_le_iff (hf : B.QuasiAdditive f) (ha : anchor B X l ≤ a) :
    back f l b ≤ a ↔ Map f a b := by
  rw [back_le hf, and_iff_right ha]

theorem back_forward_gc (hf : B.QuasiAdditive f) (ha : anchor B X l ≤ a)
    (hb : b ≤ anchor B Y u) :
    back f l b ≤ a ↔ b ≤ forward f u a := by
  rw [back_le_iff hf ha, le_forward_iff hf hb]

theorem back_forward_le (hf : B.QuasiAdditive f) (ha : anchor B X l ≤ a) (u : ℝ) :
    back f l (forward f u a) ≤ a :=
  (map_forward hf ..).back_le ha

theorem le_forward_back (hf : B.QuasiAdditive f) (hb : b ≤ anchor B Y u) (l : ℝ) :
    b ≤ forward f u (back f l b) :=
  (map_back hf ..).le_forward hb

theorem graphQuotient_via_forward (hf : B.QuasiAdditive f) (a : LimitState B X) (hb : b ≤ anchor B Y u) :
    graphQuotient f a b = forward f u a ⊓ b := by
  rw [forward_def, ← graphQuotient_restrict hf, inf_eq_right.mpr hb]

theorem graphKernel_via_back (hf : B.QuasiAdditive f) (ha : anchor B X l ≤ a) (b : LimitState B Y) :
    graphKernel f a b = back f l b ⊔ a := by
  rw [back_def, ← graphKernel_restrict hf, sup_eq_right.mpr ha]

theorem defect_via_forward (hf : B.QuasiAdditive f) (a : LimitState B X) (hb : b ≤ anchor B Y u) :
    defect f a b = D b (forward f u a) := by
  rw [defect_via_graphQuotient hf, graphQuotient_via_forward hf a hb, D_inf_right_of_le le_rfl]

theorem defect_via_back (hf : B.QuasiAdditive f) (ha : anchor B X l ≤ a) (b : LimitState B Y) :
    defect f a b = D (back f l b) a := by
  rw [defect_via_graphKernel hf, graphKernel_via_back hf ha, D_sup_left_of_le le_rfl]

theorem length_forward (hf : B.QuasiAdditive f) (u : ℝ) (a : LimitState B X) :
    length (forward f u a) = length (anchor B Y u) - defect f a (anchor B Y u) := by
  rw [forward_def, length_graphQuotient hf]

theorem length_back (hf : B.QuasiAdditive f) (l : ℝ) (b : LimitState B Y) :
    length (back f l b) = length (anchor B X l) + defect f (anchor B X l) b := by
  rw [back_def, length_graphKernel hf]

theorem defect_from_forward (hf : B.QuasiAdditive f) {g : ∀ i, Y i → Z i} (hg : B.QuasiAdditive g)
    (a : LimitState B X) {c : LimitState B Z} (hc : c ≤ anchor B Z u) :
    defect g (forward f u a) c = defect (fun i p => g i (f i p)) a c := by
  apply le_antisymm _ ((map_forward hf ..).defect_comp_le hg _)
  rw [forward_def]
  refine (defect_from_graphQuotient_le hf hg ..).trans ?_
  rw [(map_of_bounds hg le_rfl hc).vanishes, add_zero]

theorem defect_to_back (hf : B.QuasiAdditive f) {g : ∀ i, Z i → X i} (hg : B.QuasiAdditive g)
    {c : LimitState B Z} (hc : anchor B Z l ≤ c) (b : LimitState B Y) :
    defect g c (back f l b) = defect (fun i p => f i (g i p)) c b := by
  apply le_antisymm _ ((map_back hf ..).defect_precomp_le g _)
  rw [back_def]
  refine (defect_to_graphKernel_le hf hg ..).trans ?_
  rw [(map_of_bounds hg hc le_rfl).vanishes, zero_add]

theorem forward_comp (hf : B.QuasiAdditive f) {g : ∀ i, Y i → Z i} (hg : B.QuasiAdditive g)
    (u : ℝ) (a : LimitState B X) :
    forward (fun i p => g i (f i p)) u a = forward g u (forward f u a) := by
  apply eq_of_forall_le_iff
  intro c
  rw [le_forward (hg.comp hf), le_forward hg, map_from_forward hf]
  exact ⟨fun h => ⟨⟨h.1, map_of_bounds hg le_rfl h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

theorem back_comp (hf : B.QuasiAdditive f) {g : ∀ i, Y i → Z i} (hg : B.QuasiAdditive g)
    (l : ℝ) (c : LimitState B Z) :
    back (fun i p => g i (f i p)) l c = back f l (back g l c) := by
  apply eq_of_forall_ge_iff
  intro a
  rw [back_le (hg.comp hf), back_le hf, map_to_back hg]
  exact ⟨fun h => ⟨h.1, map_of_bounds hf h.1 le_rfl, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

theorem forward_id (u : ℝ) (a : LimitState B X) :
    forward (fun _ => id) u a = a ⊓ anchor B X u := by
  rw [forward_def, graphQuotient_id]

theorem back_id (l : ℝ) (a : LimitState B X) :
    back (fun _ => id) l a = a ⊔ anchor B X l := by
  rw [back_def, graphKernel_id, sup_comm]

theorem forward_near (hf : B.QuasiAdditive f) {g : ∀ i, X i → Y i} (h : B.Near f g)
    (u : ℝ) (a : LimitState B X) : forward f u a = forward g u a := by
  rw [forward_def, forward_def, graphQuotient_near hf h]

theorem forward_neg (hf : B.QuasiAdditive f) (u : ℝ) (a : LimitState B X) :
    forward (fun i p => -f i p) u a = forward f u a := by
  rw [forward_def, forward_def, graphQuotient_neg hf]

theorem forward_shift (hf : B.QuasiAdditive f) (u : ℝ) (a : LimitState B X) (s : ℝ) :
    forward f (u+s) (shift a s) = shift (forward f u a) s := by
  rw [forward_def, forward_def, ← shift_anchor, graphQuotient_shift hf]

theorem forward_inf (hf : B.QuasiAdditive f) (u : ℝ) (a a' : LimitState B X) :
    forward f u (a ⊓ a') = forward f u a ⊓ forward f u a' := by
  rw [forward_def, forward_def, forward_def, ← graphQuotient_inf hf, inf_idem]

theorem back_near (hf : B.QuasiAdditive f) {g : ∀ i, X i → Y i} (h : B.Near f g)
    (l : ℝ) (b : LimitState B Y) : back f l b = back g l b := by
  rw [back_def, back_def, graphKernel_near hf h]

theorem back_neg (hf : B.QuasiAdditive f) (l : ℝ) (b : LimitState B Y) :
    back (fun i p => -f i p) l b = back f l b := by
  rw [back_def, back_def, graphKernel_neg hf]

theorem back_shift (hf : B.QuasiAdditive f) (l : ℝ) (b : LimitState B Y) (s : ℝ) :
    back f (l+s) (shift b s) = shift (back f l b) s := by
  rw [back_def, back_def, ← shift_anchor, graphKernel_shift hf]

theorem back_sup (hf : B.QuasiAdditive f) (l : ℝ) (b b' : LimitState B Y) :
    back f l (b ⊔ b') = back f l b ⊔ back f l b' := by
  rw [back_def, back_def, back_def, ← graphKernel_sup hf, sup_idem]

theorem forward_anchor (hf : B.QuasiAdditive f) (u : ℝ) :
    forward f u (anchor B X u) = anchor B Y u := by
  rw [forward_def, (map_anchor hf u).graphQuotient_eq]

theorem forward_of_thin (hf : B.Thin f) (u : ℝ) (a : LimitState B X) :
    forward f u a = anchor B Y u := by
  rw [forward_def, (map_thin hf ..).graphQuotient_eq]

theorem forward_cap (hf : B.QuasiAdditive f) (u : ℝ) (a : LimitState B X) :
    forward f u (a ⊓ anchor B X u) = forward f u a := by
  rw [forward_inf hf, forward_anchor hf, inf_eq_left.mpr (forward_le hf ..)]

theorem forward_restrict (hf : B.QuasiAdditive f) {u' : ℝ} (h : u ≤ u') (a : LimitState B X) :
    forward f u a = forward f u' a ⊓ anchor B Y u := by
  rw [forward_def, graphQuotient_via_forward hf a (anchor_mono h)]

theorem forward_pack (hf : B.QuasiAdditive f) {g : ∀ i, Z i → W i} (hg : B.QuasiAdditive g)
    (u : ℝ) (a : LimitState B X) (c : LimitState B Z) :
    forward (fun i => Prod.map (f i) (g i)) u (pack a c) =
      pack (forward f u a) (forward g u c) := by
  rw [forward_def, forward_def, forward_def, ← pack_anchor, graphQuotient_pack hf hg]

theorem back_anchor (hf : B.QuasiAdditive f) (l : ℝ) :
    back f l (anchor B Y l) = anchor B X l := by
  rw [back_def, (map_anchor hf l).graphKernel_eq]

theorem back_of_thin (hf : B.Thin f) (l : ℝ) (b : LimitState B Y) :
    back f l b = anchor B X l := by
  rw [back_def, (map_thin hf ..).graphKernel_eq]

theorem back_cap (hf : B.QuasiAdditive f) (l : ℝ) (b : LimitState B Y) :
    back f l (b ⊔ anchor B Y l) = back f l b := by
  rw [back_sup hf, back_anchor hf, sup_eq_left.mpr (le_back hf ..)]

theorem back_restrict (hf : B.QuasiAdditive f) {l' : ℝ} (h : l' ≤ l) (b : LimitState B Y) :
    back f l b = back f l' b ⊔ anchor B X l := by
  rw [back_def, graphKernel_via_back hf (anchor_mono h) b]

theorem back_pack (hf : B.QuasiAdditive f) {g : ∀ i, Z i → W i} (hg : B.QuasiAdditive g)
    (l : ℝ) (b : LimitState B Y) (c : LimitState B W) :
    back (fun i => Prod.map (f i) (g i)) l (pack b c) =
      pack (back f l b) (back g l c) := by
  rw [back_def, back_def, back_def, ← pack_anchor, graphKernel_pack hf hg]

section Square

variable {g : ∀ i, Z i → W i} {p : ∀ i, X i → Z i} {q : ∀ i, Y i → W i}
variable {c : LimitState B Z} {d : LimitState B W}

theorem map_forward_square (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g)
    (square : B.Near (fun i x => q i (f i x)) (fun i x => g i (p i x)))
    (hp : Map p a c) (hq : B.QuasiAdditive q) (u : ℝ) :
    Map q (forward f u a) (forward g u c) := by
  rw [forward_def, forward_def]
  exact map_graphQuotient_square hf hg square hp (map_anchor hq u)

theorem map_back_square (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g)
    (square : B.Near (fun i x => q i (f i x)) (fun i x => g i (p i x)))
    (hp : B.QuasiAdditive p) (hq : Map q b d) (l : ℝ) :
    Map p (back f l b) (back g l d) := by
  rw [back_def, back_def]
  exact map_graphKernel_square hf hg square (map_anchor hp l) hq

end Square

/-! Projection formulae. -/

theorem forward_graphKernel (hf : B.QuasiAdditive f) (a : LimitState B X) (hb : b ≤ anchor B Y u) :
    forward f u (graphKernel f a b) = forward f u a ⊔ b := by
  have ha := le_graphKernel hf a b
  have hu := forward_mono hf ha u
  symm
  apply eq_of_length_le (sup_le hu ((map_graphKernel hf a b).le_forward hb))
  have hd := D_forward hf u (graphKernel f a b) a
  rw [D_of_le hu, ← defect_via_graphKernel hf, defect_via_forward hf a hb] at hd
  rw [sup_comm, length_sup]
  linarith only [hd]

theorem back_graphQuotient (hf : B.QuasiAdditive f) (ha : anchor B X l ≤ a) (b : LimitState B Y) :
    back f l (graphQuotient f a b) = back f l b ⊓ a := by
  have hb := graphQuotient_le hf a b
  have hl := back_mono hf hb l
  apply eq_of_length_le (le_inf hl ((map_graphQuotient hf a b).back_le ha))
  have hd := D_back hf l b (graphQuotient f a b)
  rw [D_of_le hl, ← defect_via_graphQuotient hf, defect_via_back hf ha b] at hd
  rw [length_inf]
  linarith only [hd]

theorem forward_back (hf : B.QuasiAdditive f) (l : ℝ) (hb : b ≤ anchor B Y u) :
    forward f u (back f l b) = forward f u (anchor B X l) ⊔ b := by
  rw [back_def, forward_graphKernel hf _ hb]

theorem back_forward (hf : B.QuasiAdditive f) (u : ℝ) (ha : anchor B X l ≤ a) :
    back f l (forward f u a) = back f l (anchor B Y u) ⊓ a := by
  rw [forward_def, back_graphQuotient hf ha]

theorem forward_projection (hf : B.QuasiAdditive f)
    (ha : anchor B X l ≤ a) (hb : b ≤ anchor B Y u) :
    forward f u (a ⊔ back f l b) = forward f u a ⊔ b := by
  rw [sup_comm a, ← graphKernel_via_back hf ha, forward_graphKernel hf a hb]

theorem back_projection (hf : B.QuasiAdditive f)
    (ha : anchor B X l ≤ a) (hb : b ≤ anchor B Y u) :
    back f l (b ⊓ forward f u a) = back f l b ⊓ a := by
  rw [inf_comm b, ← graphQuotient_via_forward hf _ hb, back_graphQuotient hf ha]

section Iso

variable {e : ∀ i, X i ≃ Y i}

theorem forward_equiv (he : B.QuasiAdditiveEquiv e) (u : ℝ) (a : LimitState B X) :
    forward (fun i p => e i p) u a = relabel e a ⊓ anchor B Y u := by
  apply eq_of_forall_le_iff
  intro b
  rw [le_forward he.quasi, le_inf_iff, le_relabel he]

theorem forward_eq_relabel (he : B.QuasiAdditiveEquiv e) (ha : a ≤ anchor B X u) :
    forward (fun i p => e i p) u a = relabel e a := by
  rw [forward_equiv he]
  exact inf_eq_left.mpr ((relabel_mono he ha).trans_eq (relabel_anchor he _))

theorem back_equiv (he : B.QuasiAdditiveEquiv e) (l : ℝ) (b : LimitState B Y) :
    back (fun i p => e i p) l b =
      relabel (fun i => (e i).symm) b ⊔ anchor B X l := by
  apply eq_of_forall_ge_iff
  intro a
  rw [back_le he.quasi, sup_le_iff, relabel_le he.symm, and_comm]; rfl

theorem back_eq_relabel (he : B.QuasiAdditiveEquiv e) (hb : anchor B Y l ≤ b) :
    back (fun i p => e i p) l b = relabel (fun i => (e i).symm) b := by
  rw [back_equiv he]
  exact sup_eq_left.mpr ((relabel_anchor he.symm l).symm.le.trans (relabel_mono he.symm hb))

end Iso

section Grade

variable {e : ∀ i, X i ≃ Y i × Z i}

theorem forward_proj (he : Tile e) (u : ℝ) (a : LimitState B X) :
    forward (fun i p => (e i p).1) u a = gradeQuotient e a ⊓ anchor B Y u := by
  apply eq_of_forall_le_iff
  intro b
  rw [le_forward (he.quasi_proj B), le_inf_iff, le_gradeQuotient he]

theorem forward_proj_of_le (he : Tile e) (ha : a ≤ anchor B X u) :
    forward (fun i p => (e i p).1) u a = gradeQuotient e a := by
  rw [forward_proj he]
  exact inf_eq_left.mpr ((gradeQuotient_mono he ha).trans_eq (gradeQuotient_anchor B he _))

theorem back_incl (he : Tile e) (l : ℝ) (a : LimitState B X) :
    back (fun i p => (e i).symm (0, p)) l a = gradeKernel e a ⊔ anchor B Z l := by
  apply eq_of_forall_ge_iff
  intro c
  rw [back_le (he.quasi_incl B), sup_le_iff, gradeKernel_le he, and_comm]

theorem back_incl_of_le (he : Tile e) (ha : anchor B X l ≤ a) :
    back (fun i p => (e i).symm (0, p)) l a = gradeKernel e a := by
  rw [back_incl he]
  exact sup_eq_left.mpr ((gradeKernel_anchor B he _).symm.le.trans (gradeKernel_mono he ha))

end Grade

section Product

variable {c : LimitState B (fun i => X i × Y i)}

theorem le_pack :
    c ≤ pack a b ↔ Map (fun _ x => (x, 0)) a c ∧ Map (fun _ y => (0, y)) b c :=
  map_id_iff'.symm.trans (map_from_pack .id)

theorem pack_le :
    pack a b ≤ c ↔ Map (fun _ => Prod.fst) c a ∧ Map (fun _ => Prod.snd) c b :=
  map_id_iff'.symm.trans map_to_pack

variable (Y) in
theorem forward_inl (ha : a ≤ anchor B X u) :
    forward (fun _ x => (x, 0)) u a = pack a (anchor B Y u) := by
  apply le_antisymm
  · exact le_pack.mpr
      ⟨map_forward .inl .., map_of_bounds .inr le_rfl (forward_le .inl ..)⟩
  · apply (map_inl ..).le_forward
    rw [← pack_anchor, pack_le_iff]
    exact ⟨ha, le_rfl⟩

variable (X) in
theorem forward_inr (hb : b ≤ anchor B Y u) :
    forward (fun _ y => (0, y)) u b = pack (anchor B X u) b := by
  apply le_antisymm
  · exact le_pack.mpr
      ⟨map_of_bounds .inl le_rfl (forward_le .inr ..), map_forward .inr ..⟩
  · apply (map_inr ..).le_forward
    rw [← pack_anchor, pack_le_iff]
    exact ⟨le_rfl, hb⟩

variable (Y) in
theorem back_fst (ha : anchor B X l ≤ a) :
    back (fun _ => Prod.fst) l a = pack a (anchor B Y l) := by
  apply le_antisymm
  · apply (map_fst ..).back_le
    rw [← pack_anchor, pack_le_iff]
    exact ⟨ha, le_rfl⟩
  · exact pack_le.mpr
      ⟨map_back .fst .., map_of_bounds .snd (le_back .fst ..) le_rfl⟩

variable (X) in
theorem back_snd (hb : anchor B Y l ≤ b) :
    back (fun _ => Prod.snd) l b = pack (anchor B X l) b := by
  apply le_antisymm
  · apply (map_snd ..).back_le
    rw [← pack_anchor, pack_le_iff]
    exact ⟨le_rfl, hb⟩
  · exact pack_le.mpr
      ⟨map_of_bounds .fst (le_back .snd ..) le_rfl, map_back .snd ..⟩

theorem forward_row {f : ∀ i, X i → Z i} {g : ∀ i, Y i → Z i}
    (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g) (u : ℝ) (a : LimitState B X) (b : LimitState B Y) :
    forward (fun i p => f i p.1 + g i p.2) u (pack a b) =
      forward f u a ⊓ forward g u b := by
  apply eq_of_forall_le_iff
  intro z
  rw [le_forward (hf.row hg), map_row_iff, le_inf_iff, le_forward hf, le_forward hg]
  tauto

theorem back_pair {f : ∀ i, Z i → X i} {g : ∀ i, Z i → Y i}
    (hf : B.QuasiAdditive f) (hg : B.QuasiAdditive g) (l : ℝ) (a : LimitState B X) (b : LimitState B Y) :
    back (fun i z => (f i z, g i z)) l (pack a b) =
      back f l a ⊔ back g l b := by
  apply eq_of_forall_ge_iff
  intro z
  rw [back_le (hf.pair hg), map_to_pack, sup_le_iff, back_le hf, back_le hg]
  dsimp only
  tauto

end Product

end OAI.NumberTheory.Transcendence.Schanuel.Growth.LimitState
