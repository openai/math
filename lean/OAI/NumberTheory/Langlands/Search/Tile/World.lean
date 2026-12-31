module

public import OAI.NumberTheory.Langlands.Search.Geo

/-!
# Free jet capacity on a rectangle

After some cells fixed, we need the remaining jet axes to behave as independent
coordinates of rank on the restricted box. Formalize the induction invariant
`Even` (uniform rank against boxes on the remaining axes).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search.Tile

/-- Ambient geometry, common across scales. -/
structure World (g n : ℕ) (L : Type) where
  G : Geo g n L
  c : ℝ

variable {g n : ℕ} {L : Type}

namespace World

structure OK [CompleteLattice L] [Ranked L] (w : World g n L) : Prop where
  valid : w.G.Valid w.c
  c_pos : 0 < w.c
  den_pos : 0 < den L

variable [CompleteLattice L]

def slice (w : World g n L) (l : Lab g n 0) (i : Fin g) (j : Lab g n i.succ)
    (s t : ℝ) : L :=
  w.G.jet l i j t ⊓ w.G.opp l i s

/-- Box on remaining jet axes. -/
structure Deck (g n : ℕ) where
  j : Geo.Sites g n
  lo : Fin g → ℝ
  hi : Fin g → ℝ

structure Deck.OK (d : Deck g n) : Prop where
  lo (i) : d.lo i ∈ Set.Icc 0 1
  hi (i) : d.hi i ∈ Set.Icc 0 1


def tail (g k : ℕ) : Finset (Fin g) := Finset.univ.filter (k ≤ ·.succ.val)

def cover (w : World g n L) (l : Lab g n 0) (k : ℕ) (d : Deck g n) : L :=
  ⨅ i ∈ tail g k, w.slice l i (d.j i) (d.lo i) (d.hi i)

def Deck.volume (d : Deck g n) (k : ℕ) : ℝ :=
  ∏ i ∈ tail g k, max (d.hi i - d.lo i) 0

structure Even [Ranked L] (w : World g n L) (l) (k : ℕ) (X : L) : Prop where
  le : X ≤ w.G.payload w.c l
  rank (d : Deck g n) : d.OK → rk (X ⊓ w.cover l k d) = rk X * d.volume k

def Deck.unit : Deck g n := ⟨fun _ => (0,0), fun _ => 0, fun _ => 1⟩

lemma zero_mem : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
lemma one_mem : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩

lemma Deck.unit_ok : (unit : Deck g n).OK :=
  ⟨fun _ => zero_mem, fun _ => one_mem⟩

@[simp] lemma Deck.unit_volume (k) : (unit : Deck g n).volume k = 1 := by
  simp [volume, unit]

def Deck.put (d : Deck g n) (i : Fin g) (j : Lab g n i.succ) (s t : ℝ) : Deck g n :=
  ⟨Function.update d.j i j, Function.update d.lo i s, Function.update d.hi i t⟩

variable {d : Deck g n} {i : Fin g} {s t : ℝ}


lemma Deck.OK.put (hd : d.OK) (i j) (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    (d.put i j s t).OK := by
  constructor
  · intro k
    by_cases h : k = i
    · subst k
      simpa [Deck.put] using hs
    simpa [Deck.put, h] using hd.lo k
  · intro k
    by_cases h : k = i
    · subst k
      simpa [Deck.put] using ht
    simpa [Deck.put, h] using hd.hi k

lemma tail_one : tail g 1 = Finset.univ := by simp [tail]

lemma tail_eq (i : Fin g) :
    tail g i.succ = insert i (tail g (i.succ.val + 1)) := by
  ext k
  simp [tail, Fin.ext_iff]
  omega

lemma tail_self (i : Fin g) : i ∉ tail g (i.succ.val + 1) := by
  simp [tail]

lemma Deck.put_volume (d : Deck g n) (i j s t) :
    (d.put i j s t).volume i.succ =
      max (t - s) 0 * d.volume (i.succ.val + 1) := by
  unfold volume
  rw [tail_eq, Finset.prod_insert (tail_self i)]
  congr 1
  · simp [Deck.put]
  refine Finset.prod_congr rfl fun k hk => ?_
  have : k ≠ i := ne_of_mem_of_not_mem hk (tail_self i)
  simp [Deck.put, this]


lemma put_cover (w : World g n L) (l) (d : Deck g n) (i : Fin g) (j s t) :
    w.cover l i.succ (d.put i j s t) =
      w.slice l i j s t ⊓ w.cover l (i.succ.val + 1) d := by
  unfold cover
  rw [tail_eq, Finset.iInf_insert]
  congr 1
  · simp [Deck.put]
  refine iInf_congr fun k => iInf_congr fun hk => ?_
  have : k ≠ i := ne_of_mem_of_not_mem hk (tail_self i)
  simp [Deck.put, this]

variable [Ranked L] {w : World g n L} {l : Lab g n 0} {X : L}
  {x x' x'' h : ℝ}

namespace OK
variable (hw : w.OK)
include hw

lemma le_unit (l k) : w.G.payload w.c l ≤ w.cover l k Deck.unit := by
  refine le_iInf₂ fun i _ => ?_
  simp [slice, Deck.unit, hw.valid.opp_zero, hw.valid.jet_one]

lemma rect_le (l) (hR : Geo.RectOK n w.c x x' h) :
    w.G.rect l x x' h ≤ w.G.payload w.c l :=
  hw.valid.rect_mono l hR ⟨le_rfl, hR.left.trans (hR.le.trans hR.right), le_rfl,
    hR.nonneg.trans hR.top, le_rfl⟩ hR.left hR.right hR.top


lemma rect_cover_rank (l) (hR : Geo.RectOK n w.c x x' h) (hd : d.OK) :
    rk (w.G.rect l x x' h ⊓ w.cover l 1 d) =
      den L * ((x' - x) * h) * d.volume 1 := by
  rw [mul_assoc]
  simpa [Geo.box, cover, slice, Deck.volume, tail_one] using
    hw.valid.box_rank l d.j _ _ hR hd.lo hd.hi

lemma rect_rank (l) (hR : Geo.RectOK n w.c x x' h) :
    rk (w.G.rect l x x' h) = den L * ((x' - x) * h) := by
  have he := hw.rect_cover_rank l hR Deck.unit_ok
  rwa [Deck.unit_volume, mul_one,
    inf_eq_left.mpr ((hw.rect_le l hR).trans (hw.le_unit ..))] at he

lemma rect_even (l) (hR : Geo.RectOK n w.c x x' h) :
    w.Even l 1 (w.G.rect l x x' h) :=
  ⟨hw.rect_le l hR, fun _ hd => by rw [hw.rect_rank l hR, hw.rect_cover_rank l hR hd]⟩


lemma rect_split [CutOK L] (l) (hR : Geo.RectOK n w.c x x' h)
    (hR' : Geo.RectOK n w.c x' x'' h) :
    w.G.rect l x x'' h = w.G.rect l x x' h ⊔ w.G.rect l x' x'' h := by
  have hT : Geo.RectOK n w.c x x'' h :=
    ⟨hR.left, hR.le.trans hR'.le, hR'.right, hR.nonneg, hR.top⟩
  symm
  apply eq_of_le_of_rk_ge
  · exact sup_le (hw.valid.rect_mono l hR hT le_rfl hR'.le le_rfl)
      (hw.valid.rect_mono l hR' hT hR.le le_rfl le_rfl)
  · have he := rk_sup_add_rk_inf (w.G.rect l x x' h) (w.G.rect l x' x'' h)
    rw [hw.valid.rect_adjacent l hR hR', rk_bot, add_zero,
      hw.rect_rank l hR, hw.rect_rank l hR'] at he
    rw [he, hw.rect_rank l hT]
    exact le_of_eq (by ring)

lemma jet_slice (l) (i : Fin g) (j) (ht : t ∈ Set.Icc 0 1) :
    w.slice l i j 0 t = w.G.jet l i j t := by
  rw [slice, hw.valid.opp_zero, inf_eq_left]
  exact (hw.valid.jet_mono l i j ht one_mem ht.2).trans_eq (hw.valid.jet_one ..)


lemma opp_slice (l) (i : Fin g) (j) (hs : s ∈ Set.Icc 0 1) :
    w.slice l i j s 1 = w.G.opp l i s := by
  rw [slice, hw.valid.jet_one, inf_eq_right]
  exact (hw.valid.opp_anti l i zero_mem hs hs.1).trans_eq (hw.valid.opp_zero ..)

end OK

namespace Even

lemma cover_slice_rank (h : w.Even l i.succ X)
    (hd : d.OK) (j) (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (he : s ≤ t) :
    rk (X ⊓ w.slice l i j s t ⊓ w.cover l (i.succ.val + 1) d) =
      rk X * (t - s) * d.volume (i.succ.val + 1) := by
  have hf := h.rank _ (hd.put i j hs ht)
  rwa [put_cover, Deck.put_volume, max_eq_left (sub_nonneg.mpr he),
    ← inf_assoc, ← mul_assoc] at hf

lemma slice_rank (h : w.Even l i.succ X) (hw : w.OK)
    (j) (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (he : s ≤ t) :
    rk (X ⊓ w.slice l i j s t) = rk X * (t - s) := by
  have hf := h.cover_slice_rank Deck.unit_ok j hs ht he
  rwa [Deck.unit_volume, mul_one, inf_eq_left.mpr
    (inf_le_of_left_le (h.le.trans (hw.le_unit ..)))] at hf


lemma restrict (h : w.Even l i.succ X) (hw : w.OK)
    (j) (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (he : s ≤ t) :
    w.Even l (i.succ.val + 1) (X ⊓ w.slice l i j s t) := by
  refine ⟨inf_le_of_left_le h.le, fun e he' => ?_⟩
  rw [h.cover_slice_rank he' j hs ht he, h.slice_rank hw j hs ht he]

lemma jet_rank (h : w.Even l i.succ X) (hw : w.OK)
    (j) (ht : t ∈ Set.Icc 0 1) :
    rk (X ⊓ w.G.jet l i j t) = rk X * t := by
  rw [← hw.jet_slice l i j ht, h.slice_rank hw j zero_mem ht ht.1, sub_zero]


lemma slice_split (h : w.Even l i.succ X) (hw : w.OK) (hd : d.OK) (j) {u : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hu : u ∈ Set.Icc 0 1)
    (hst : s ≤ t) (htu : t ≤ u) :
    let R := fun a b => X ⊓ w.slice l i j a b ⊓ w.cover l (i.succ.val + 1) d
    R s u = R s t ⊔ R t u := by
  intro R
  have hm : R s t ⊓ R t u ≤ R t t := by
    unfold R slice
    rw [inf_inf_inf_comm, inf_idem, inf_inf_inf_comm X, inf_idem]
    exact inf_le_inf (inf_le_inf le_rfl (le_inf
      (inf_le_of_left_le inf_le_left) (inf_le_of_right_le inf_le_right))) le_rfl

  symm
  apply eq_of_le_of_rk_ge
  · apply sup_le
    · exact inf_le_inf (inf_le_inf le_rfl
        (inf_le_inf (hw.valid.jet_mono _ _ _ ht hu htu) le_rfl)) le_rfl
    · exact inf_le_inf (inf_le_inf le_rfl
        (inf_le_inf le_rfl (hw.valid.opp_anti _ _ hs ht hst))) le_rfl
  · have hm' := rk_mono hm
    have he := rk_sup_add_rk_inf (R s t) (R t u)
    unfold R at hm' he ⊢
    rw [h.cover_slice_rank hd j ht ht le_rfl] at hm'
    rw [h.cover_slice_rank hd j hs ht hst, h.cover_slice_rank hd j ht hu htu] at he
    rw [h.cover_slice_rank hd j hs hu (hst.trans htu)]
    linarith only [hm', he]

lemma jet_split (h : w.Even l i.succ X) (hw : w.OK)
    (j) (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (he : s ≤ t) :
    X ⊓ w.G.jet l i j t =
      (X ⊓ w.G.jet l i j s) ⊔ (X ⊓ w.slice l i j s t) := by
  have h1 := h.slice_split hw Deck.unit_ok j zero_mem hs ht hs.1 he
  have h2 (Y : L) :
      X ⊓ Y ⊓ w.cover l (i.succ.val + 1) Deck.unit = X ⊓ Y :=
    inf_eq_left.mpr (inf_le_of_left_le (h.le.trans (hw.le_unit ..)))
  simpa only [h2, hw.jet_slice _ _ _ hs, hw.jet_slice _ _ _ ht] using h1


lemma opp_split_cover (h : w.Even l i.succ X) (hw : w.OK) (hd : d.OK)
    (j) (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (he : s ≤ t) :
    let Y := w.cover l (i.succ.val + 1) d
    X ⊓ w.G.opp l i s ⊓ Y =
      (X ⊓ w.slice l i j s t ⊓ Y) ⊔ (X ⊓ w.G.opp l i t ⊓ Y) := by
  simpa only [hw.opp_slice _ _ _ hs, hw.opp_slice _ _ _ ht] using
    h.slice_split hw hd j hs ht one_mem he ht.2

lemma opp_split (h : w.Even l i.succ X) (hw : w.OK)
    (j) (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (he : s ≤ t) :
    X ⊓ w.G.opp l i s =
      (X ⊓ w.slice l i j s t) ⊔ (X ⊓ w.G.opp l i t) := by
  have h2 (Y : L) :
      X ⊓ Y ⊓ w.cover l (i.succ.val + 1) Deck.unit = X ⊓ Y :=
    inf_eq_left.mpr (inf_le_of_left_le (h.le.trans (hw.le_unit ..)))
  simpa only [h2] using h.opp_split_cover hw Deck.unit_ok j hs ht he

end Even
end World
end OAI.NumberTheory.Langlands.Search.Tile
