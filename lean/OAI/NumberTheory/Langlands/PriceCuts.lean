module

public import OAI.NumberTheory.Langlands.PriceDefs
public import OAI.NumberTheory.Langlands.TriCat.TriAPI
public import OAI.NumberTheory.Langlands.IsCharge

/-!
# Cut calculus

Elementary manipulation of `Cuts`, i.e. bounded filtrations of t-structures
(without reference to charges). In particular, how different cuts interlace
and how to prove properties by subdividing by cuts.
-/

public section

namespace OAI.NumberTheory.Langlands.Cuts

open CategoryTheory Limits
open scoped ZeroObject

variable {C : TriCat.{0}} (P : Cuts C)
  {A B X Y U V : C} {a b c p q : ℝ}

lemma high_shift (s : C.susp X Y) (h : P.High p X) (le : q ≤ p + 1) : P.High q Y :=
  P.high_mono ((P.high_susp s).mpr h) le

lemma low_shift (s : C.susp X Y) (h : P.Low p Y) (le : p ≤ q + 1) : P.Low q X :=
  (P.low_susp s).mp (P.low_mono h le)

lemma isZero (h : P.High p X) (l : P.Low p X) : IsZero X :=
  (IsZero.iff_id_eq_zero X).mpr (P.orth h l _)

lemma high_ge (h : P.High p X) : P.Ge p X := fun _ le => P.high_mono h le.le

/-! ## Universal properties -/

lemma lift {f : A ⟶ X} {g : X ⟶ B} (t : C.tri f g)
    (l : P.Low p B) (h : P.High p Y) (k : Y ⟶ X) :
    ∃ i : Y ⟶ A, i ≫ f = k :=
  t.lift (P.orth h l _)

lemma lift_ext {f : A ⟶ X} {g : X ⟶ B} (t : C.tri f g)
    (l : P.Low (p + 1) B) (h : P.High p Y) {i i' : Y ⟶ A}
    (eq : i ≫ f = i' ≫ f) : i = i' := by
  obtain ⟨_, s⟩ := C.exists_loop B
  obtain ⟨_, r⟩ := t.rot' s
  exact r.lift_ext (P.orth h ((P.low_susp s).mp l)) eq

lemma desc {f : A ⟶ X} {g : X ⟶ B} (t : C.tri f g)
    (h : P.High p A) (l : P.Low p Y) (k : X ⟶ Y) :
    ∃ i : B ⟶ Y, g ≫ i = k :=
  t.desc (P.orth h l _)

lemma desc_ext {f : A ⟶ X} {g : X ⟶ B} (t : C.tri f g)
    (h : P.High p A) (l : P.Low (p + 1) Y) {i i' : B ⟶ Y}
    (eq : g ≫ i = g ≫ i') : i = i' := by
  obtain ⟨_, s⟩ := C.exists_susp A
  obtain ⟨_, r⟩ := t.rot s
  exact r.desc_ext (P.orth ((P.high_susp s).mpr h) l) eq

lemma high_of_orth (h : ∀ ⦃Y⦄, P.Low p Y → ∀ f : X ⟶ Y, f = 0) : P.High p X := by
  obtain ⟨A, B, a, b, f, g, t⟩ := P.exists_cut p X
  have ib : IsZero B := (IsZero.iff_id_eq_zero B).mpr
    (P.desc_ext t a (P.low_mono b (by linarith)) (by simp [h b g]))
  obtain ⟨e⟩ := t.ext.iso₁ ib
  exact P.high_iso a e

lemma low_of_orth (h : ∀ ⦃Y⦄, P.High p Y → ∀ f : Y ⟶ X, f = 0) : P.Low p X := by
  obtain ⟨A, B, a, b, f, g, t⟩ := P.exists_cut p X
  have ia : IsZero A := (IsZero.iff_id_eq_zero A).mpr
    (P.lift_ext t (P.low_mono b (by linarith)) a (by simp [h a f]))
  obtain ⟨e⟩ := t.ext.iso₂ ia
  exact P.low_iso b e.symm

lemma high_zero (p : ℝ) (h : IsZero X) : P.High p X :=
  P.high_of_orth (fun _ _ f => h.eq_of_src f _)

lemma low_zero (p : ℝ) (h : IsZero X) : P.Low p X :=
  P.low_of_orth (fun _ _ f => h.eq_of_tgt f _)

lemma high_ext (t : C.ext A X B) (h : P.High p A) (k : P.High p B) : P.High p X :=
  P.high_of_orth (fun _ l => t.left (P.orth h l) (P.orth k l))

lemma low_ext (t : C.ext A X B) (h : P.Low p A) (k : P.Low p B) : P.Low p X :=
  P.low_of_orth (fun _ a => t.right (P.orth a h) (P.orth a k))

lemma ge_ext (t : C.ext A X B) (h : P.Ge p A) (k : P.Ge p B) : P.Ge p X :=
  fun _ a => P.high_ext t (h a) (k a)

lemma high_right (t : C.ext A X B) (h : P.High p X)
    (a : P.High q A) (le : p ≤ q + 1) : P.High p B := by
  obtain ⟨_, s⟩ := C.exists_susp A
  exact P.high_ext (t.rot s) h (P.high_shift s a le)

lemma low_left (t : C.ext A X B) (l : P.Low p X)
    (b : P.Low q B) (le : q ≤ p + 1) : P.Low p A := by
  obtain ⟨_, s⟩ := C.exists_loop B
  exact P.low_ext (t.rot' s) (P.low_shift s b le) l

lemma cut_high (h : P.High p X) : P.IsCut p X X 0 :=
  ⟨h, P.low_zero _ (isZero_zero _), (C.id₁ _).ext⟩

lemma cut_low (l : P.Low p X) : P.IsCut p 0 X X :=
  ⟨P.high_zero _ (isZero_zero _), l, (C.id₂ _).ext⟩

namespace IsCut

variable {P}

lemma high (t : P.IsCut p A X B) : P.High p A := t.1
lemma low (t : P.IsCut p A X B) : P.Low p B := t.2.1
lemma ext (t : P.IsCut p A X B) : C.ext A X B := t.2.2

lemma of_iso (t : P.IsCut p A X B) (a : A ≅ U) (e : X ≅ Y) (b : B ≅ V) :
    P.IsCut p U Y V :=
  ⟨P.high_iso t.high a, P.low_iso t.low b, t.ext.of_iso a e b⟩

/-- Splice two cuts through a common difference. -/
lemma bridge (t : P.IsCut p A X B) (s : P.IsCut q U X V) (le : p ≤ q) :
    ∃ W, P.IsCut q U A W ∧ P.IsCut p W V B := by
  obtain ⟨a, b, f, g, t⟩ := t
  obtain ⟨u, v, i, j, s⟩ := s
  obtain ⟨k, rfl⟩ := P.lift t b (P.high_mono u le) i
  obtain ⟨_, _, r⟩ := C.cone k
  have e := r.oct_ext t s
  exact ⟨_, ⟨u, P.low_left e v b (by linarith), r.ext⟩,
    P.high_right r.ext a u (by linarith), b, e⟩

lemma iso (t : P.IsCut p A X B) (s : P.IsCut p U X V) :
    Nonempty (A ≅ U) ∧ Nonempty (B ≅ V) := by
  obtain ⟨_, i, j⟩ := s.bridge t le_rfl
  have h := P.isZero j.high i.low
  exact ⟨i.ext.iso₁ h, j.ext.iso₂ h⟩

lemma upper (t : P.IsCut p A X B) : Nonempty (P.upper p X ≅ A) :=
  ((P.cut p X).iso t).1

lemma lower (t : P.IsCut p A X B) : Nonempty (P.lower p X ≅ B) :=
  ((P.cut p X).iso t).2

lemma high_iff (t : P.IsCut p A X B) : P.High p X ↔ IsZero B := by
  refine ⟨fun h => (isZero_zero _).of_iso (t.iso (P.cut_high h)).2.some, ?_⟩
  exact fun h => P.high_iso t.high (t.ext.iso₁ h).some

lemma low_iff (t : P.IsCut p A X B) : P.Low p X ↔ IsZero A := by
  refine ⟨fun h => (isZero_zero _).of_iso (t.iso (P.cut_low h)).1.some, ?_⟩
  exact fun h => P.low_iso t.low (t.ext.iso₂ h).some.symm

/-! Cuts preserve all bounds. -/

lemma high_of_high (t : P.IsCut p A X B) (h : P.High a X) :
    P.High a A ∧ P.High a B := by
  rcases le_total a p with le | le
  · exact ⟨P.high_mono t.high le, P.high_right t.ext h t.high (by linarith)⟩
  · have z := t.high_iff.mp (P.high_mono h le)
    exact ⟨P.high_iso h (t.ext.iso₁ z).some.symm, P.high_zero _ z⟩

lemma low_of_low (t : P.IsCut p A X B) (l : P.Low b X) :
    P.Low b A ∧ P.Low b B := by
  rcases le_total p b with le | le
  · exact ⟨P.low_left t.ext l t.low (by linarith), P.low_mono t.low le⟩
  · have z := t.low_iff.mp (P.low_mono l le)
    exact ⟨P.low_zero _ z, P.low_iso l (t.ext.iso₂ z).some⟩

lemma high_B (t : P.IsCut p A X B) (h : P.High a X) : P.High a B := (t.high_of_high h).2

lemma low_A (t : P.IsCut p A X B) (l : P.Low b X) : P.Low b A := (t.low_of_low l).1

lemma ge_of_ge (t : P.IsCut p A X B) (h : P.Ge a X) :
    P.Ge a A ∧ P.Ge a B :=
  ⟨fun _ r => (t.high_of_high (h r)).1, fun _ r => (t.high_of_high (h r)).2⟩

lemma ioc (t : P.IsCut p A X B) (h : P.Ioc a b X) :
    P.Ioc p b A ∧ P.Ioc a p B :=
  ⟨⟨t.high, t.low_A h.2⟩, t.high_B h.1, t.low⟩

lemma map_both (t : P.IsCut p A X B) (q : ℝ) :
    P.IsCut p (P.upper q A) (P.upper q X) (P.upper q B) ∧
    P.IsCut p (P.lower q A) (P.lower q X) (P.lower q B) := by
  rcases le_total p q with le | le
  · obtain ⟨W, i, j⟩ := t.bridge (P.cut q X) le
    have k := P.cut_low (P.low_mono t.low le)
    exact ⟨(P.cut_high (P.high_mono i.high le)).of_iso
      i.upper.some.symm (.refl _) k.upper.some.symm,
      j.of_iso i.lower.some.symm (.refl _) k.lower.some.symm⟩
  · obtain ⟨W, i, j⟩ := (P.cut q X).bridge t le
    have k := P.cut_high (P.high_mono t.high le)
    exact ⟨i.of_iso k.upper.some.symm (.refl _) j.upper.some.symm,
      (P.cut_low (P.low_mono j.low le)).of_iso k.lower.some.symm (.refl _) j.lower.some.symm⟩

lemma map_upper (t : P.IsCut p A X B) (q : ℝ) :
    P.IsCut p (P.upper q A) (P.upper q X) (P.upper q B) :=
  (t.map_both q).1

lemma map_lower (t : P.IsCut p A X B) (q : ℝ) :
    P.IsCut p (P.lower q A) (P.lower q X) (P.lower q B) :=
  (t.map_both q).2

lemma map_piece (t : P.IsCut p A X B) (a b : ℝ) :
    P.IsCut p (P.piece a b A) (P.piece a b X) (P.piece a b B) :=
  (t.map_upper a).map_lower b

end IsCut

/-! ## Pieces -/

lemma upper_high (p : ℝ) (X : C) : P.High p (P.upper p X) := (P.cut p X).high

lemma lower_low (p : ℝ) (X : C) : P.Low p (P.lower p X) := (P.cut p X).low

lemma upper_high_iso (h : P.High p X) : Nonempty (P.upper p X ≅ X) :=
  (P.cut_high h).upper

lemma lower_low_iso (h : P.Low p X) : Nonempty (P.lower p X ≅ X) :=
  (P.cut_low h).lower

lemma upper_zero (h : P.Low p X) : IsZero (P.upper p X) := (P.cut p X).low_iff.mp h

lemma lower_zero (h : P.High p X) : IsZero (P.lower p X) := (P.cut p X).high_iff.mp h

lemma piece_ioc (a b : ℝ) (X : C) : P.Ioc a b (P.piece a b X) :=
  ⟨(P.cut b _).high_B (P.upper_high a X), P.lower_low b _⟩

lemma cut_pair (hab : a ≤ b) (X : C) :
    P.IsCut b (P.upper b X) (P.upper a X) (P.piece a b X) ∧
    P.IsCut a (P.piece a b X) (P.lower b X) (P.lower a X) := by
  obtain ⟨_, i, j⟩ := (P.cut a X).bridge (P.cut b X) hab
  obtain ⟨e⟩ := i.lower
  exact ⟨i.of_iso (.refl _) (.refl _) e.symm, j.of_iso e.symm (.refl _) (.refl _)⟩

lemma cut_upper (hab : a ≤ b) (X : C) :
    P.IsCut b (P.upper b X) (P.upper a X) (P.piece a b X) :=
  (P.cut_pair hab X).1

lemma cut_lower (hab : a ≤ b) (X : C) :
    P.IsCut a (P.piece a b X) (P.lower b X) (P.lower a X) :=
  (P.cut_pair hab X).2

lemma cut_piece (hab : a ≤ b) (hbc : b ≤ c) (X : C) :
    P.IsCut b (P.piece b c X) (P.piece a c X) (P.piece a b X) :=
  ((P.cut_upper hab X).map_lower c).of_iso (.refl _) (.refl _)
    (P.lower_low_iso (P.low_mono (P.piece_ioc _ _ X).2 hbc)).some

lemma upper_lower (a b : ℝ) (X : C) :
    Nonempty (P.upper a (P.lower b X) ≅ P.piece a b X) := by
  rcases le_total a b with h | h
  · exact (P.cut_lower h X).upper
  · exact ⟨(P.upper_zero (P.low_mono (P.lower_low b X) h)).iso
      (P.lower_zero (P.high_mono (P.upper_high a X) h))⟩

lemma upper_iso (p : ℝ) (e : X ≅ Y) : Nonempty (P.upper p X ≅ P.upper p Y) :=
  ((P.cut p Y).of_iso (.refl _) e.symm (.refl _)).upper

lemma lower_iso (p : ℝ) (e : X ≅ Y) : Nonempty (P.lower p X ≅ P.lower p Y) :=
  ((P.cut p Y).of_iso (.refl _) e.symm (.refl _)).lower

lemma piece_iso (a b : ℝ) (e : X ≅ Y) : Nonempty (P.piece a b X ≅ P.piece a b Y) :=
  P.lower_iso b (P.upper_iso a e).some

lemma piece_iso_self (h : P.Ioc a b X) : Nonempty (P.piece a b X ≅ X) :=
  ⟨(P.lower_iso _ (P.upper_high_iso h.1).some).some ≪≫ (P.lower_low_iso h.2).some⟩

lemma piece_zero_high (a : ℝ) (h : P.High b X) : IsZero (P.piece a b X) :=
  P.lower_zero ((P.cut a X).high_of_high h).1

lemma piece_zero_low (b : ℝ) (h : P.Low a X) : IsZero (P.piece a b X) :=
  P.lower_zero (P.high_zero b (P.upper_zero h))

lemma piece_high (a b : ℝ) (h : P.High p X) : P.High p (P.piece a b X) :=
  (P.cut b _).high_B ((P.cut a X).high_of_high h).1

lemma piece_low (a b : ℝ) (h : P.Low p X) : P.Low p (P.piece a b X) :=
  ((P.cut b _).low_of_low ((P.cut a X).low_A h)).2

lemma IsCut.shift {P} (t : (P : Cuts C).IsCut p A X B)
    (sa : C.susp A U) (sx : C.susp X Y) (sb : C.susp B V) :
    P.IsCut (p + 1) U Y V :=
  ⟨(P.high_susp sa).mpr t.high, (P.low_susp sb).mpr t.low,
    (sa.ext_iff sx sb).mpr t.ext⟩

lemma shift_pair (s : C.susp X Y) (p : ℝ) :
    C.susp (P.upper p X) (P.upper (p + 1) Y) ∧
    C.susp (P.lower p X) (P.lower (p + 1) Y) := by
  obtain ⟨_, sa⟩ := C.exists_susp (P.upper p X)
  obtain ⟨_, sb⟩ := C.exists_susp (P.lower p X)
  have t := (P.cut p X).shift sa s sb
  exact ⟨sa.of_iso (.refl _) t.upper.some.symm, sb.of_iso (.refl _) t.lower.some.symm⟩

lemma upper_susp (s : C.susp X Y) (p : ℝ) : C.susp (P.upper p X) (P.upper (p + 1) Y) :=
  (P.shift_pair s p).1

lemma lower_susp (s : C.susp X Y) (p : ℝ) : C.susp (P.lower p X) (P.lower (p + 1) Y) :=
  (P.shift_pair s p).2

lemma piece_susp (s : C.susp X Y) (a b : ℝ) :
    C.susp (P.piece a b X) (P.piece (a+1) (b+1) Y) :=
  P.lower_susp (P.upper_susp s a) b

/-! ## Induction by subdivision -/

lemma bounded_lt (X : C) : ∃ a b, a < b ∧ P.Ioc a b X := by
  obtain ⟨a, b, h, l⟩ := P.bounded X
  exact ⟨a, max (a+1) b, lt_max_of_lt_left (by linarith), h, P.low_mono l (le_max_right _ _)⟩

lemma subdivide {R : ℝ → ℝ → Prop} {δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (small : ∀ x y, a ≤ x → x < y → y ≤ b → y ≤ x + δ → R x y)
    (step : ∀ x p y, a ≤ x → x < p → p < y → y ≤ b → R p y → R x p → R x y) :
    R a b := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((b-a)/δ)
  have H : ∀ (k : ℕ) (x : ℝ), a ≤ x → x < b → b ≤ x + k*δ → R x b := by
    intro k
    induction k with
    | zero =>
      intro x _ h h'
      simp at h'
      exact absurd h (not_lt.mpr h')
    | succ k ih =>
      intro x h hx hb
      by_cases le : b ≤ x + δ
      · exact small x b h hx le_rfl le
      · have d := lt_add_of_pos_right x hδ
        have e := lt_of_not_ge le
        exact step x (x + δ) b h d e le_rfl
          (ih _ (le_trans h d.le) e (by push_cast at hb; linarith)) (small _ _ h d e.le le_rfl)
  exact H n a le_rfl hab (by rw [div_lt_iff₀ hδ] at hn; linarith)

lemma induction_band {R : ℝ → ℝ → C → Prop} {δ : ℝ}
    (hab : a < b) (hδ : 0 < δ)
    (small : ∀ x y Y, a ≤ x → x < y → y ≤ b → y ≤ x + δ → P.Ioc x y Y → R x y Y)
    (step : ∀ x p y A X B, a ≤ x → x < p → p < y → y ≤ b →
      P.Ioc x y X → P.IsCut p A X B → R p y A → R x p B → R x y X) :
    ∀ X, P.Ioc a b X → R a b X := by
  refine subdivide (R := fun x y => ∀ X, P.Ioc x y X → R x y X) hab hδ ?_ ?_
  · exact fun x y l m r h X => small x y X l m r h
  · intro x p y l m n r i j X h
    exact step x p y _ X _ l m n r h (P.cut p X)
      (i _ ((P.cut p X).ioc h).1) (j _ ((P.cut p X).ioc h).2)

lemma induction {R : C → Prop} {δ : ℝ} (hδ : 0 < δ)
    (small : ∀ x y Y, x < y → y ≤ x + δ → P.Ioc x y Y → R Y)
    (step : ∀ p A X B, P.IsCut p A X B → R A → R B → R X)
    (X : C) : R X := by
  obtain ⟨a, b, hab, h⟩ := P.bounded_lt X
  exact P.induction_band (R := fun _ _ => R) hab hδ
    (fun x y Y _ m _ => small x y Y m)
    (fun _ p _ A X B _ _ _ _ _ => step p A X B) X h

end OAI.NumberTheory.Langlands.Cuts

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits
open scoped ZeroObject

variable {C : TriCat.{0}} {G : Type*} [AddCommGroup G]
  {X Y : C}

namespace IsCharge

variable {W : C → G}

lemma zero (h : IsCharge W) : W 0 = 0 := by
  simpa using (h (C.id₁ 0).ext).symm

lemma iso (h : IsCharge W) (e : X ≅ Y) : W X = W Y := by
  simpa [h.zero] using h ((C.id₁ _).ext.of_iso e (.refl _) (.refl _))

lemma isZero (h : IsCharge W) (z : CategoryTheory.Limits.IsZero X) : W X = 0 :=
  (h.iso (z.iso (isZero_zero _))).trans h.zero

lemma susp (h : IsCharge W) (s : C.susp X Y) : W Y = - W X :=
  eq_neg_of_add_eq_zero_right ((h s.ext).symm.trans h.zero)

end IsCharge

namespace Price

variable (P : Price C)

lemma isCharge : IsCharge P.Z := @P.add
lemma Z_iso (e : X ≅ Y) : P.Z X = P.Z Y := P.isCharge.iso e
lemma Z_zero (h : IsZero X) : P.Z X = 0 := P.isCharge.isZero h
lemma Z_susp (s : C.susp X Y) : P.Z Y = -P.Z X := P.isCharge.susp s

end Price
end OAI.NumberTheory.Langlands
