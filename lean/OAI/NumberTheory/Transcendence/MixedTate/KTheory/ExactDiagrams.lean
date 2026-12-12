module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ExactSubcategory

/-!
# Diagram lemmas and base change for probed exact categories

* orthogonality of probe-epi and probe-mono, SES alignment and five-lemma
* 3×3
* probe pullback/pushout; pushouts along admissible monos and pullbacks
  along admissible epis exist in exact categories
-/

@[expose] public section
noncomputable section
open CategoryTheory Category Limits

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory

variable {C : Type} [SmallCategory C] [Preadditive C] [Probes C]
variable {X Y Z W X' Y' Z' : C}

/-- Left lifting property. -/
lemma Pepi.orth {p : X ⟶ Y} {i : Z ⟶ W} (hp : Pepi p) (hi : Pmono i)
    {a : X ⟶ Z} {b : Y ⟶ W} (eq : p ≫ b = a ≫ i) :
    ∃ t, p ≫ t = a ∧ t ≫ i = b := by
  obtain ⟨t, ht⟩ := hi.lift b (fun k y => by
    obtain ⟨x, rfl⟩ := hp k y
    exact ⟨_, pmap_sq eq.symm k x⟩)
  exact ⟨t, hi.cancel.mp (by rw [assoc, ht, eq]), ht⟩

section
variable {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}

/-- Image alignment. -/
lemma alignImage
    (hf : Pepi f) (hg : Pmono g) (hf' : Pepi f') (hg' : Pmono g')
    (a : X ⟶ X') (c : Z ⟶ Z') [IsIso a] [IsIso c]
    (h : (f ≫ g) ≫ c = a ≫ f' ≫ g') :
    ∃ b : Y ≅ Y', f ≫ b.hom = a ≫ f' ∧ g ≫ c = b.hom ≫ g' := by
  rw [assoc, ← assoc a] at h
  obtain ⟨b, l, r⟩ := hf.orth hg' h
  have hb := Pmono.left (show Pmono (b ≫ g') by rw [r]; exact hg.comp (.of_iso c))
  have hb' := Pepi.right (show Pepi (f ≫ b) by rw [l]; exact (Pepi.of_iso a).comp hf')
  have := isIso_of_probe hb hb'
  exact ⟨asIso b, l, r.symm⟩

namespace SES
variable (s : SES f g) (t : SES f' g')
include s t

lemma fillLeft {b : Y ⟶ Y'} {c : Z ⟶ Z'} (h : g ≫ c = b ≫ g') :
    ∃ a, f ≫ b = a ≫ f' := by
  obtain ⟨a, e⟩ := t.lift (f ≫ b) (by rw [assoc, ← h, ← assoc, s.comp_zero, zero_comp])
  exact ⟨a, e.symm⟩

lemma fillRight {a : X ⟶ X'} {b : Y ⟶ Y'} (h : f ≫ b = a ≫ f') :
    ∃ c, g ≫ c = b ≫ g' :=
  s.descend _ (by rw [← assoc, h, assoc, t.comp_zero, Limits.comp_zero])

section
variable {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
    (l : f ≫ b = a ≫ f') (r : g ≫ c = b ≫ g')

include l in
omit t in
lemma monoLeft (hb : Pmono b) : Pmono a :=
  Pmono.left (show Pmono (a ≫ f') by rw [← l]; exact s.inj.comp hb)

include r in
omit s in
lemma epiRight (hb : Pepi b) : Pepi c :=
  Pepi.right (show Pepi (g ≫ c) by rw [r]; exact hb.comp t.surj)

include l r

lemma monoMid (ha : Pmono a) (hc : Pmono c) : Pmono b := by
  rw [pmono_iff]
  intro i y e
  obtain ⟨x, rfl⟩ := s.fill (hc.zero i (pmap i g y) (by rw [pmap_sq r, e, map_zero]))
  rw [ha.zero i x (t.inj.zero _ _ (by rw [← pmap_sq l]; exact e)), map_zero]

lemma epiLeft (hb : Pepi b) (hc : Pmono c) : Pepi a := by
  intro i x'
  obtain ⟨y, h⟩ := hb i (pmap i f' x')
  obtain ⟨x, rfl⟩ := s.fill (hc.zero i (pmap i g y) (by rw [pmap_sq r, h, t.van]))
  exact ⟨x, t.inj i ((pmap_sq l.symm i x).trans h)⟩

/-- Surjectivity onto probe pullback. -/
lemma liftMid (ha : Pepi a) (i : Probes.Index C)
    {z : pobj i Z} {y' : pobj i Y'}
    (e : pmap i c z = pmap i g' y') :
    ∃ y, pmap i g y = z ∧ pmap i b y = y' := by
  obtain ⟨y, rfl⟩ := s.surj i z
  obtain ⟨x', hx⟩ := t.fill (y := pmap i b y - y') (by
    rw [map_sub, ← pmap_sq r, e, sub_self])
  obtain ⟨x, rfl⟩ := ha i x'
  exact ⟨y - pmap i f x, by rw [map_sub, s.van, sub_zero],
    by rw [map_sub, pmap_sq l, hx, sub_sub_cancel]⟩

lemma epiMid (ha : Pepi a) (hc : Pepi c) : Pepi b := by
  intro i y'
  obtain ⟨z, e⟩ := hc i (pmap i g' y')
  obtain ⟨y, -, h⟩ := s.liftMid t l r ha i e
  exact ⟨y, h⟩

lemma monoRight (ha : Pepi a) (hb : Pmono b) : Pmono c := by
  rw [pmono_iff]
  intro i z e
  obtain ⟨y, rfl, h⟩ := s.liftMid t l r ha i (z := z) (y' := 0) (by rw [e, map_zero])
  rw [hb.zero i _ h, map_zero]

lemma isIsoLeft [IsIso b] [IsIso c] : IsIso a :=
  isIso_of_probe (s.monoLeft l (.of_iso _)) (s.epiLeft t l r (.of_iso _) (.of_iso _))

lemma isIsoRight [IsIso a] [IsIso b] : IsIso c :=
  isIso_of_probe (s.monoRight t l r (.of_iso _) (.of_iso _)) (t.epiRight r (.of_iso _))

lemma isIsoMid [IsIso a] [IsIso c] : IsIso b :=
  isIso_of_probe (s.monoMid t l r (.of_iso _) (.of_iso _))
    (s.epiMid t l r (.of_iso _) (.of_iso _))

end

lemma alignLeft {b : Y ⟶ Y'} {c : Z ⟶ Z'} [IsIso b] [IsIso c] (r : g ≫ c = b ≫ g') :
    ∃ a : X ≅ X', f ≫ b = a.hom ≫ f' := by
  obtain ⟨a, l⟩ := s.fillLeft t r
  have := s.isIsoLeft t l r
  exact ⟨asIso a, l⟩

lemma alignRight {a : X ⟶ X'} {b : Y ⟶ Y'} [IsIso a] [IsIso b] (l : f ≫ b = a ≫ f') :
    ∃ c : Z ≅ Z', g ≫ c.hom = b ≫ g' := by
  obtain ⟨c, r⟩ := s.fillRight t l
  have := s.isIsoRight t l r
  exact ⟨asIso c, r⟩

end SES
end

/-! ## Nine lemma: rows SES throughout -/

namespace SES

variable {X'' Y'' Z'' : C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    {f'' : X'' ⟶ Y''} {g'' : Y'' ⟶ Z''}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
    {a' : X' ⟶ X''} {b' : Y' ⟶ Y''} {c' : Z' ⟶ Z''}
    (s : SES f g) (t : SES f' g') (u : SES f'' g'')
    (l : f ≫ b = a ≫ f') (r : g ≫ c = b ≫ g')
    (l' : f' ≫ b' = a' ≫ f'') (r' : g' ≫ c' = b' ≫ g'')
include s t u l r l' r'

lemma nineLeft (h : SES b b') (k : SES c c') : SES a a' := by
  refine .mk' (s.monoLeft l h.inj) ?_ ?_ ?_
  · intro i x
    obtain ⟨y, hy⟩ := h.surj i (pmap i f'' x)
    obtain ⟨z, hz⟩ := k.fill (y := pmap i g' y) (by rw [pmap_sq r', hy, u.van])
    obtain ⟨w, rfl⟩ := s.surj i z
    obtain ⟨x', hx⟩ := t.fill (y := y - pmap i b w) (by
      rw [map_sub, ← pmap_sq r, hz, sub_self])
    exact ⟨x', u.inj i (by rw [← pmap_sq l', hx, map_sub, hy, h.van, sub_zero])⟩
  · rw [← u.inj.cancel, assoc, ← l', ← assoc, ← l, assoc, h.comp_zero,
        Limits.comp_zero, zero_comp]
  · intro i x e
    obtain ⟨y, hy⟩ := h.fill (y := pmap i f' x) (by rw [pmap_sq l', e, map_zero])
    obtain ⟨z, rfl⟩ := s.fill (k.inj.zero i (pmap i g y) (by rw [pmap_sq r, hy, t.van]))
    exact ⟨z, t.inj i ((pmap_sq l.symm i z).trans hy)⟩

lemma nineRight (h : SES a a') (k : SES b b') : SES c c' := by
  refine .mk' ?_ (u.epiRight r' k.surj) ?_ ?_
  · rw [pmono_iff]
    intro i z e
    obtain ⟨y, rfl⟩ := s.surj i z
    obtain ⟨x, hx⟩ := t.fill ((pmap_sq r.symm i y).trans e)
    obtain ⟨w, rfl⟩ := h.fill (u.inj.zero i (pmap i a' x)
      (by rw [← pmap_sq l', hx, k.van]))
    rw [← k.inj i ((pmap_sq l i w).trans hx), s.van]
  · rw [← s.surj.cancel, ← assoc, r, assoc, r', ← assoc, k.comp_zero,
        zero_comp, Limits.comp_zero]
  · intro i z e
    obtain ⟨y, rfl⟩ := t.surj i z
    obtain ⟨x, hx⟩ := u.fill ((pmap_sq r'.symm i y).trans e)
    obtain ⟨w, rfl⟩ := h.surj i x
    obtain ⟨v, hv⟩ := k.fill (y := y - pmap i f' w)
      (by rw [map_sub, pmap_sq l', hx, sub_self])
    exact ⟨pmap i g v, by rw [pmap_sq r, hv, map_sub, t.van, sub_zero]⟩

lemma nineMid (h : SES a a') (k : SES c c') (w : b ≫ b' = 0) : SES b b' := by
  refine .mk' (s.monoMid t l r h.inj k.inj) (t.epiMid u l' r' h.surj k.surj) w ?_
  intro i y e
  obtain ⟨z, hz⟩ := k.fill (y := pmap i g' y) (by rw [pmap_sq r', e, map_zero])
  obtain ⟨v, rfl⟩ := s.surj i z
  obtain ⟨x, hx⟩ := t.fill (y := y - pmap i b v) (by rw [map_sub, ← pmap_sq r, hz, sub_self])
  obtain ⟨q, rfl⟩ := h.fill (u.inj.zero i (pmap i a' x) (by
    rw [← pmap_sq l', hx, map_sub, e, ← pmap_comp, w, pmap_zero, sub_self]))
  exact ⟨pmap i f q + v, by rw [map_add, pmap_sq l, hx, sub_add_cancel]⟩

end SES

/-! ## Sums -/

lemma SES.sum {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (s : SES f g) (t : SES f' g')
    {A B D : C} (x : BiprodData X X' A) (y : BiprodData Y Y' B) (z : BiprodData Z Z' D) :
    SES (x.map y f f') (y.map z g g') :=
  x.ses.nineMid y.ses z.ses (x.inl_map ..) (x.map_snd ..).symm
    (y.inl_map ..) (y.map_snd ..).symm s t (by
      rw [BiprodData.map_comp, s.comp_zero, t.comp_zero]
      exact z.ext_to (by simp) (by simp))

variable {D : Type} [SmallCategory D] [Preadditive D] [Probes D]

lemma IsExactFn.sum {F G H : C ⥤ D} (hF : IsExactFn F) (hG : IsExactFn G)
    (b : BiprodData F G H) : IsExactFn H where
  add := by
    have := hF.add
    have := hG.add
    constructor
    intro X Y f g
    rw [← b.app_map, ← b.app_map, ← b.app_map]
    apply (b.app Y).ext_to <;> simp
  map s := by
    rw [← b.app_map, ← b.app_map]
    exact (hF.map s).sum (hG.map s) ..

section
variable [HasBinaryBiproducts C]

lemma AdMono.sum {f : X ⟶ Y} {g : X' ⟶ Y'}
    (hf : AdMono f) (hg : AdMono g)
    (x : BiprodData X X' Z) (y : BiprodData Y Y' W) :
    AdMono (x.map y f g) := by
  obtain ⟨_, _, s⟩ := hf
  obtain ⟨_, _, t⟩ := hg
  exact (s.sum t x y (.std ..)).adMono

lemma AdEpi.sum {f : X ⟶ Y} {g : X' ⟶ Y'}
    (hf : AdEpi f) (hg : AdEpi g)
    (x : BiprodData X X' Z) (y : BiprodData Y Y' W) :
    AdEpi (x.map y f g) := by
  obtain ⟨_, _, s⟩ := hf
  obtain ⟨_, _, t⟩ := hg
  exact (s.sum t (.std ..) x y).adEpi

end

namespace BiprodData
variable (b : BiprodData X Y Z)

lemma probe_ext {i : Probes.Index C} {x y : pobj i Z}
    (l : pmap i b.fst x = pmap i b.fst y)
    (r : pmap i b.snd x = pmap i b.snd y) :
    x = y := by
  rw [← pmap_id i x, ← pmap_id i y, ← b.total]
  simp [l, r]

lemma probe_lift {i : Probes.Index C} (x : pobj i X) (y : pobj i Y) :
    ∃ z, pmap i b.fst z = x ∧ pmap i b.snd z = y := by
  refine ⟨pmap i b.inl x + pmap i b.inr y, ?_, ?_⟩
  all_goals simp only [map_add, ← pmap_comp]; simp

lemma probe_lift_iff {f : W ⟶ X} {g : W ⟶ Y} {i : Probes.Index C}
    {w : pobj i W} {z : pobj i Z} :
    pmap i (b.lift f g) w = z ↔
      pmap i f w = pmap i b.fst z ∧ pmap i g w = pmap i b.snd z := by
  constructor
  · rintro rfl
    rw [← pmap_comp, ← pmap_comp, lift_fst, lift_snd]; exact ⟨rfl, rfl⟩
  · rintro ⟨l, r⟩
    apply b.probe_ext
    · rw [← pmap_comp, lift_fst, l]
    · rw [← pmap_comp, lift_snd, r]

lemma graph (f : X ⟶ Y) :
    SES (b.lift (𝟙 X) f) (b.desc (-f) (𝟙 Y)) := by
  refine .mk' (.of_retraction _ (b.lift_fst ..)) (.of_section _ (b.inr_desc ..)) (by simp) ?_
  intro i z e
  simp [desc, neg_add_eq_zero] at e
  exact ⟨pmap i b.fst z, b.probe_lift_iff.mpr ⟨pmap_id .., e⟩⟩

end BiprodData

lemma AdMono.lift [IsExact C] {f : X ⟶ Y}
    (hf : AdMono f) (g : X ⟶ Z) (b : BiprodData Y Z W) :
    AdMono (b.lift f g) := by
  let a := BiprodData.std X Z
  have h := (a.graph g).adMono.comp (hf.sum (.of_iso (𝟙 Z)) a b)
  exact (show a.lift (𝟙 X) g ≫ a.map b f (𝟙 Z) = b.lift f g from
    b.ext_to (by simp) (by simp)) ▸ h

lemma AdEpi.desc [IsExact C] {f : X ⟶ Z}
    (hf : AdEpi f) (g : Y ⟶ Z) (b : BiprodData X Y W) :
    AdEpi (b.desc f g) := by
  let a := BiprodData.std Y Z
  have h := ((AdEpi.of_iso (𝟙 Y)).sum hf b.swap a).comp (a.graph (-g)).adEpi
  refine (show _ = b.desc f g from ?_) ▸ h
  apply b.swap.ext_from
  · rw [BiprodData.inl_map_assoc]; simp [BiprodData.swap_inl]
  · rw [BiprodData.inr_map_assoc]; simp [BiprodData.swap_inr]

/-! ## Bicartesian squares -/

/-- This probe-wise condition is the SES through the biproduct of
the off-diagonal terms. In particular we have categorical lift and descent
if the biproduct exists. -/
structure ExactSq (t : X ⟶ Y) (l : X ⟶ Z) (r : Y ⟶ W) (b : Z ⟶ W) : Prop where
  comm : t ≫ r = l ≫ b
  ext {i : Probes.Index C} {x x' : pobj i X} :
    pmap i t x = pmap i t x' → pmap i l x = pmap i l x' → x = x'
  fill {i : Probes.Index C} {y : pobj i Y} {z : pobj i Z} :
    pmap i r y = pmap i b z → ∃ x, pmap i t x = y ∧ pmap i l x = z
  surj {i : Probes.Index C} (w : pobj i W) :
    ∃ y z, pmap i r y + pmap i b z = w

namespace ExactSq
attribute [reassoc] ExactSq.comm

variable {t : X ⟶ Y} {l : X ⟶ Z} {r : Y ⟶ W} {b : Z ⟶ W}

lemma flip (s : ExactSq t l r b) : ExactSq l t b r where
  comm := s.comm.symm
  ext h k := s.ext k h
  fill e := by
    obtain ⟨x, h, k⟩ := s.fill e.symm
    exact ⟨x, k, h⟩
  surj w := by
    obtain ⟨y, z, rfl⟩ := s.surj w
    exact ⟨z, y, add_comm ..⟩

lemma iff_ses (a : BiprodData Y Z X') :
    ExactSq t l r b ↔ SES (a.lift t l) (a.desc r (-b)) := by
  constructor
  · intro s
    refine .mk' ?_ ?_ (by simp [s.comm]) ?_
    · intro i x x' e
      obtain ⟨h, k⟩ := a.probe_lift_iff.mp e
      rw [← pmap_comp, a.lift_fst] at h
      rw [← pmap_comp, a.lift_snd] at k
      exact s.ext h k
    · intro i w
      obtain ⟨y, z, rfl⟩ := s.surj w
      obtain ⟨u, h, k⟩ := a.probe_lift y (-z)
      exact ⟨u, by simp [BiprodData.desc, h, k]⟩
    · intro i u e
      simp [BiprodData.desc, add_neg_eq_zero] at e
      obtain ⟨x, hx⟩ := s.fill e
      exact ⟨x, a.probe_lift_iff.mpr hx⟩
  · intro s
    constructor
    · simpa [add_neg_eq_zero] using s.comp_zero
    · intro i x x' h k
      apply s.inj i
      rw [a.probe_lift_iff, ← pmap_comp, ← pmap_comp, a.lift_fst, a.lift_snd]
      exact ⟨h, k⟩
    · intro i y z e
      obtain ⟨u, rfl, rfl⟩ := a.probe_lift y z
      obtain ⟨x, hx⟩ := s.fill (y := u) (by simp [BiprodData.desc, e])
      exact ⟨x, a.probe_lift_iff.mp hx⟩
    · intro i w
      obtain ⟨u, rfl⟩ := s.surj i w
      exact ⟨pmap i a.fst u, -pmap i a.snd u, by simp [BiprodData.desc]⟩

variable (s : ExactSq t l r b)
include s

lemma map [HasBinaryBiproduct Y Z] {F : C ⥤ D} (h : IsExactFn F) :
    ExactSq (F.map t) (F.map l) (F.map r) (F.map b) := by
  have := h.add
  let a := BiprodData.std Y Z
  rw [iff_ses (a.push F), a.push_lift, ← F.map_neg, a.push_desc]
  exact h.map ((iff_ses a).mp s)

lemma ext_to {u v : X' ⟶ X} (h : u ≫ t = v ≫ t) (k : u ≫ l = v ≫ l) : u = v :=
  probe_ext (fun i x => s.ext (pmap_sq h i x) (pmap_sq k i x))

lemma ext_from {u v : W ⟶ X'} (h : r ≫ u = r ≫ v) (k : b ≫ u = b ≫ v) : u = v :=
  probe_ext fun i x => by
    obtain ⟨y, z, rfl⟩ := s.surj x
    rw [map_add, map_add, pmap_sq h, pmap_sq k]

lemma lift [HasBinaryBiproduct Y Z] {u : X' ⟶ Y} {v : X' ⟶ Z}
    (e : u ≫ r = v ≫ b) : ∃ x, x ≫ t = u ∧ x ≫ l = v := by
  let a := BiprodData.std Y Z
  obtain ⟨x, hx⟩ := ((iff_ses a).mp s).lift (a.lift u v) (by simp [e])
  refine ⟨x, ?_, ?_⟩
  · simpa using (reassoc_of% hx) a.fst
  · simpa using (reassoc_of% hx) a.snd

lemma descend [HasBinaryBiproduct Y Z] {u : Y ⟶ X'} {v : Z ⟶ X'}
    (e : t ≫ u = l ≫ v) : ∃ x, r ≫ x = u ∧ b ≫ x = v := by
  let a := BiprodData.std Y Z
  obtain ⟨x, hx⟩ := ((iff_ses a).mp s).descend (a.desc u (-v)) (by simp [e])
  refine ⟨x, ?_, ?_⟩
  · simpa using congrArg (a.inl ≫ ·) hx
  · simpa using congrArg (a.inr ≫ ·) hx

lemma mono_iff : Pmono t ↔ Pmono b := by
  constructor
  · intro ht
    rw [pmono_iff]
    intro i z e
    obtain ⟨x, h, rfl⟩ := s.fill (y := (0 : pobj i Y)) (z := z) (by rw [e, map_zero])
    rw [ht.zero i x h, map_zero]
  · intro hb i x y e
    exact s.ext e (hb i (by rw [pmap_sq s.comm.symm _ x, pmap_sq s.comm.symm _ y, e]))

lemma epi_iff : Pepi t ↔ Pepi b := by
  constructor
  · intro ht i w
    obtain ⟨y, z, rfl⟩ := s.surj w
    obtain ⟨x, rfl⟩ := ht i y
    exact ⟨pmap i l x + z, by rw [map_add, pmap_sq s.comm]⟩
  · intro hb i y
    obtain ⟨z, e⟩ := hb i (pmap i r y)
    obtain ⟨x, h, -⟩ := s.fill e.symm
    exact ⟨x, h⟩

lemma cok_iff {q : W ⟶ X'} (h : b ≫ q = 0) :
    SES t (r ≫ q) ↔ SES b q := by
  constructor
  · intro a
    refine .mk' (s.mono_iff.mp a.inj) a.surj.right h ?_
    intro i w e
    obtain ⟨y, z, rfl⟩ := s.surj w
    rw [map_add, ← pmap_comp, ← pmap_comp, h, pmap_zero, add_zero] at e
    obtain ⟨x, rfl⟩ := a.fill e
    exact ⟨pmap i l x + z, by rw [map_add, pmap_sq s.comm]⟩
  · intro a
    refine .mk' (s.mono_iff.mpr a.inj) ?_ (by rw [s.comm_assoc, h, comp_zero]) ?_
    · intro i v
      obtain ⟨w, rfl⟩ := a.surj i v
      obtain ⟨y, z, rfl⟩ := s.surj w
      exact ⟨y, by rw [pmap_comp, map_add, a.van, add_zero]⟩
    · intro i y e
      rw [pmap_comp] at e
      obtain ⟨z, hz⟩ := a.fill e
      obtain ⟨x, k, -⟩ := s.fill hz.symm
      exact ⟨x, k⟩

lemma ker_iff {u : X' ⟶ X} (h : u ≫ t = 0) :
    SES u t ↔ SES (u ≫ l) b := by
  constructor
  · intro a
    refine .mk' ?_ (s.epi_iff.mp a.surj)
      (by rw [assoc, ← s.comm, ← assoc, h, zero_comp]) ?_
    · intro i x y e
      rw [pmap_comp, pmap_comp] at e
      exact a.inj i (s.ext (by rw [a.van, a.van]) e)
    · intro i z e
      obtain ⟨x, k, rfl⟩ := s.fill (y := 0) (z := z) (by rw [e, map_zero])
      obtain ⟨v, rfl⟩ := a.fill k
      exact ⟨v, by rw [pmap_comp]⟩
  · intro a
    refine .mk' a.inj.left (s.epi_iff.mpr a.surj) h ?_
    intro i x e
    obtain ⟨v, hv⟩ := a.fill (y := pmap i l x) (by rw [pmap_sq s.comm.symm, e, map_zero])
    rw [pmap_comp] at hv
    exact ⟨v, s.ext (by rw [← pmap_comp, h, pmap_zero, e]) hv⟩

lemma cok [HasBinaryBiproduct Y Z] {u : Y ⟶ X'} (a : SES t u) :
    ∃ q, r ≫ q = u ∧ SES b q := by
  obtain ⟨q, rfl, h⟩ := s.descend (u := u) (v := 0) (by rw [a.comp_zero, comp_zero])
  exact ⟨q, rfl, (s.cok_iff h).mp a⟩

lemma ker [HasBinaryBiproduct Y Z] {u : X' ⟶ Z} (a : SES u b) :
    ∃ i, i ≫ l = u ∧ SES i t := by
  obtain ⟨i, h, rfl⟩ := s.lift (u := 0) (v := u) (by rw [a.comp_zero, zero_comp])
  exact ⟨i, rfl, (s.ker_iff h).mpr a⟩

lemma adMono_iff [HasBinaryBiproduct Y Z] : AdMono t ↔ AdMono b := by
  constructor
  · rintro ⟨_, _, a⟩
    obtain ⟨_, -, u⟩ := s.cok a
    exact u.adMono
  · rintro ⟨_, _, a⟩
    exact ((s.cok_iff a.comp_zero).mpr a).adMono

lemma adEpi_iff [HasBinaryBiproduct Y Z] : AdEpi t ↔ AdEpi b := by
  constructor
  · rintro ⟨_, _, a⟩
    exact ((s.ker_iff a.comp_zero).mp a).adEpi
  · rintro ⟨_, _, a⟩
    obtain ⟨_, -, u⟩ := s.ker a
    exact u.adEpi

end ExactSq

lemma AdMono.push [IsExact C] {t : X ⟶ Y} (h : AdMono t) (l : X ⟶ Z) :
    ∃ (W : C) (r : Y ⟶ W) (b : Z ⟶ W), ExactSq t l r b := by
  let a := BiprodData.std Y Z
  obtain ⟨W, q, s⟩ := h.lift l a
  refine ⟨W, a.inl ≫ q, -(a.inr ≫ q), (ExactSq.iff_ses a).mpr ?_⟩
  rwa [neg_neg, a.desc_eta]

lemma AdEpi.pull [IsExact C] {r : Y ⟶ W} (h : AdEpi r) (b : Z ⟶ W) :
    ∃ (X : C) (t : X ⟶ Y) (l : X ⟶ Z), ExactSq t l r b := by
  let a := BiprodData.std Y Z
  obtain ⟨X, i, s⟩ := h.desc (-b) a
  refine ⟨X, i ≫ a.fst, i ≫ a.snd, (ExactSq.iff_ses a).mpr ?_⟩
  rwa [a.lift_eta]

lemma SES.push [IsExact C] {t : X ⟶ Y} {u : Y ⟶ X'} (h : SES t u) (l : X ⟶ Z) :
    ∃ (W : C) (r : Y ⟶ W) (b : Z ⟶ W) (q : W ⟶ X'),
      ExactSq t l r b ∧ r ≫ q = u ∧ SES b q := by
  obtain ⟨_, _, _, s⟩ := h.adMono.push l
  obtain ⟨_, k⟩ := s.cok h
  exact ⟨_, _, _, _, s, k⟩

lemma SES.pull [IsExact C] {u : X' ⟶ Y} {r : Y ⟶ W} (h : SES u r) (b : Z ⟶ W) :
    ∃ (X : C) (t : X ⟶ Y) (l : X ⟶ Z) (i : X' ⟶ X),
      ExactSq t l r b ∧ i ≫ t = u ∧ SES i l := by
  obtain ⟨_, _, _, s⟩ := h.adEpi.pull b
  obtain ⟨_, k⟩ := s.flip.ker h
  exact ⟨_, _, _, _, s, k⟩

namespace SES

lemma push_sq {t : X ⟶ Y} {l : X ⟶ Z} {r : Y ⟶ W} {b : Z ⟶ W}
    {u : Y ⟶ X'} {v : W ⟶ X'} (s : SES t u) (s' : SES b v)
    (e : t ≫ r = l ≫ b) (h : r ≫ v = u) :
    ExactSq t l r b := by
  subst u
  constructor
  · exact e
  · exact fun a _ => s.inj _ a
  · intro i y z k
    obtain ⟨x, rfl⟩ := s.fill (y := y) (by rw [pmap_comp, k, s'.van])
    exact ⟨x, rfl, s'.inj i ((pmap_sq e.symm _ _).trans k)⟩
  · intro i w
    obtain ⟨y, k⟩ := s.surj i (pmap i v w)
    obtain ⟨z, hz⟩ := s'.fill (y := w - pmap i r y)
      (by rw [map_sub, ← pmap_comp, k, sub_self])
    exact ⟨y, z, by rw [hz, add_sub_cancel]⟩

lemma pull_sq {t : X ⟶ Y} {l : X ⟶ Z} {r : Y ⟶ W} {b : Z ⟶ W}
    {u : X' ⟶ X} {v : X' ⟶ Z} (s : SES u t) (s' : SES v b)
    (e : t ≫ r = l ≫ b) (h : u ≫ l = v) :
    ExactSq t l r b := by
  have h' : u ≫ l = 𝟙 X' ≫ v := by rw [id_comp, h]
  subst v
  constructor
  · exact e
  · intro i x y e k
    obtain ⟨z, hz⟩ := s.fill (y := x - y) (by rw [map_sub, e, sub_self])
    rw [s'.inj.zero i z (by rw [pmap_comp, hz, map_sub, k, sub_self]), map_zero] at hz
    exact sub_eq_zero.mp hz.symm
  · intro i y z k
    obtain ⟨x, hx, hx'⟩ := s.liftMid s' h' e (pepi_id _) i k
    exact ⟨x, hx, hx'⟩
  · intro i w
    obtain ⟨z, rfl⟩ := s'.surj i w
    exact ⟨0, z, by simp⟩

variable [IsExact C]
variable {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'}
    (s : SES f g) (t : SES f' g')
    (l : f ≫ b = a ≫ f') (r : g ≫ c = b ≫ g')
include s t l r

lemma factor :
    ∃ (W : C) (i : X' ⟶ W) (q : W ⟶ Z) (u : Y ⟶ W) (v : W ⟶ Y'),
      SES i q ∧ ExactSq f a u i ∧ ExactSq q v c g' ∧
      u ≫ v = b ∧ u ≫ q = g ∧ i ≫ v = f' := by
  obtain ⟨W, u, i, q, p, rfl, h⟩ := s.push a
  obtain ⟨v, rfl, rfl⟩ := p.descend l
  refine ⟨W, i, q, u, v, h, p, h.pull_sq t ?_ rfl, rfl, rfl, rfl⟩
  apply p.ext_from
  · rwa [← assoc, ← assoc]
  · rw [← assoc, ← assoc, t.comp_zero, h.comp_zero, zero_comp]

lemma adMonoMid (ha : AdMono a) (hc : AdMono c) : AdMono b := by
  obtain ⟨_, _, _, _, _, -, p, q, rfl, -⟩ := s.factor t l r
  exact (p.flip.adMono_iff.mp ha).comp (q.flip.adMono_iff.mpr hc)

lemma adEpiMid (ha : AdEpi a) (hc : AdEpi c) : AdEpi b := by
  obtain ⟨_, _, _, _, _, -, p, q, rfl, -⟩ := s.factor t l r
  exact (p.flip.adEpi_iff.mp ha).comp (q.flip.adEpi_iff.mpr hc)

end SES

end OAI.NumberTheory.Transcendence.MixedTate.KTheory
