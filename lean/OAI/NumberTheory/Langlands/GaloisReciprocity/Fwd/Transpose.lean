module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Price
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scale

/-!
# Transposing a tape

Translate log frequencies by x and scale degree by exp(-x).
Compatibility input for windows kept abstract.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {U : Set Nat.Primes}
    {X : Type} [MeasurableSpace X] {σ : Measure X}
    {t : SlotTape R L X} {B C : Box L} {q : Probe L}
    {p : Nat.Primes} {j : ℤ} {r : ℝ}
variable {I J : FBand L}

theorem shift_box_zero (B : Box L) : B.shift 0 = B := by
  apply Box.ext <;> simp

theorem shift_box_add (B : Box L) (x y) : B.shift (x+y) = (B.shift x).shift y :=
  Box.ext (FBand.shift_add ..) rfl

theorem shift_box_le (x) : B.shift x ≤ C.shift x ↔ B ≤ C := by
  simp [Box.le_iff]

theorem shift_box_inj (x) : Function.Injective (fun B : Box L => B.shift x) :=
  fun _ _ h => le_antisymm ((shift_box_le x).mp h.le) ((shift_box_le x).mp h.ge)

theorem shifted_shift (p j) (I : FBand L) (x) :
    shifted p j (I.shift x) = (shifted p j I).shift x := by
  rw [shifted, shifted, ← FBand.shift_add, add_comm, FBand.shift_add]

theorem disjoint_shift (h : Disjoint I.region J.region) (x) :
    Disjoint (I.shift x).region (J.shift x).region := by
  have mem (I : FBand L) {y} (hy : y ∈ (I.shift x).region) : y - x ∈ I.region :=
    ⟨lt_sub_iff_add_lt.mpr hy.1, sub_le_iff_le_add.mpr hy.2⟩
  exact disjoint_left.mpr fun _ a b => disjoint_left.mp h (mem _ a) (mem _ b)

theorem Off.shift (h : Off p I J) (x) : Off p (I.shift x) (J.shift x) := by
  intro j
  rw [shifted_shift]
  exact disjoint_shift (h j) x

theorem Partners.shift {d} (h : Partners d B C) (x) :
    Partners d (B.shift x) (C.shift x) :=
  ⟨disjoint_shift h.1 x, by rw [mass_shift,mass_shift,h.2]⟩

theorem Family.shift [DecidableEq (Box L)] {d} {s : Finset (Box L)}
    (h : Family d s) (x) : Family d (s.image (·.shift x)) := by
  constructor
  · rw [Finset.coe_image]
    rintro _ ⟨B,b,rfl⟩ _ ⟨C,c,rfl⟩ ne
    exact disjoint_shift (h.1 b c (fun e => ne (by rw [e]))) x
  · rw [Finset.sum_image (shift_box_inj x).injOn]
    simpa only [mass_shift] using h.2

theorem Lens.shift (h : Lens p j B C r) (x) :
    Lens p j (B.shift x) (C.shift x) (r * Real.exp x) := by
  refine ⟨?_,h.age,mul_pos h.pos (Real.exp_pos x),?_⟩
  · simpa [shifted_shift] using h.band
  · refine (mul_le_mul_of_nonneg_right h.le (Real.exp_pos _).le).trans_eq ?_
    simp only [aperture,Box.shift_age,Box.shift_band,shifted_shift,FBand.lower,FBand.shift_lo,Real.exp_add]
    have e : Monotone (fun t : ℝ => t * Real.exp x) :=
      fun _ _ h => mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    rw [← e.map_min]
    ring

def discount (x : ℝ) : {y : ℝ // 0 < y} := ⟨Real.exp (-x),Real.exp_pos _⟩

/-- Window specialization transfers through scaling. -/
structure Scales (x : ℝ) (P : PrimePlaces R) (Q : PrimePlaces (R.scale (discount x)))
    (U : Set Nat.Primes) : Prop where
  window (A : R.Bundle) {p} : p ∈ U → ∀ r, ∃ f : RankHom
      (Sb (P.reduce p 0 (r * Real.exp x) A.obj))
      (Sb (Q.reduce p 0 r (A.scale (discount x)).obj)),
    0 < f.scale ∧ ∀ V, Q.sp p 0 r (A.scale (discount x)) V =
      f (P.sp p 0 (r * Real.exp x) A V)
  neutral (A : R.Bundle) : A.Neutral → (A.scale (discount x)).Neutral
  paid (A : R.Bundle) {V c} : Paid A V c →
    Paid (A.scale (discount x)) V (c * Real.exp (-x))

namespace SlotTape

def transpose (t : SlotTape R L X) (x : ℝ) : SlotTape (R.scale (discount x)) L X where
  base := t.base.scale (discount x)
  width := t.width
  mult := t.mult
  slot B := t.slot (B.shift x)
  mark B := t.mark (B.shift x)

variable {x : ℝ} {Q : PrimePlaces (R.scale (discount x))}

theorem Reads.unshift (h : (t.transpose x).Reads U p j B C r) :
    t.Reads U p j (B.shift x) (C.shift x) (r * Real.exp x) :=
  ⟨h.toLens.shift _,h.mem,by rw [mass_shift]; exact h.src,by rw [mass_shift]; exact h.tgt⟩

theorem Projects.transpose {t' : SlotTape R L X} {f : Mor t.base.gen t'.base.gen}
    (g : t.Projects t' f) (x) : (t.transpose x).Projects (t'.transpose x) f where
  width_le := g.width_le
  mult_eq := g.mult_eq
  integral := g.integral
  push := fun {B} hb => g.push (B := B.shift x) (by rw [mass_shift]; exact hb)
  push_cell := fun {B} hb => g.push_cell (B := B.shift x) (by rw [mass_shift]; exact hb)

theorem Optic.transpose {V : t.base.Cut} (o : t.Optic V) (x) :
    (t.transpose x).Optic V where
  split := by intro B C hp; exact o.split (hp.shift x)
  splits := fun {B} hb => o.splits (B := B.shift x) (by rw [mass_shift]; exact hb)

namespace Valid

variable (v : t.Valid P U σ) (s : Scales x P Q U)
include v s

theorem window_transpose (hp : p ∈ U) (hr : 0 < r) :
    ∃ f : RankHom
        (Sb (P.reduce p 0 (r * Real.exp x) t.base.obj))
        (Sb (Q.reduce p 0 r (t.transpose x).base.obj)),
      0 < f.scale ∧ ∀ {B : Box L}, B.mass < t.width →
      ((t.transpose x).mark B).Image (Q.sp p 0 r (t.transpose x).base) ∧
      (t.transpose x).markAt Q p r B =
        (t.markAt P p (r * Real.exp x) (B.shift x)).push f := by
  obtain ⟨f,pos,e⟩ := s.window t.base hp r
  refine ⟨f,pos,fun {B} hb => ?_⟩
  have h' := v.markAt_cell hp (B := B.shift x) (by rwa [mass_shift]) (mul_pos hr (Real.exp_pos x))
  have eq (u) : ((t.markAt P p (r * Real.exp x) (B.shift x)).push f).cell u =
      Q.sp p 0 r (t.transpose x).base (((t.transpose x).mark B).cell u) := by
    rw [PMeter.cell_push, h']
    exact (e _).symm
  exact ⟨⟨_,eq⟩, PMeter.image_unique eq⟩

theorem law_transpose (g : (t.transpose x).Reads U p j B C r) :
    ((t.transpose x).lensPair Q p r B C).law =
      (t.lensPair P p (r * Real.exp x) (B.shift x) (C.shift x)).law := by
  obtain ⟨f,pos,e⟩ := v.window_transpose s g.mem g.pos
  rw [lensPair, lensPair, (e g.src).2, (e g.tgt).2,
    ← (v.fits g.unshift).push_pair, PMeter.law_push _ _ pos]

theorem transpose_valid : (t.transpose x).Valid Q U σ where
  bw := v.bw
  neutral := s.neutral t.base v.neutral
  width_pos := v.width_pos
  mult_pos := v.mult_pos
  rank := v.rank
  mono := fun h hc => v.mono ((shift_box_le x).mpr h) (by rw [mass_shift]; exact hc)
  slot_rank := by
    intro B hb
    have h := v.slot_rank (B := B.shift x) (by rw [mass_shift]; exact hb)
    rw [mass_shift] at h
    exact h
  indep := by
    classical
    intro l hl
    change l.SupIndep (fun B => t.slot (B.shift x))
    intro k hk B hb hn
    have h := v.indep (hl.shift x) (Finset.image_subset_image hk)
      (Finset.mem_image_of_mem _ hb) (by
        intro hc
        obtain ⟨C,hC,e⟩ := Finset.mem_image.mp hc
        exact hn (shift_box_inj x e ▸ hC))
    rw [Finset.sup_image] at h
    exact h
  lens := by
    intro p j B C r hp hj hb hc g
    obtain ⟨f,_,e⟩ := s.window t.base hp r
    change Q.sp p 0 r (t.base.scale _) _ ≤ Q.sp p 0 r (t.base.scale _) _
    erw [e,e]
    exact f.monotone
      (v.lens hp hj (by rw [mass_shift]; exact hb) (by rw [mass_shift]; exact hc) (g.shift x))
  short := v.short
  local_pair := by
    intro p B C r hp g off hr
    obtain ⟨f,_,e⟩ := s.window t.base hp r
    change Disjoint (Q.sp p 0 r (t.base.scale _) _) (Q.sp p 0 r (t.base.scale _) _)
    erw [e,e]
    exact Disjoint.map f.toBoundedLatticeHom
      (v.local_pair hp (g.shift x) (off.shift x) (mul_pos hr (Real.exp_pos x)))
  prob := v.prob
  carrier := fun {B} hb => v.carrier (B := B.shift x) (by rw [mass_shift]; exact hb)
  law := fun {B} hb => v.law (B := B.shift x) (by rw [mass_shift]; exact hb)
  mark_mono := fun h hc => v.mark_mono ((shift_box_le x).mpr h) (by rw [mass_shift]; exact hc)
  specializes := by
    intro p B r hp hb hr
    obtain ⟨_,_,e⟩ := v.window_transpose s hp hr
    exact (e hb).1
  fits := by
    intro p j B C r g
    obtain ⟨f,_,e⟩ := v.window_transpose s g.mem g.pos
    rw [(e g.src).2,(e g.tgt).2]
    exact (v.fits g.unshift).push f

end Valid

theorem offer_transpose {v : Set X} {ε c} (h : t.Offer (B.shift x) v ε (c * Real.exp x))
    (s : Scales x P Q U) : (t.transpose x).Offer B v ε c := by
  obtain ⟨V,hv,d,f⟩ := h
  have g := s.paid t.base f
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel,Real.exp_zero,mul_one] at g
  exact ⟨V,hv,d,g⟩

end SlotTape
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
