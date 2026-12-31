module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Listen
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Charge
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Optic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Sensors in full coordinates

Basic interface for a map of all frames (at all widths!) into
voxels. Unlike for individual finite samples we can take all
such images in a single lattice and have independence for
disjoint sets throughout.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Vox

open MT Analysis.Langlands.Square EN AddGroup Filter MeasureTheory

section Scale

variable {G : Geo finiteKit} {R A : Type} [AddCommGroup R] [AddCommGroup A] [FG A]

/-- Supremum size is r and attained. -/
structure Scale (P : Vox G R) (r : ℝ) : Prop where
  bound : Every fun i => P.size i ≤ r
  attain : ∃ (X : Type) (_ : AddCommGroup X) (_ : FG X) (j : X →+ R), P.size j = r

variable {P : Vox G R} {r : ℝ} {j : A →+ R}

lemma Scale.size (s : P.Scale r) (h : P.Seen j) : P.size j = r := by
  obtain ⟨_,_,_,_,e⟩ := s.attain
  exact le_antisymm (s.bound j) (e.ge.trans (h _))

lemma Scale.seen (s : P.Scale r) (h : r ≤ P.size j) : P.Seen j :=
  fun _ _ _ i => (s.bound i).trans h

lemma Scale.exists_seen (s : P.Scale r) :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : FG X) (j : X →+ R), P.Seen j :=
  let ⟨_,_,fg,_,e⟩ := s.attain; ⟨_,_,fg,_,s.seen e.ge⟩

end Scale

variable {B : Bank} {R A : Type} [CommRing R] [AddCommGroup A] [FG A]

/-- Panel in ring R. Factor d is the length multiplier. -/
structure Panel (B : Bank) (F : Image → Vox B.geo R) (d : ℝ) : Prop where
  stable {f} : Frame f → (F f).Stable
  mono {f g} : Frame f → Frame g → f ≤ᵐ[rays] g → F f ≤ F g
  sup {f g} : Frame f → Frame g → F (f ⊔ g) = F f ⊔ F g
  peel {f} : Frame f → ∀ {t}, 0 ≤ t → Every fun i =>
    ((F f).run i).drop t = (F (peel t f)).run i
  lit {f} {s : Cut} {t} : Frame f → MeasurableSet s → 0 ≤ t →
    (∀ᵐ x ∂rays, f x ≤ patch s t x.1) → Lit B (F f) s t
  scale {f} : Frame f → (F f).Scale (d * ∫ x, f x ∂rays)
  charge {f g h} : Frame f → Frame g → Frame h → ∀ {s t}, Charge s t f g h →
    ∀ {m : Model B} {u v}, m.TypeOn s u → m.TypeOn t v →
    m.Hears (F f) u → m.Hears (F g) v → m.Hears (F h) (u*v)

namespace Panel

variable {F : Image → Vox B.geo R} {d : ℝ} (p : Panel B F d)
variable {f g : Image} {j : A →+ R}

lemma top (hf : Frame f) : ∃ t, 0 ≤ t ∧ TopLE f t := by
  refine ⟨(eLpNormEssSup f rays).toReal, ENNReal.toReal_nonneg, ?_⟩
  have h : eLpNormEssSup f rays ≠ ⊤ := by
    rw [← eLpNorm_exponent_top hf.reg.aestronglyMeasurable]
    exact hf.reg.ne
  filter_upwards [ae_le_eLpNormEssSup (f := f)] with x hx
  exact (le_abs_self _).trans (by simpa using ENNReal.toReal_mono h hx)

lemma integrable (hf : Frame f) : Integrable f rays := by
  obtain ⟨a,b,h⟩ := hf.support
  let S : Set Xi := Set.univ ×ˢ Set.Icc a b
  have hs : MeasurableSet S := .prod .univ measurableSet_Icc
  have hfin : rays S < ⊤ := by
    rw [rays, Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top ..) measure_Icc_lt_top
  have := Fact.mk hfin
  have hi : IntegrableOn f S rays := (hf.reg.restrict S).integrable le_top
  refine (hi.integrable_indicator hs).congr ?_
  filter_upwards [h] with x hx
  by_cases e : f x = 0
  · simp [Set.indicator, e]
  exact Set.indicator_of_mem (show x ∈ S from ⟨trivial,hx e⟩) _

include p

lemma congr (hf : Frame f) (e : f =ᵐ[rays] g) : F f = F g :=
  let hg := hf.congr e
  le_antisymm (p.mono hf hg e.le) (p.mono hg hf e.symm.le)

lemma split (hf : Frame f) {S} (hs : MeasurableSet S) :
    F f = F (S.indicator f) ⊔ F (Sᶜ.indicator f) := by
  rw [← p.sup (hf.indicator hs) (hf.indicator hs.compl)]
  apply p.congr hf
  filter_upwards [hf.nonneg] with x hx
  by_cases e : x ∈ S <;> simp [e,hx]

variable [Echo.Caliper B.geo]

lemma zero : F 0 = ⊥ := by
  apply ext; intro _ _ _ i
  have k := (p.scale frame_zero).bound i
  simp only [Pi.zero_apply] at k; rw [integral_zero, mul_zero] at k
  exact Echo.len_eq_zero.mp (le_antisymm k (Echo.len_nn _))

lemma split_disjoint (hf : Frame f) {S} (hs : MeasurableSet S) (h : (F f).Seen j) :
    Disjoint ((F (S.indicator f)).run j) ((F (Sᶜ.indicator f)).run j) := by
  have a := (p.scale (hf.indicator hs)).bound j
  have b := (p.scale (hf.indicator hs.compl)).bound j
  have k := (p.scale hf).size h
  apply disjoint_iff.mpr
  apply Echo.len_eq_zero.mp
  refine le_antisymm ?_ (Echo.len_nn _)
  have le := add_le_add a b
  unfold size at k le
  rw [← mul_add, integral_indicator hs, integral_indicator hs.compl,
    integral_add_compl hs (integrable hf), ← k, ← Echo.valuation,
    ← run_sup, ← p.split hf hs] at le
  exact (add_le_iff_nonpos_right _).mp le

lemma drop (hf : Frame f) {t : ℝ} (ht : 0 ≤ t) :
    (F f).drop t = F (MT.peel t f) := by
  apply ext; intro _ _ _ i
  rw [run_drop _ _ ht]
  exact p.peel hf ht i

variable [Echo.MeterAPI B]

omit [Echo.Caliper B.geo] in
lemma bound (hf : Frame f) {t : ℝ} (ht : 0 ≤ t) (htop : TopLE f t) :
    ((F f).run j).Bound t :=
  ((p.lit hf MeasurableSet.univ ht (by simpa [TopLE,patch] using htop)) j).facts.bound

lemma trim (hf : Frame f) (hg : Frame g) {t : ℝ} (ht : 0 ≤ t)
    (e : ∀ᵐ x ∂rays, g x = min (f x) t)
    (hp : Frame (MT.peel t f)) (s : (F f).Seen j) :
    (F g).run j = ((F f).run j).trim t := by
  have le := p.mono hg hf (e.mono fun x hx => hx.trans_le (min_le_left ..))
  apply Echo.eq_of_le_len (Echo.le_trim (le _) (p.bound hg ht
    (e.mono fun x hx => hx.trans_le (min_le_right ..))))
  have lep : F (MT.peel t f) ≤ F f := p.mono hp hf (hf.nonneg.mono fun x hx =>
    max_le (sub_le_self _ ht) hx)
  have ident : g + MT.peel t f =ᵐ[rays] f := by
    filter_upwards [e] with x hx
    rw [Pi.add_apply, hx, MT.peel]
    cases le_total (f x) t with
    | inl h => rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), add_zero]
    | inr h => rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]
  have a := Echo.Cuts.split ((F f).run j) ht
  have b := (p.scale hp).size (s.down lep)
  have c := (p.scale hg).size (s.down le)
  have d' := (p.scale hf).size s
  have peelEq : ((F f).run j).drop t = (F (MT.peel t f)).run j :=
    p.peel hf ht j
  unfold size at b c d'
  rw [peelEq,b,d',← integral_congr_ae ident,integral_add' (integrable hg) (integrable hp)] at a
  linarith

end Panel
end OAI.NumberTheory.Langlands.WeightMonodromy.Vox
