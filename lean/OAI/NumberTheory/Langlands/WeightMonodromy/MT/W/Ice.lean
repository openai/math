module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Origin
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Frozen
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bilinear

/-!
# Cooling-scale laws

Transfer via uniform series, then apply the semantic
sector-product theorem afresh (rather than trying to lift Models).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open ArithmeticGeometry.Langlands

open EN


open Analysis.Langlands.Square Filter

variable {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B]
    (H : Hub B p) (Z : Zoom B.geo) {n l : ℕ} {f : Image}

def icePlain : Plain.SetUp (zoomBank B Z) p :=
  ⟨fun A => freeze Z (H.w A)⟩

def ice : Optic (zoomBank B Z) p .zoom where
  plain := (icePlain H Z).w
  stack A l := freeze Z (H.baseOptic.stack A l)

section
variable {R : Type} [CommRing R] [Finite R]

lemma cross_iff (x y z : Probe B R) :
    Cross x y z ↔ Sees z (x.state ⊗ₑ y.state) (fun c => c.1 * c.2) := by
  refine ⟨fun h => by_read (x.pair y) z _ fun m f k => ?_,
    fun h _ _ _ => Model.Read.bilin (· * ·) add_mul mul_add h⟩
  obtain ⟨a,b⟩ := (Model.read_pair (x := fun i => (f i).1) (y := fun i => (f i).2)).mp k
  exact h m a b

lemma ice_cash [Basis (zoomBank B Z)]
    {w b : ℝ} {W : Image → Probe B R} {k}
    (glass : Glass B k (Fits .base w b) W) (hb : 0 < b)
    (c : Cash (Fits .base w b) W) :
    Cash (B := zoomBank B Z) (Fits .zoom w b) (freeze Z W) := by
  intro _ _ _ _ _ _ C f g h
  erw [cross_iff]
  refine (frozen Z glass hb h).sees (zoom_tens (frozen Z glass hb f).rep
    (frozen Z glass hb g).rep) ?_
  filter_upwards [f.tiny hb,g.tiny hb,h.tiny hb] with i x y z
  have e := c (C.scale (Zoom.t_pos i))
  rw [Plan.scale_f,Plan.scale_g,Plan.scale_h] at e
  exact (cross_iff ..).mp (e x y z)

end

lemma series_plain {A : Sample p n} (hn : 0 < n) (hf : OFit .zoom A f) :
    Series Z (fun i => H.baseOptic.plain A (Zoom.t i • f)) ((ice H Z).plain A f) :=
  frozen Z (H.law.glass A) (depthBudget_pos p hn) hf

variable [EmMetricTheorem] [TapAPI B]

lemma series_stack {A : Sample p 1} (hf : WFit .zoom A l f) :
    Series Z (fun i => H.baseOptic.stack A l (Zoom.t i • f)) ((ice H Z).stack A l f) :=
  frozen Z (H.stack_glass l A) (stackBudget_pos ..) hf

variable [Basis (zoomBank B Z)] [TapAPI (zoomBank B Z)] [UltraResults] [MeltAPI]

lemma ice_laws (s : Plain.Law (icePlain H Z) .zoom) :
    (ice H Z).Laws := by
  have : Control Z.geo := Z.ul.control
  have : Split Z.geo := Z.ul.split
  have cash {n} (hn : 0 < n) (A : Sample p n) :
      Cash (OFit .zoom A) ((icePlain H Z).w A) :=
    ice_cash Z (H.law.glass A) (depthBudget_pos p hn) (H.plain_cash A)
  have glass l A : Glass (zoomBank B Z) l (WFit .zoom A l) ((ice H Z).stack A l) :=
    frozen_glass Z (H.stack_glass l A) (stackBudget_pos ..)
  have incl {A D} (h : A ≤ D) l {f} (hf : WFit .zoom A l f) :
      Pulls ((ice H Z).stack A l f) ((ice H Z).stack D l f) (Stack.map p l (Sample.incl h)) :=
    (series_stack H Z hf).pulls (series_stack H Z (hf.incl h))
      (Stack.map p l (Sample.incl h)).toAddMonoidHom
      ((hf.tiny (stackBudget_pos ..)).mono fun _ => H.base_laws.stack_incl h l)
  refine {
    glass_plain := s.glass
    plain_reduce := plain_reduce s
    plain_frob := ?_
    plain_spend := plain_spend s
    plain_product := ?_
    glass_stack A l := glass l A
    stack_incl := incl
    stack_trunc A _ _ h _ hf := (series_stack H Z (hf.truncate h)).sees (series_stack H Z hf).rep
      ((hf.tiny (stackBudget_pos ..)).mono fun _ => H.base_laws.stack_trunc A h)
    stack_head A _ hf := (series_stack H Z hf).pulls
      (series_plain H Z Nat.zero_lt_one ((wFit_one A).mp hf))
      (Stack.head Nat.zero_lt_one).toAddMonoidHom
      ((hf.tiny (stackBudget_pos ..)).mono fun _ => H.base_laws.stack_head A)
    stack_shift A _ _ h _ hf := (series_stack H Z (hf.shift h)).pulls
      (series_stack H Z hf) (Stack.shift h)
      ((hf.tiny (stackBudget_pos ..)).mono fun _ => H.base_laws.stack_shift A h)
    stack_thicken A _ _ h _ hf := (series_stack H Z (hf.truncate h)).pulls
      (series_stack H Z hf) (Stack.thicken h)
      ((hf.tiny (stackBudget_pos ..)).mono fun _ => H.base_laws.stack_thicken A h)
    stack_frob A l j _ hf := (series_stack H Z (hf.frob j)).pulls
      (series_stack H Z hf) (Stack.map p l (iterateFrobenius A p j)).toAddMonoidHom
      ((hf.tiny (stackBudget_pos ..)).mono fun _ => H.base_laws.stack_frob A l j)
    stack_stable A l c _ hf := (series_stack H Z hf).sees (series_stack H Z hf).rep
      ((hf.tiny (stackBudget_pos ..)).mono fun _ => H.base_laws.stack_stable A l c)
    stack_spend := ?_
    stack_product A l := stack_mul l (glass l)
      (fun D => ice_cash Z (H.stack_glass l D) (stackBudget_pos ..) (H.stack_cash l D))
      (fun h => incl h l) A
    stack_ghost := ?_ }
  · intro n hn A j f hf
    have k (D : Sample p 1) (cf : OFit .zoom D f) :=
      (series_plain H Z Nat.zero_lt_one (cf.frob j)).pulls
        (series_plain H Z Nat.zero_lt_one cf) (Origin.fro D j)
        ((cf.tiny (depthBudget_pos p Nat.zero_lt_one)).mono fun _ =>
          H.base_laws.plain_frob le_rfl D j)
    interval_cases n
    · exact Origin.frob s hf j k
    exact k A hf
  · intro n
    refine plain_mul s n ?_
    cases n with
    | zero => exact fun _ => Origin.cash s (cash Nat.zero_lt_one)
    | succ n => exact cash (by omega)
  · intro A l c a d ha hd f hf
    have hd0 : 0 ≤ d := by
      rw [← pRad_le_pRad (p := p),← hd.norm_eq,pRad_zero]
      exact a.prop
    exact (frozen_spend Z (H.stack_glass l A) (stackBudget_pos ..) hf hd0).pulls
      (series_stack H Z hf) (times (Stack.teich p l c))
      ((hf.tiny (stackBudget_pos ..)).mono fun _ => H.base_laws.stack_spend A l c a d ha hd)
  · intro l j hl hj A C r hr f hf hg
    refine (series_plain H Z hl hf).sees (series_stack H Z hg).rep ?_
    filter_upwards [hf.tiny (depthBudget_pos p hl),hg.tiny (stackBudget_pos p l)] with i a b
    exact H.base_laws.stack_ghost hl hj A C r hr a b

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
