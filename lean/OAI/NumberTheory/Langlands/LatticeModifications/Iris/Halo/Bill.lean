module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Rect
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Sight

/-!
# Paying on patches

Lifts a tariff to patches. Good tariffs give payments in the thick range,
allowing lossless cancellation below them. In particular for fees restricted
to two heights, the effect of peel within a paid lane is given exactly by
scalar subtraction.
-/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
open Filter
open scoped Ac Topology

variable {I : Type} {d : Desk I}
variable {Z T : Type}

theorem fair (H : ℝ) {f : Fee Z} (h : ∀ z, f z ∈ Set.Icc 0 H) : Fair f :=
  ⟨fun z => (h z).1, H, fun z => (h z).2⟩

theorem fair_zero : Fair (0 : Fee Z) := ⟨le_rfl, 0, fun _ => le_rfl⟩

theorem fair_add {f g : Fee Z} (hf : Fair f) (hg : Fair g) : Fair (f+g) := by
  obtain ⟨C,hC⟩ := hf.bounded
  obtain ⟨D,hD⟩ := hg.bounded
  exact ⟨fun z => add_nonneg (hf.nonneg z) (hg.nonneg z), C+D, fun z => add_le_add (hC z) (hD z)⟩

theorem fair_max {f g : Fee Z} (hf : Fair f) (hg : Fair g) : Fair (f ⊔ g) := by
  obtain ⟨C,hC⟩ := hf.bounded
  obtain ⟨D,hD⟩ := hg.bounded
  exact ⟨hf.nonneg.trans le_sup_left, C ⊔ D, fun z => sup_le_sup (hC z) (hD z)⟩

theorem fair_plus {f : Fee Z} (hf : Fair f) {t : ℝ} (ht : 0 ≤ t) : Fair (plus f t) :=
  fair_add hf (g := fun _ => t) ⟨fun _ => ht,t,fun _ => le_rfl⟩


theorem fair_pre {f : Fee Z} (hf : Fair f) (φ : T → Z) : Fair (f ∘ φ) := by
  obtain ⟨C,hC⟩ := hf.bounded
  exact ⟨fun _ => hf.nonneg _,C,fun _ => hC _⟩

theorem fair_toll {f : Fee Z} {g : Fee T} (hf : Fair f) (hg : Fair g) :
    Fair (Tariff.toll f g) :=
  fair_add (fair_pre hf Prod.fst) (fair_pre hg Prod.snd)

theorem fair_badge {t : ℝ} (ht : 0 ≤ t) (s : Z → Prop) : Fair (badge t s) := by
  apply fair t
  intro z
  unfold badge
  split
  · exact ⟨ht,le_rfl⟩
  · exact ⟨le_rfl,ht⟩

variable {X Y : Cord d} [Rich X] [Rich Y]

def buy (p : Tariff Z X) (f) := post X (p.pay f)
@[simp] theorem post_buy (p : Tariff Z X) (f) : post X (p.pay f) = buy p f := rfl

variable {p : Tariff Z X}

theorem bought (h : p.Good) : buy p 0 = ⊤ := (post_eq _).mpr h.zero

theorem expensive (h : p.Good) {f g} (hf : Fair f) (hg : Fair g) :
    buy p (f ⊔ g) = buy p f ⊓ buy p g := (post_eq _).mpr (h.max hf hg)

theorem dear (h : p.Good) {f g} (hf : Fair f) (hg : Fair g) (l : f ≤ g) :
    buy p g ≤ buy p f := by
  have e := expensive h hf hg
  rw [sup_eq_right.mpr l] at e
  exact e.trans_le inf_le_left


theorem dearer (h : p.Good) {f} (hf : Fair f) {t} (ht : 0 ≤ t) :
    buy p (plus f t) = lag t (buy p f) :=
  (post_eq _).mpr (h.add hf t ht)

theorem rich_fee (h : p.Good) {f} (hf : Fair f) : Thick (buy p f) := by
  obtain ⟨C,hC⟩ := hf.bounded
  have ht := le_sup_right (a := C) (b := 0)
  refine ⟨_,ht,?_⟩
  rw [←bought h, ←dearer h fair_zero ht]
  apply dear h hf (fair_plus fair_zero ht)
  intro z
  simp only [plus,Pi.zero_apply,zero_add]
  exact (hC z).trans le_sup_left

theorem peel_price (h : p.Good) {f g w} (hf : Fair f) (hg : Fair g)
    (hw : Fair w) {t} (ht : 0 ≤ t)
    (e : plus w t = plus f t ⊔ g) :
    buy p f ⊓ lift t (buy p g) = buy p w := by
  have i : lag t (buy p w) = lag t (buy p f) ⊓ buy p g := by
    rw [←dearer h hw ht,e,expensive h (fair_plus hf ht) hg,dearer h hf ht]
  apply le_antisymm
  · apply (rich_fee h hw).reflect ht
    rw [i]
    exact le_inf (lag_le inf_le_left) ((lag_gc ..).mpr inf_le_right)
  · exact le_inf ((rich_fee h hf).reflect ht (i.trans_le inf_le_left))
      ((lag_gc ..).mp (i.trans_le inf_le_right))


theorem peel_badge (h : p.Good) {v t} (ht : 0 ≤ t) (hv : t ≤ v) (s : Z → Prop) :
    lift t (buy p (badge v s)) = buy p (badge (v-t) s) := by
  have e := peel_price h fair_zero (fair_badge (ht.trans hv) s)
    (fair_badge (sub_nonneg.mpr hv) s) ht (by
      ext z
      simp only [plus,badge,Pi.sup_apply,Pi.zero_apply]
      split
      · rw [sub_add_cancel,zero_add,sup_eq_right.mpr hv]
      · rw [zero_add,sup_eq_left.mpr ht])
  rwa [bought h,top_inf_eq] at e

theorem badge_layer (h : p.Good) {v t} (ht : 0 ≤ t) (hv : t ≤ v) (s : Z → Prop) :
    toll ⊤ (buy p (badge v s) ⊔ lag t ⊤) =
      toll ⊤ (buy p (badge v s)) - toll ⊤ (buy p (badge (v-t) s)) := by
  rw [←peel_badge h ht hv, ←cutback,toll_sup (lag ..),sub_sub_cancel,sup_comm]


variable {M : Type} {g : Country Z M}

theorem bought_toll {q : Tariff T Y} {r : Tariff (Z × T) (X*Y)}
    (h : p.Equalizes q r) {f k} (hf : Fair f) (hk : Fair k) :
    buy r (Tariff.toll f k) = box (buy p f) (buy q k) :=
  ((post_eq _).mpr (h hf hk)).symm

theorem paid {x} (h : p.Root g x) {f} (hf : Fair f) {c} (hc : g.earns x f c) :
    toll ⊤ (buy p f) = d.bill c := h.price hf hc

variable {y t u : ℝ} {w : Country.Well Z}

theorem fair_well (hw : g.Filled w y t u) {a : ℝ} (ha : 0 ≤ a) : Fair (a • w.shape) :=
  fair (a*t) fun z => ⟨mul_nonneg ha (hw.range z).1,
    mul_le_mul_of_nonneg_left (hw.range z).2 ha⟩

theorem well_card (h : p.Satellite g y) (hw : g.Filled w y t u) (ht : 0 ≤ t)
    {a} (ha : a ∈ Set.Icc 0 u) :
    buy p (a • w.shape) = buy p (badge (a*t) w.region) := by
  have hw' := fair_well hw ha.1
  have hb := fair_badge (mul_nonneg ha.1 ht) w.region
  refine le_antisymm (dear h.toGood hb hw' ?_) (h.covers hb hw' (hw.covers a ha))
  intro z
  simp only [badge,Pi.smul_apply,smul_eq_mul]
  split
  · rw [hw.peak z ‹_›]
  · exact hw'.nonneg _


def vol (g : Country Z M) (w : Country.Well Z) (t a : ℝ) :=
  w.ρ * t * a^(g.dim+1) / (g.dim+1 : ℝ)

theorem volume (h : p.Satellite g y) (hw : g.Filled w y t u) (ht : 0 < t)
    {a} (ha : a ∈ Set.Icc 0 u) :
    toll ⊤ (buy p (badge (a*t) w.region)) = d.bill (vol g w t a) := by
  rw [←well_card h hw ht.le ha]
  exact paid h.toRoot (fair_well hw ha.1) (hw.earns a ha)

theorem balance (h : p.Satellite g y) (hw : g.Filled w y t u) (ht : 0 < t)
    {b} (hb : 0 ≤ b) (hu : b ≤ u*t) :
    toll ⊤ (buy p (badge (u*t) w.region) ⊔ lag b ⊤) =
      d.bill (vol g w t u - vol g w t (u-b/t)) := by
  have hb' := div_nonneg hb ht.le
  have hu' := (div_le_iff₀ ht).mpr hu
  rw [badge_layer h.toGood hb hu, volume h hw ht (a := u) ⟨hb'.trans hu',le_rfl⟩,
    show u*t-b = (u-b/t)*t by rw [sub_mul,div_mul_cancel₀ _ ht.ne'],
    volume h hw ht ⟨sub_nonneg.mpr hu', sub_le_self _ hb'⟩, map_sub]


private theorem slope {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    (n+1 : ℝ)*x^n*(y-x) ≤ y^(n+1)-x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    calc
      _ ≤ (n+1 : ℝ)*x^n*(y-x)*y + x^(n+1)*(y-x) := by
        rw [←sub_nonneg]
        convert show 0 ≤ (n+1 : ℝ)*x^n*(y-x)^2 by positivity using 1
        ring
      _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_right ih hy) le_rfl).trans_eq (by ring)

theorem volume_rise (hw : g.Filled w y t u) (ht : 0 < t) {x z b : ℝ}
    (hx : 0 ≤ x) (hz : 0 ≤ z) (h : z - x = b/t) :
    w.ρ * x^g.dim * b ≤ vol g w t z - vol g w t x := by
  have e := slope hx hz g.dim
  rw [h] at e
  have pos : (0:ℝ) < g.dim + 1 := by positivity
  rw [vol,vol,←sub_div,←mul_sub]
  apply (le_div_iff₀ pos).mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (mul_nonneg hw.nonneg ht.le))
  exact le_of_eq (by field_simp)

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
