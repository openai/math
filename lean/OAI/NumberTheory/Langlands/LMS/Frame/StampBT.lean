module

public import OAI.NumberTheory.Langlands.LMS.Frame.Stamp

/-! # BT structure on spectator stamps -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Frame

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C}
  {A D E : Row C} {x y : S (A * D)}

theorem Match.rk_eq {y : S (A * E)} (h : Match x y) : rk x = rk y := by
  simpa [again, rename, more, pad, S.rk_mul] using congrArg rk h

theorem Match.sup {x' y' : S (A * E)} (h : Match x x') (k : Match y y') :
    Match (x ⊔ y) (x' ⊔ y') := by
  simp only [Match, again, rename, more, pad, S.mul_sup_left, S.act_sup] at *
  rw [h, k]

theorem Match.inf {x' y' : S (A * E)} (h : Match x x') (k : Match y y') :
    Match (x ⊓ y) (x' ⊓ y') := by
  simp only [Match, again, rename, more, pad, S.mul_inf_left, S.act_inf] at *
  rw [h, k]

theorem Match.shift {y : S (A * E)} (h : Match x y) (t : ℝ) :
    Match (shift x t) (shift y t) := by
  simp only [Match, again, rename, more, pad, S.shift_mul, S.act_shift] at *
  rw [h]

namespace Stamp

variable {X Y : Stamp S A}

def join : Stamp S A → Stamp S A → Stamp S A := binary (· ⊔ ·)
def meet : Stamp S A → Stamp S A → Stamp S A := binary (· ⊓ ·)
def slide (X : Stamp S A) (t : ℝ) := unary (shift · t) X

def grade (X : Stamp S A) : ℝ := rk X.single.choose_spec.choose

theorem Rep.grade_eq (h : X.Rep x) : X.grade = rk x :=
  (X.single.choose_spec.choose_spec.agree h).rk_eq

instance : LE (Stamp S A) := ⟨fun X Y => X.join Y = Y⟩

variable [Rules S]

theorem Rep.join (h : X.Rep x) (k : Y.Rep y) :
    (X.join Y).Rep (x ⊔ y) := h.binary (· ⊔ ·) k (fun a b => a.sup b)

theorem Rep.meet (h : X.Rep x) (k : Y.Rep y) :
    (X.meet Y).Rep (x ⊓ y) := h.binary (· ⊓ ·) k (fun a b => a.inf b)

theorem Rep.slide (h : X.Rep x) (t : ℝ) :
    (X.slide t).Rep (shift x t) := h.unary (shift · t) (fun a => a.shift t)

theorem Rep.le_iff (h : X.Rep x) (k : Y.Rep y) :
    X ≤ Y ↔ x ≤ y := ((h.join k).eq_iff k).trans sup_eq_right

instance : Lattice (Stamp S A) where
  le_refl X := by
    obtain ⟨D,x,h⟩ := X.single
    exact (h.le_iff h).mpr le_rfl
  le_antisymm X Y := by
    obtain ⟨D,x,y,h,k⟩ := X.two Y
    rw [h.le_iff k, k.le_iff h, h.eq_iff k]
    exact le_antisymm
  le_trans X Y Z := by
    obtain ⟨D,x,y,z,h,k,g⟩ := X.three Y Z
    rw [h.le_iff k, k.le_iff g, h.le_iff g]
    exact le_trans
  sup := join
  inf := meet
  le_sup_left X Y := by
    obtain ⟨D,x,y,h,k⟩ := X.two Y
    exact (h.le_iff (h.join k)).mpr le_sup_left
  le_sup_right X Y := by
    obtain ⟨D,x,y,h,k⟩ := X.two Y
    exact (k.le_iff (h.join k)).mpr le_sup_right
  sup_le X Y Z := by
    obtain ⟨D,x,y,z,h,k,g⟩ := X.three Y Z
    rw [h.le_iff g, k.le_iff g, (h.join k).le_iff g]
    exact sup_le
  inf_le_left X Y := by
    obtain ⟨D,x,y,h,k⟩ := X.two Y
    exact ((h.meet k).le_iff h).mpr inf_le_left
  inf_le_right X Y := by
    obtain ⟨D,x,y,h,k⟩ := X.two Y
    exact ((h.meet k).le_iff k).mpr inf_le_right
  le_inf X Y Z := by
    obtain ⟨D,x,y,z,h,k,g⟩ := X.three Y Z
    rw [h.le_iff k, h.le_iff g, h.le_iff (k.meet g)]
    exact le_inf

theorem Rep.sup (h : X.Rep x) (k : Y.Rep y) : (X ⊔ Y).Rep (x ⊔ y) := h.join k
theorem Rep.inf (h : X.Rep x) (k : Y.Rep y) : (X ⊓ Y).Rep (x ⊓ y) := h.meet k

theorem Rep.lt_iff (h : X.Rep x) (k : Y.Rep y) : X < Y ↔ x < y := by
  rw [lt_iff_le_not_ge, h.le_iff k, k.le_iff h, ← lt_iff_le_not_ge]

instance : Ranked (Stamp S A) where
  rk := grade
  rk_strictMono := by
    intro X Y
    obtain ⟨D,x,y,h,k⟩ := X.two Y
    rw [h.lt_iff k, h.grade_eq, k.grade_eq]
    exact fun p => Ranked.rk_strictMono p
  rk_sup_add_rk_inf X Y := by
    obtain ⟨D,x,y,h,k⟩ := X.two Y
    rw [(h.sup k).grade_eq, (h.inf k).grade_eq, h.grade_eq, k.grade_eq]
    exact Ranked.rk_sup_add_rk_inf x y

theorem Rep.rk_eq (h : X.Rep x) : rk X = rk x := h.grade_eq

theorem Rep.gap_eq (h : X.Rep x) (k : Y.Rep y) : gap X Y = gap x y := by
  rw [gap, gap, h.rk_eq, (h.inf k).rk_eq]

instance : BT (Stamp S A) where
  mass := 1
  mass_nonneg := zero_le_one
  shift := slide
  shift_zero X := by
    obtain ⟨D,x,h⟩ := X.single
    exact ((h.slide 0).eq_iff h).mpr (shift_zero _)
  shift_shift X s t := by
    obtain ⟨D,x,h⟩ := X.single
    exact (((h.slide s).slide t).eq_iff (h.slide _)).mpr (shift_shift ..)
  shift_mono {X Y s t} := by
    obtain ⟨D,x,y,h,k⟩ := X.two Y
    rw [h.le_iff k, (h.slide _).le_iff (k.slide _)]
    exact shift_mono
  rk_shift X t := by
    obtain ⟨D,x,h⟩ := X.single
    rw [(h.slide t).rk_eq, h.rk_eq, rk_shift, S.mass]
  integrable_gap X Y := by
    obtain ⟨D,x,y,h,k⟩ := X.two Y
    simp_rw [k.gap_eq (h.slide _)]
    exact BT.integrable_gap x y

theorem Rep.shift (h : X.Rep x) (t : ℝ) : (shift X t).Rep (shift x t) := h.slide t

instance : MetricSpace (Stamp S A) := BT.metricSpace _

instance : BTMetric (Stamp S A) := ⟨fun _ _ => rfl⟩

theorem Rep.dist_eq (h : X.Rep x) (k : Y.Rep y) : dist X Y = dist x y := by
  rw [dist_eq_d₂, dist_eq_d₂]
  simp_rw [d₂, h.gap_eq (k.shift _), k.gap_eq (h.shift _)]

end Stamp
end OAI.NumberTheory.Langlands.LMS.Frame
