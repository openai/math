module

public import OAI.NumberTheory.Langlands.Backdrop
public import OAI.AlgebraicGeometry.Langlands.CFF.FunctionField.PerfectPlaces
public import OAI.NumberTheory.Langlands.TeichMul

/-!
# Tempered Laurent coefficients on the curve
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Weather

open AlgebraicGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt AG Filter

variable (p : ℕ) [Fact p.Prime]
  {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
  (D : CFF.FunctionField k)

local notation "L" => Laurent p D.Generic

def onRing (B : Subalgebra k D.Generic) : Subring L :=
  (Laurent.map B.val.toRingHom).range

variable {p D}

section

variable (B : Subalgebra k D.Generic)
  [PerfectRing B p] [ZeroCast B p]

lemma onRing_inj : Function.Injective (Laurent.map (p := p) B.val.toRingHom) := by
  intro x y h
  apply Laurent.ext_digit; intro i; apply Subtype.ext
  have := congrArg (Laurent.digit · i) h
  rw [Laurent.digit_map,Laurent.digit_map] at this
  exact this

lemma onRing_iff {x : L} : x ∈ onRing p D B ↔ ∀ i, x.digit i ∈ B := by
  constructor
  · rintro ⟨x,rfl⟩ i
    rw [Laurent.digit_map]
    exact (x.digit i).2
  · intro h
    obtain ⟨a,ha⟩ := x.exists_fil
    obtain ⟨y,hy⟩ := Laurent.exists_digit (p := p)
      (fun i => (⟨x.digit i,h i⟩ : B)) ⟨a,fun i hi => Subtype.ext (ha i hi)⟩
    refine ⟨y,?_⟩
    apply Laurent.ext_digit; intro i
    rw [Laurent.digit_map,hy]
    rfl

end

variable (p D)

abbrev regular (w : D.Places) := onRing p D (D.localRing w)
abbrev outside (T : Set D.Places) := onRing p D (D.reg T)

variable {p D} {w : D.Places} {x : Laurent p D.Generic}

lemma regular_iff : x ∈ regular p D w ↔ ∀ i, 0 ≤ D.ord w (x.digit i) := by
  simp only [regular,onRing_iff,D.mem_localRing]

lemma outside_iff {T} : x ∈ outside p D T ↔ ∀ v ∉ T, x ∈ regular p D v := by
  simp only [regular,outside,onRing_iff,D.mem_reg]
  exact ⟨fun h v hv i => h i v hv, fun h i v hv => h v hv i⟩

lemma teich_regular {a} (ha : a ∈ D.localRing w) :
    Laurent.teich p a ∈ regular p D w := by
  rw [regular,onRing_iff]; intro i
  rw [Laurent.digit_teich]; split
  · exact ha
  · exact zero_mem _

def Localized (w : D.Places) (x : L) : Prop :=
  ∃ a ∈ D.localRing w, a ≠ 0 ∧ Laurent.teich p a * x ∈ regular p D w

omit [CharP k p] in
lemma inv_p_regular (w : D.Places) :
    ((Laurent.pu p D.Generic)⁻¹).val ∈ regular p D w := by
  have h : Units.map (Laurent.map (D.localRing w).val.toRingHom).toMonoidHom
      (Laurent.pu p _) = Laurent.pu p D.Generic :=
    Units.ext (map_natCast (Laurent.map (p := p) (D.localRing w).val.toRingHom) p)
  rw [← h,← map_inv]; exact ⟨_,rfl⟩

lemma localized_iff :
    Localized w x ↔ ∃ c, ∀ i, c ≤ D.ord w (x.digit i) := by
  constructor
  · rintro ⟨a,ha,h0,h⟩
    refine ⟨-D.ord w a, fun i => ?_⟩
    by_cases hz : x.digit i = 0
    · simpa [hz] using (D.mem_localRing w).mp ha
    · have := regular_iff.mp h i
      rw [Laurent.digit_teich_mul,D.ord_mul w h0 hz] at this
      linarith
  · rintro ⟨c,hc⟩
    obtain ⟨n,hn⟩ := exists_nat_ge (-c)
    let a := D.incl w.param ^ n
    have ha : D.ord w a = n := by simp [a,D.ord_pow]
    have h0 : a ≠ 0 := pow_ne_zero _ ((map_ne_zero D.incl).mpr w.coe_param_ne_zero)
    exact ⟨a,(D.mem_localRing w).mpr (by rw [ha]; positivity),h0,regular_iff.mpr fun i => by
      rw [Laurent.digit_teich_mul]
      by_cases hz : x.digit i = 0
      · simp [hz]
      · rw [D.ord_mul w h0 hz,ha]; linarith [hc i]⟩

def temper (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
    (D : CFF.FunctionField k) : Subring (Laurent p D.Generic) where
  carrier := {x | x.Temper D}
  zero_mem' w := ⟨0,by simp⟩
  one_mem' w := ⟨0,regular_iff.mp (one_mem _)⟩
  add_mem' {x y} hx hy w := localized_iff.mp (by
    obtain ⟨a,ha,a0,hx⟩ := localized_iff.mpr (hx w)
    obtain ⟨b,hb,b0,hy⟩ := localized_iff.mpr (hy w)
    refine ⟨a*b,mul_mem ha hb,mul_ne_zero a0 b0,?_⟩
    rw [map_mul,mul_add,mul_assoc,mul_left_comm,mul_assoc]
    exact add_mem (mul_mem (teich_regular hb) hx) (mul_mem (teich_regular ha) hy))
  mul_mem' {x y} hx hy w := localized_iff.mp (by
    obtain ⟨a,ha,a0,hx⟩ := localized_iff.mpr (hx w)
    obtain ⟨b,hb,b0,hy⟩ := localized_iff.mpr (hy w)
    exact ⟨a*b,mul_mem ha hb,mul_ne_zero a0 b0,by rw [map_mul,mul_mul_mul_comm]; exact mul_mem hx hy⟩)
  neg_mem' hx w := localized_iff.mp (by
    obtain ⟨a,ha,a0,hx⟩ := localized_iff.mpr (hx w)
    exact ⟨a,ha,a0,by rw [mul_neg]; exact neg_mem hx⟩)

variable (p D) in
/-- Tempered, regular at the chosen place and cofinitely many places. -/
def fair (w : D.Places) : Subring L where
  carrier := {x | x ∈ temper p D ∧ x ∈ regular p D w ∧ ∀ᶠ v in cofinite, x ∈ regular p D v}
  zero_mem' := ⟨zero_mem _,zero_mem _,.of_forall fun _ => zero_mem _⟩
  one_mem' := ⟨one_mem _,one_mem _,.of_forall fun _ => one_mem _⟩
  add_mem' hx hy := ⟨add_mem hx.1 hy.1, add_mem hx.2.1 hy.2.1, hx.2.2.mp
    (hy.2.2.mono fun _ b a => add_mem a b)⟩
  mul_mem' hx hy := ⟨mul_mem hx.1 hy.1, mul_mem hx.2.1 hy.2.1, hx.2.2.mp
    (hy.2.2.mono fun _ b a => mul_mem a b)⟩
  neg_mem' hx := ⟨neg_mem hx.1,neg_mem hx.2.1,hx.2.2.mono fun _ => neg_mem⟩

lemma fair_iff : x ∈ fair p D w ↔
    x ∈ temper p D ∧ x ∈ regular p D w ∧ ∀ᶠ v in cofinite, x ∈ regular p D v := .rfl

variable (p D) in
abbrev clearDay : Subring L := outside p D ∅

lemma clearDay_iff : x ∈ clearDay p D ↔ ∀ v, x ∈ regular p D v := by
  simp [clearDay,outside_iff]

lemma clearDay_noPole : x ∈ clearDay p D ↔ x.NoPole D := by
  rw [clearDay_iff]; exact forall_congr' fun _ => regular_iff

lemma inv_p_clearDay : ((Laurent.pu p D.Generic)⁻¹).val ∈ clearDay p D :=
  clearDay_iff.mpr inv_p_regular

lemma clearDay_le_fair : clearDay p D ≤ fair p D w := by
  intro x h
  rw [clearDay_iff] at h
  exact ⟨fun v => ⟨0,regular_iff.mp (h v)⟩, h _, .of_forall h⟩

lemma teich_fair {a} (ha : a ∈ D.localRing w) :
    Laurent.teich p a ∈ fair p D w := by
  refine ⟨fun v => ⟨min (D.ord v a) 0,fun i => ?_⟩, teich_regular ha,
    (D.regular_cofinite a).mono fun _ => teich_regular⟩
  rw [Laurent.digit_teich]
  split
  · exact min_le_left ..
  · rw [D.ord_zero]; exact min_le_right ..

lemma frob_regular (hx : x ∈ regular p D w) : Laurent.frob x ∈ regular p D w := by
  rw [regular_iff] at *
  intro i
  rw [Laurent.digit_frob,D.ord_pow]
  exact mul_nonneg (Nat.cast_nonneg _) (hx i)

lemma frob_fair (hx : x ∈ fair p D w) : Laurent.frob x ∈ fair p D w := by
  refine ⟨fun v => ?_, frob_regular hx.2.1, hx.2.2.mono fun _ => frob_regular⟩
  obtain ⟨c,hc⟩ := hx.1 v
  exact ⟨p*c, fun i => by rw [Laurent.digit_frob,D.ord_pow]; gcongr; exact hc i⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Weather
