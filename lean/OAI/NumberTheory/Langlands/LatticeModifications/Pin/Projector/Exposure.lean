module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Projector
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Raster
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Normal
import OAI.NumberTheory.Langlands.Fr.Valuation
import OAI.NumberTheory.Langlands.Witt.FrameZPow

/-!
# Exposing a rank-one step after clock turn
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin.Projector

open ArithmeticGeometry.Langlands

open Digit Matrix Fr FieldSetup
open Coil

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "A" => AinfC p
local notation "R" => FrameC p

variable (k : ℤ)

lemma turn_integral (a : A) :
    Coil.turn p k (algebraMap A R a) = algebraMap A R (boxPhi p k a) := by
  rw [boxPhi_eq]
  exact Witt.Frame.frob_zpow_algebraMap ..

lemma alpha (t : StringTag p) :
    algebraMap A R (boxPhi p k t.α) = ft p k t.z := by
  rw [ft_val, Tag.z_val, turn_integral]

lemma ord (t : StringTag p) :
    Fr.ord (ft p k t.z).val = 1 := by
  obtain ⟨d,hd,h⟩ := mist_tag t
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
  have ha := near_red ((near_ft_iff k).mpr (mist_iff.mp h))
    (mul_pos (zpow_pos hp _) hd)
  rw [ft_pTag, pTag_val] at ha
  rw [← Fr.ord_p (p := p.val)]
  simp only [Fr.ord, ha]

lemma twist_inside (m : GL ι A) :
    twist p k (inside m) =
      inside (GeneralLinearGroup.map (boxPhi p k).toRingHom m) := by
  ext
  exact turn_integral ..

lemma deck_twist_inside (f : Fr p ι) (m : GL ι A) :
    deck (twist p k (f * inside m)) = deck (twist p k f) := by
  rw [map_mul, twist_inside, deck_inside]

lemma deck_sub {x y : Fr p ι} (h : deck x ≤ deck y) (d) :
    SubAt d x y := by
  intro i j
  obtain ⟨a,ha⟩ := deck_le_deck_iff.mp h i j
  exact ⟨a,by rw [ha, sub_self]; exact zero_mem _⟩

lemma twist_iris (i : ι) (z : Rˣ) :
    twist p k (iris i z) = iris i (ft p k z) := by
  ext j l
  change Coil.turn p k
    ((Matrix.diagonal fun j => (if i = j then z⁻¹ else 1).val) j l) =
    (Matrix.diagonal fun j => (if i = j then (ft p k z)⁻¹ else 1).val) j l
  simp only [diagonal_apply, ← map_inv]
  split_ifs
  · rfl
  · exact map_one _
  · exact map_zero _

variable {n : ℕ} {E B : Type} [DecidableEq B] (L : Projector ι n E B)
local notation "G" => Gauge n E R

def negative (w : Fr p ι) (x y : G) :=
  twist p k (w * L.showBoth x y)

lemma deck_negative (w) {x x' y y' : G}
    (hx : Coset.mk A x = Coset.mk A x') (hy : Coset.mk A y = Coset.mk A y') :
    deck (L.negative k w x y) = deck (L.negative k w x' y') := by
  obtain ⟨a,rfl⟩ := Coset.mk_eq_mk.mp hx
  obtain ⟨b,rfl⟩ := Coset.mk_eq_mk.mp hy
  unfold negative
  rw [both_mul, ← mul_assoc, ← both_map]
  exact (deck_twist_inside ..).symm

lemma negative_diag (hr : L.s.rank = 1) (w) (x y : G) (z) :
    L.negative k w x (y * L.s.diag z) =
      L.negative k w x y * iris (L.slot L.pivot) (ft p k z) := by
  unfold negative
  rw [← twist_iris, ← map_mul, mul_assoc, ← L.both_iris hr, ← both_mul, mul_one]

lemma negative_congr (w) {x x' y y' : G} {d : ℝ}
    (hx : Gauge.Congr (ideal p d) x x') (hy : Gauge.Congr (ideal p d) y y') :
    Mate ((p : ℝ)^k * d) (L.negative k w x y) (L.negative k w x' y') := by
  simp only [Mate, negative, twist_subAt]
  apply Twin.mate
  refine (Twin.refl w).mul ?_
  rw [Twin, both_map,both_map,hx,hy]

def brush (a : L.s.UpperIdx → A) :=
  GeneralLinearGroup.map (boxPhi p k).toRingHom (L.showBoth 1 (L.s.upper a))

lemma negative_ink (w x y) (a : L.s.UpperIdx → A) :
    L.negative k w x (L.s.ink y a) =
      L.negative k w x y * inside (L.brush k a) := by
  unfold negative brush
  rw [← twist_inside, ← map_mul, inside, both_map, map_one,
    mul_assoc, ← both_mul, mul_one]
  rfl

variable (t : StringTag p) (r : L.s.UpperIdx) (w : Fr p ι) (x : Gauge n E (FrameC p))

def expose :=
  beam (L.slot L.pivot) (L.slot (L.axis r)) (ft p k t.z) (L.negative k w x x)

lemma exposure (hr : L.s.rank = 1) {f}
    (hx : deck f = deck (L.negative k w x (x * L.s.diag t.z))) :
    (L.expose k t r w x).Spot (ft p k t.z) f := by
  rw [L.negative_diag k hr] at hx
  exact spot _ _ _ _ (L.ports hr r).2 ⟨_,alpha k t⟩ (ord k t) hx

lemma expose_turn (hr : L.s.rank = 1) {f}
    {a : L.s.UpperIdx → A} {y} {D d : ℝ}
    (hx : deck f = deck (L.negative k w y (L.s.ink y a * L.s.diag t.z)))
    (hy : Gauge.Congr (ideal p d) x y)
    (hd : D ≤ (p : ℝ)^k * d)
    {q : ℚ} (hq : 0 ≤ q)
    {u : A} (ha : t.α ∣ a r - boxBracket p q * u)
    {exact : Prop} (hu : exact → IsUnit u) :
    (L.expose k t r w x).Turn f D ((p : ℝ)^k * (logP p * q)) exact := by
  let u' := if L.s.down then -u else u
  let q' := (p : ℚ)^k * q
  have he : (p : ℝ)^k * (logP p * q) = logP p * q' := by
    rw [mul_left_comm]; simp [q']
  rw [he]
  have hp : 0 < (p : ℚ) := by exact_mod_cast p.prop.pos
  refine Pin.turn _ _ _ _ (L.brush k a)
    (alpha k t) (ord k t) (L.ports hr r).2 ?_
    (mul_nonneg (zpow_pos hp k).le hq) (u := boxPhi p k u') ?_ ?_ ?_
  · intro i j hj
    change boxPhi p k ((L.showBoth _ _).val i j) = _
    rw [L.message hr _ _ _ hj]
    split <;> simp
  · change _ ∣ boxPhi p k ((L.showBoth _ _).val _ _) - _ * _
    rw [← boxPhi_boxBracket, ← map_mul, ← map_sub, L.axial hr]
    apply map_dvd
    unfold u'
    split
    · rwa [mul_neg, neg_sub_neg, ← neg_sub, dvd_neg]
    · exact ha
  · intro h
    apply IsUnit.map
    unfold u'
    split
    · exact (hu h).neg
    · exact hu h
  · rw [← L.negative_ink, ← L.negative_diag k hr]
    refine Mate.trans ⟨deck_sub hx.le D, deck_sub hx.ge D⟩ ?_
    exact (L.negative_congr k w hy.symm
      ((hy.symm.mul (.refl ..)).mul (.refl ..))).mono hd

end OAI.NumberTheory.Langlands.LatticeModifications.Pin.Projector
