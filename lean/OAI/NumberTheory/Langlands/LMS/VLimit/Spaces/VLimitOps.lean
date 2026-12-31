module

public import OAI.NumberTheory.Langlands.LMS.VLimit.Spaces.VLimitCore
public import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Constructing varying-row limits: operations
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS.VLimit.Spaces

section Estimates

variable {C : Ac} [Tensor C] [Rows C] {t : Bool} (S : LMS C t) {A B : Row C}

theorem rdist_act (e : A.Iso B) (x x' : S A) :
    rdist (S.act e x) (S.act e x') = rdist x x' := by
  simp [rdist]

theorem rdist_sum (h : A.Same B) (x x' : S A) (y y' : S B) :
    h.sum.dim * rdist (S.sum h x y) (S.sum h x' y') =
      A.dim * rdist x x' + B.dim * rdist y y' := by
  simp only [rdist, mul_add, S.gap_sum]
  exact add_add_add_comm ..

theorem rdist_sum_le (h : A.Same B) (x x' : S A) (y y' : S B) :
    rdist (S.sum h x y) (S.sum h x' y') ≤ rdist x x' + rdist y y' := by
  rw [← mul_le_mul_iff_right₀ h.sum.dim_pos, rdist_sum, Row.dim_sum, add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (rdist_nonneg ..)) A.dim_pos.le)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (rdist_nonneg ..)) B.dim_pos.le)

theorem rdist_mul_le (x x' : S A) (y y' : S B) :
    rdist (S.mul x y) (S.mul x' y') ≤ rdist x x' + rdist y y' := by
  simpa [rdist] using rdist_triangle (S.mul x y) (S.mul x' y) (S.mul x' y')

end Estimates

noncomputable section
open Filter

universe v
variable {ι : Type v} {u : Ultrafilter ι}
  {C : ι → Ac.{v}} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
  {D : Ac.{v}} [Tensor D] [Rows D]
  {t : Bool} {R : Row.Limit u C D} {S : ∀ i, LMS (C i) t}
  {a b c : ∀ i, Row (C i)} {A B E : Row D}

variable (K : Spaces R S)

theorem exists_act (e : A.Iso B) (p : K.space A) :
    ∃ q, ∀ {a b} {ha : R.Rep a A} (hb : R.Rep b B) {x}, (K.row ha).Rep x p →
      ∀ {y : ∀ i, S i (b i)},
      (∀ᶠ i in u, ∃ f : (a i).Iso (b i), R.Mark e i f ∧ (S i).act f (x i) = y i) →
      (K.row hb).Rep y q := by
  obtain ⟨a, ha⟩ := R.surj A
  obtain ⟨b, hb, f, hf⟩ := R.exists_iso ha e
  have hs : ∀ᶠ i in u, ∀ (x : S i (a i)) (_ : S i (a i)) y,
      (∃ g, R.Mark e i g ∧ (S i).act g x = y) → (S i).act (f i) x = y := by
    filter_upwards [R.ae_mark ha hb e, hf] with i hu hf
    rintro x _ y ⟨g, hg, rfl⟩
    rw [hu.unique hf hg]
  have hd i (x y : S i (a i)) :
      dist ((S i).act (f i) x) 0 ≤ dist x 0 + dist y 0 := by
    simpa only [← (S i).dist_act (f i) x 0, (S i).act_zero] using
      le_add_of_nonneg_right (a := dist x 0) (b := dist y 0) dist_nonneg
  obtain ⟨q, hq⟩ := K.descend ha ha hb p p
    (fun i _ _ _ x _ y => ∃ g, R.Mark e i g ∧ (S i).act g x = y)
    (fun i x _ => (S i).act (f i) x) hs hd
    (fun _ _ _ _ _ => (rdist_act ..).le.trans (le_add_of_nonneg_right (rdist_nonneg ..)))
  exact ⟨q, fun hb _ hx _ h => hq hb hx hx h⟩

def act (e : A.Iso B) (p : K.space A) := (K.exists_act e p).choose

theorem rep_act_ae {ha : R.Rep a A} (hb : R.Rep b B) {x z}
    (hx : (K.row ha).Rep x z) (e : A.Iso B) {y : ∀ i, S i (b i)}
    (he : ∀ᶠ i in u, ∃ f : (a i).Iso (b i), R.Mark e i f ∧ (S i).act f (x i) = y i) :
    (K.row hb).Rep y (K.act e z) :=
  (K.exists_act e z).choose_spec hb hx he

theorem rep_act {ha : R.Rep a A} (hb : R.Rep b B) {x z}
    (hx : (K.row ha).Rep x z) (e : A.Iso B) (f : ∀ i, (a i).Iso (b i))
    (he : ∀ᶠ i in u, R.Mark e i (f i)) :
    (K.row hb).Rep (fun i => (S i).act (f i) (x i)) (K.act e z) :=
  K.rep_act_ae hb hx e (he.mono fun i hi => ⟨f i, hi, rfl⟩)

theorem exists_sum (h : A.Same B) (p : K.space A) (q : K.space B) :
    ∃ z, ∀ {a b} {ha : R.Rep a A} {hb : R.Rep b B} {x y},
      (K.row ha).Rep x p → (K.row hb).Rep y q →
      ∀ g : ∀ i, (a i).Same (b i),
      (K.row (R.rep_sum ha hb h g)).Rep (fun i => (S i).sum (g i) (x i) (y i)) z := by
  obtain ⟨a, ha⟩ := R.surj A
  obtain ⟨b, hb, g⟩ := R.exists_same ha h
  have hd i x y : dist ((S i).sum (g i) x y) 0 ≤ dist x 0 + dist y 0 := by
    rw [← (S i).sum_zero_zero (g i)]
    exact ((S i).dist_sum_le ..).trans (max_le (le_add_of_nonneg_right dist_nonneg)
      (le_add_of_nonneg_left dist_nonneg))
  obtain ⟨z, hz⟩ := K.descend ha hb (R.rep_sum ha hb h g) p q
    (fun i _ _ _ x y w => ∀ g, (S i).sum g x y ≍ w)
    (fun i => (S i).sum (g i))
    (.of_forall fun i _ _ _ he => eq_of_heq (he (g i))) hd
    (fun _ _ _ _ _ => rdist_sum_le ..)
  exact ⟨z, fun hx hy _ => hz _ hx hy (.of_forall fun _ _ => HEq.rfl)⟩

def sum (h : A.Same B) (p : K.space A) (q : K.space B) :=
  (K.exists_sum h p q).choose

theorem rep_sum {ha : R.Rep a A} {hb : R.Rep b B} {x y p q}
    (hx : (K.row ha).Rep x p) (hy : (K.row hb).Rep y q)
    (h : A.Same B) (g : ∀ i, (a i).Same (b i)) :
    (K.row (R.rep_sum ha hb h g)).Rep (fun i => (S i).sum (g i) (x i) (y i)) (K.sum h p q) :=
  (K.exists_sum h p q).choose_spec hx hy g

theorem exists_mul (p : K.space A) (q : K.space B) :
    ∃ z, ∀ {a b} {ha : R.Rep a A} {hb : R.Rep b B} {x y},
      (K.row ha).Rep x p → (K.row hb).Rep y q →
      (K.row (R.rep_mul ha hb)).Rep (fun i => (S i).mul (x i) (y i)) z := by
  obtain ⟨a, ha⟩ := R.surj A
  obtain ⟨b, hb⟩ := R.surj B
  have hd i (x : S i (a i)) (y : S i (b i)) :
      dist ((S i).mul x y) 0 ≤ dist x 0 + dist y 0 := by
    simpa using (S i).dist_mul_le x 0 y 0
  obtain ⟨z, hz⟩ := K.descend ha hb (R.rep_mul ha hb) p q
    (fun i _ _ _ x y w => (S i).mul x y ≍ w)
    (fun i => (S i).mul)
    (.of_forall fun _ _ _ _ => eq_of_heq) hd (fun _ _ _ _ _ => rdist_mul_le ..)
  exact ⟨z, fun hx hy => hz _ hx hy (.of_forall fun _ => HEq.rfl)⟩

def mul (p : K.space A) (q : K.space B) := (K.exists_mul p q).choose

theorem rep_mul {ha : R.Rep a A} {hb : R.Rep b B} {x y p q}
    (hx : (K.row ha).Rep x p) (hy : (K.row hb).Rep y q) :
    (K.row (R.rep_mul ha hb)).Rep (fun i => (S i).mul (x i) (y i)) (K.mul p q) :=
  (K.exists_mul p q).choose_spec hx hy

end
end OAI.NumberTheory.Langlands.LMS.VLimit.Spaces
