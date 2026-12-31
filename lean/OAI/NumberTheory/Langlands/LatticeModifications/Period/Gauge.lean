module

public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Cast

/-!
# Period transport (rectangular/invertible; full/away)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Period

open Matrix

variable {ι κ : Type}

open Compression

section Cast

variable (K : Type*) [Field K] [CharZero K]

def mapQ (d : Matrix κ ι ℚ) : Matrix κ ι K := d.map (algebraMap ℚ K)

@[simp] lemma mapQ_apply (d : Matrix κ ι ℚ) (i j) : mapQ K d i j = d i j := by
  simp [mapQ]

lemma mapQ_val [Fintype ι] [DecidableEq ι] (g : GL ι ℚ) : mapQ K g.val = (castQ K g).val := rfl

@[simp] lemma mapQ_one [DecidableEq ι] : mapQ K (1 : Matrix ι ι ℚ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

lemma mapQ_mul {τ : Type} [Fintype κ] (e : Matrix τ κ ℚ) (d : Matrix κ ι ℚ) :
    mapQ K (e * d) = mapQ K e * mapQ K d := Matrix.map_mul ..

lemma place_mulVec [Fintype ι] (d : Matrix κ ι ℚ) (x : ι → ℚ) :
    place K (d *ᵥ x) = mapQ K d *ᵥ place K x := by
  ext i; simp [mulVec, dotProduct, place_apply]

lemma place_lin [Fintype ι] [DecidableEq ι] (g : GL ι ℚ) (x : ι → ℚ) :
    place K (lin g x) = lin (castQ K g) (place K x) := place_mulVec ..

end Cast

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {p : ℕ} [Fact p.Prime]

section Rect

variable (Λ : Period ι) (Λ' : Period κ)

def transR (d : Matrix κ ι ℚ) : Matrix κ ι ℝ :=
  Λ'.real.val * mapQ ℝ d * Λ.real⁻¹.val

lemma transR_val (Λ' : Period ι) (g : GL ι ℚ) : Λ.transR Λ' g.val = (Λ.trans Λ' g).val := rfl

lemma phys_mulVec (d : Matrix κ ι ℚ) (x : ι → ℚ) :
    Λ'.phys (d *ᵥ x) = Λ.transR Λ' d *ᵥ Λ.phys x := by
  simp only [phys_apply, lin_apply, place_mulVec, transR, mulVec_mulVec, Matrix.mul_assoc]
  rw [Units.inv_mul, Matrix.mul_one]

def Carry (d : Matrix κ ι ℚ) : Prop :=
  ∀ p [Fact p.Prime], Carries (mapQ ℚ_[p] d) (Λ.fin p) (Λ'.fin p)

def CarryAway (p : ℕ) (d : Matrix κ ι ℚ) : Prop :=
  ∀ q [Fact q.Prime], q ≠ p → Carries (mapQ ℚ_[q] d) (Λ.fin q) (Λ'.fin q)

variable {Λ Λ'} {d : Matrix κ ι ℚ} {g b : GL ι ℚ_[p]} {g' b' : GL κ ℚ_[p]}

lemma Carry.rat (h : Λ.Carry Λ' d) {x : ι → ℚ} (hx : x ∈ Λ.rat) :
    d *ᵥ x ∈ Λ'.rat := by
  intro p _
  rw [place_mulVec]
  exact h p (hx p)

lemma Carry.ml (h : Λ.Carry Λ' d) {x : G ι Unit} (hx : x ∈ Λ.ml) :
    (Λ.transR Λ' d *ᵥ x.1, ()) ∈ Λ'.ml := by
  obtain ⟨y, hy, hy'⟩ := (Λ.mem_ml).mp hx
  exact Λ'.mem_ml.mpr ⟨_, h.rat hy, by rw [phys_mulVec, hy']⟩

def Carry.mlMap (h : Λ.Carry Λ' d) : Λ.ml →+ Λ'.ml where
  toFun x := ⟨_, h.ml x.property⟩
  map_zero' := Subtype.ext (Prod.ext (mulVec_zero _) rfl)
  map_add' _ _ := Subtype.ext (Prod.ext (mulVec_add ..) rfl)

lemma Carry.mlMap_val (h : Λ.Carry Λ' d) (x : Λ.ml) :
    (h.mlMap x).val = (Λ.transR Λ' d *ᵥ x.val.1, ()) := rfl

lemma Carry.coords (h : Λ.Carry Λ' d) (x : Λ.ml) :
    (Λ'.coords (h.mlMap x)).val = d *ᵥ (Λ.coords x).val := by
  symm; rw [← Λ'.eq_coords, phys_mulVec, phys_coords, mlMap_val]

lemma Carry.directMark_digit (h : Λ.Carry Λ' d) (hb : Carries (mapQ ℚ_[p] d) b b')
    (x : Λ.ml) :
    (Λ'.directMark b').digit (h.mlMap x) =
      relMap _ (h p) hb ((Λ.directMark b).digit x) := by
  rw [Period.directMark_digit, Period.directMark_digit, relMap_digit]
  congr 1; apply Subtype.ext
  rw [latMap_val, proj_val, proj_val, h.coords, place_mulVec]

lemma CarryAway.atP (h : Λ.CarryAway Λ' p d) (hg : Carries (mapQ ℚ_[p] d) g g') :
    (Λ.atP g).Carry (Λ'.atP g') d := by
  intro q _
  rcases eq_or_ne q p with rfl|hq
  · simpa using hg
  · simpa [fin_atP_of_ne _ _ hq] using h q hq

lemma CarryAway.mark_digit (h : Λ.CarryAway Λ' p d) (hg : Carries (mapQ ℚ_[p] d) g g')
    (hb : Carries (mapQ ℚ_[p] d) b b') (x : (Λ.atP g).ml) :
    (Λ'.mark g' b').digit ((h.atP hg).mlMap x) =
      relMap _ hg hb ((Λ.mark g b).digit x) := by
  rw [Period.mark_digit, Period.mark_digit, relMap_digit]
  congr 1; apply Subtype.ext
  rw [latMap_val, projP_val, projP_val, (h.atP hg).coords, place_mulVec]

end Rect

section Equiv

variable (Λ Λ' : Period ι)

lemma phys_lin (d : GL ι ℚ) (x : ι → ℚ) :
    Λ'.phys (lin d x) = lin (Λ.trans Λ' d) (Λ.phys x) :=
  phys_mulVec ..

/-- Exact match at all finite places (archimedean distortion permitted). -/
def Match (d : GL ι ℚ) : Prop :=
  ∀ p [Fact p.Prime], lat (castQ ℚ_[p] d * Λ.fin p) = lat (Λ'.fin p)

lemma Match.refl : Λ.Match Λ 1 := by intro p _; simp

variable {Λ Λ'} {Λ'' : Period ι} {d d' : GL ι ℚ}

lemma Match.mul (h' : Λ'.Match Λ'' d') (h : Λ.Match Λ' d) : Λ.Match Λ'' (d' * d) := by
  intro p _
  rw [map_mul, mul_assoc, ← h' p, lat_mul_eq_mul]
  exact h p

lemma Match.symm (h : Λ.Match Λ' d) : Λ'.Match Λ d⁻¹ := by
  intro p _
  rw [map_inv, ← lat_mul_eq_inv_mul]
  exact h p

lemma Match.carry (h : Λ.Match Λ' d) : Λ.Carry Λ' d.val :=
  fun p _ ↦ by rw [mapQ_val, carries_val]; exact (h p).le

lemma Match.rat (h : Λ.Match Λ' d) {x : ι → ℚ} : lin d x ∈ Λ'.rat ↔ x ∈ Λ.rat :=
  ⟨fun hx ↦ lin_inv_apply d x ▸ h.symm.carry.rat hx, h.carry.rat⟩

lemma Match.ml (h : Λ.Match Λ' d) {x : ι → ℝ} :
    (lin (Λ.trans Λ' d) x, ()) ∈ Λ'.ml ↔ (x, ()) ∈ Λ.ml := by
  rw [mem_ml, mem_ml, (lin d).surjective.exists]
  simp only [h.rat, phys_lin Λ, EmbeddingLike.apply_eq_iff_eq]

lemma Match.push (h : Λ.Match Λ' d) :
    Λ.ml.push (lin (Λ.trans Λ' d)) (.refl Unit) = Λ'.ml := by
  ext x
  obtain ⟨x, rfl⟩ := (move (lin (Λ.trans Λ' d)) (.refl Unit)).surjective x
  rw [ML.move_mem_push]
  exact h.ml.symm

def Match.mlEquiv (h : Λ.Match Λ' d) : Λ.ml ≃+ Λ'.ml where
  __ := h.carry.mlMap
  invFun := h.symm.carry.mlMap
  left_inv x := by
    apply Subtype.ext
    change (h.symm.carry.mlMap (h.carry.mlMap x)).val = _
    rw [Carry.mlMap_val, Carry.mlMap_val, transR_val, transR_val, trans_inv]
    exact Prod.ext (lin_inv_apply ..) rfl
  right_inv y := by
    apply Subtype.ext
    change (h.carry.mlMap (h.symm.carry.mlMap y)).val = _
    rw [Carry.mlMap_val, Carry.mlMap_val, transR_val, transR_val, trans_inv]
    exact Prod.ext (lin_apply_inv ..) rfl

lemma Match.mlEquiv_val (h : Λ.Match Λ' d) (x : Λ.ml) :
    (h.mlEquiv x).val = (lin (Λ.trans Λ' d) x.val.1, ()) := rfl

lemma Match.coords (h : Λ.Match Λ' d) (x : Λ.ml) :
    (Λ'.coords (h.mlEquiv x)).val = lin d (Λ.coords x) :=
  h.carry.coords x

variable {g b g' b' : GL ι ℚ_[p]}

lemma Match.directMark_digit (h : Λ.Match Λ' d)
    (hb : lat (castQ ℚ_[p] d * b) = lat b') (x : Λ.ml) :
    (Λ'.directMark b').digit (h.mlEquiv x) =
      relEquiv (h p) hb ((Λ.directMark b).digit x) := by
  rw [Period.directMark_digit, Period.directMark_digit, relEquiv_apply, relMap_digit]
  congr 1; apply Subtype.ext
  rw [latMap_val, proj_val, proj_val, h.coords, place_lin, lin_apply]

omit [Fact p.Prime] in
lemma Match.away (h : Λ.Match Λ' d) : Λ.Away Λ' p d := fun _ _ _ ↦ h _

section Away

omit [Fact p.Prime]

lemma Away.refl (Λ : Period ι) : Λ.Away Λ p 1 := (Match.refl Λ).away

lemma Away.mul (h' : Λ'.Away Λ'' p d') (h : Λ.Away Λ' p d) : Λ.Away Λ'' p (d' * d) := by
  intro q _ hq
  rw [map_mul, mul_assoc, ← h' q hq, lat_mul_eq_mul]
  exact h q hq

lemma Away.symm (h : Λ.Away Λ' p d) : Λ'.Away Λ p d⁻¹ := by
  intro q _ hq
  rw [map_inv, ← lat_mul_eq_inv_mul]
  exact h q hq

lemma Away.carryAway (h : Λ.Away Λ' p d) : Λ.CarryAway Λ' p d.val :=
  fun q _ hq ↦ by rw [mapQ_val, carries_val]; exact (h q hq).le

lemma Gauge.refl (Λ : Period ι) : Λ.Gauge Λ p 1 := ⟨Away.refl _, trans_one _⟩

lemma Gauge.mul (h' : Λ'.Gauge Λ'' p d') (h : Λ.Gauge Λ' p d) :
    Λ.Gauge Λ'' p (d' * d) :=
  ⟨h'.1.mul h.1, by rw [trans_mul _ Λ', h.2, h'.2, one_mul]⟩

lemma Gauge.symm (h : Λ.Gauge Λ' p d) : Λ'.Gauge Λ p d⁻¹ :=
  ⟨h.1.symm, by rw [trans_inv, h.2, inv_one]⟩

lemma Gauge.phys (h : Λ.Gauge Λ' p d) (x : ι → ℚ) :
    Λ'.phys (lin d x) = Λ.phys x := by
  rw [phys_lin Λ, h.2, lin_one]

end Away

lemma Away.atP (h : Λ.Away Λ' p d) (hg : lat (castQ ℚ_[p] d * g) = lat g') :
    (Λ.atP g).Match (Λ'.atP g') d := by
  intro q _
  rcases eq_or_ne q p with rfl|hq
  · simpa using hg
  · simpa [fin_atP_of_ne _ _ hq] using h q hq

@[simp]
lemma trans_atP : (Λ.atP g).trans (Λ'.atP g') d = Λ.trans Λ' d := rfl

lemma Away.push (h : Λ.Away Λ' p d) (hg : lat (castQ ℚ_[p] d * g) = lat g') :
    (Λ.atP g).ml.push (lin (Λ.trans Λ' d)) (.refl Unit) = (Λ'.atP g').ml :=
  (h.atP hg).push

lemma Away.mark_digit (h : Λ.Away Λ' p d)
    (hg : lat (castQ ℚ_[p] d * g) = lat g')
    (hb : lat (castQ ℚ_[p] d * b) = lat b') (x : (Λ.atP g).ml) :
    (Λ'.mark g' b').digit ((h.atP hg).mlEquiv x) =
      relEquiv hg hb ((Λ.mark g b).digit x) := by
  rw [Period.mark_digit, Period.mark_digit, relEquiv_apply, relMap_digit]
  congr 1; apply Subtype.ext
  rw [latMap_val, projP_val, projP_val, (h.atP hg).coords, place_lin, lin_apply]

lemma Gauge.ml (h : Λ.Gauge Λ' p d) (hg : lat (castQ ℚ_[p] d * g) = lat g') :
    (Λ.atP g).ml = (Λ'.atP g').ml := by
  ext ⟨x, _⟩
  simpa [h.2] using ((h.1.atP hg).ml (x := x)).symm

lemma Gauge.mark_digit (h : Λ.Gauge Λ' p d)
    (hg : lat (castQ ℚ_[p] d * g) = lat g')
    (hb : lat (castQ ℚ_[p] d * b) = lat b') (x : (Λ.atP g).ml) :
    (Λ'.mark g' b').digit ⟨x.val, (h.ml hg).le x.property⟩ =
      relEquiv hg hb ((Λ.mark g b).digit x) := by
  rw [← h.1.mark_digit]
  congr 1; apply Subtype.ext
  rw [Match.mlEquiv_val, trans_atP, h.2, lin_one]

end Equiv

end OAI.NumberTheory.Langlands.LatticeModifications.Period
