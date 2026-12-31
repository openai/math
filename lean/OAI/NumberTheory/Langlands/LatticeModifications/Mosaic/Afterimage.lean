module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Aiming
public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Close

/-!
# Replacing a polygon basis by one congruent through its scalar
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic

variable {n : ℕ} {E : Type} {w : List (Step n E)}
  {B R T : Type} [CommRing B] [CommRing R] [CommRing T]

private lemma lift_mat (f : B →+* R) (hf : Function.Injective f)
    {x : Mat n R} (h : ∀ i j, x.val i j ∈ f.range)
    (h' : ∀ i j, (x⁻¹).val i j ∈ f.range) :
    x ∈ (send f (n := n)).range := by
  choose y hy using h
  choose z hz using h'
  have he : f.mapMatrix (Matrix.of y) = x.val := by ext; exact hy ..
  have he' : f.mapMatrix (Matrix.of z) = (x⁻¹).val := by ext; exact hz ..
  have hi : Function.Injective (f.mapMatrix (m := Fin n)) :=
    fun _ _ e => Matrix.ext (fun i j => hf (congrArg (fun X : Matrix (Fin n) (Fin n) R => X i j) e))
  exact ⟨⟨Matrix.of y,Matrix.of z,hi (by rw [map_mul,he,he',map_one]; exact x.val_inv),
    hi (by rw [map_mul,he',he,map_one]; exact x.inv_val)⟩,Units.ext he⟩


private lemma dial_mem (f : B →+* R) (q : B →+* T)
    (s : B) (hq : ∀ b, q b = 0 → s ∣ b)
    (z : Rˣ) (hz : f s = z.val)
    (d : Fin n → ℤ) (hd : ∀ i j, d i ≤ d j + 1)
    (x : Mat n B) (hx : send q x = 1) (i j : Fin n) :
    ((dial z d)⁻¹ * send f x * dial z d).val i j ∈ f.range := by
  have e : ((dial z d)⁻¹ * send f x * dial z d).val i j =
      f (x.val i j) * (z ^ (d j - d i)).val := by
    rw [sub_eq_neg_add,zpow_add,zpow_neg,Units.val_mul]
    simp [dial,send,RingHom.mapMatrix_apply]
    rw [mul_comm _ (f _),mul_assoc]
  rw [e]
  by_cases h : 0 ≤ d j - d i
  · refine f.range.mul_mem ⟨_,rfl⟩ ?_
    lift d j - d i to ℕ using h with k
    rw [zpow_natCast, Units.val_pow_eq_pow_val,← hz]
    exact f.range.pow_mem ⟨_,rfl⟩ _
  · have h1 : d j - d i = -1 := by have := hd i j; omega
    have ne : i ≠ j := by rintro rfl; omega
    obtain ⟨b,hb⟩ := hq (x.val i j) (by
      change (send q x).val i j = 0
      rw [hx]; simp [ne])
    rw [hb,map_mul,hz,h1,zpow_neg_one,mul_comm _ (f b),mul_assoc,
      ← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
    exact ⟨_,rfl⟩

private lemma dial_change (f : B →+* R) (hf : Function.Injective f)
    (q : B →+* T) (s : B) (hq : ∀ b, q b = 0 → s ∣ b)
    (z : Rˣ) (hz : f s = z.val)
    (d : Fin n → ℤ) (hd : ∀ i j, d i ≤ d j + 1)
    (x y : Mat n B) (h : send q x = send q y) :
    (send f x * dial z d * (send f x)⁻¹)⁻¹ *
      (send f y * dial z d * (send f y)⁻¹) ∈ (send f).range := by
  have e : (dial z d)⁻¹ * send f (x⁻¹*y) * dial z d ∈ (send f).range := by
    refine lift_mat f hf (dial_mem f q s hq z hz d hd _ (by simp [h])) ?_
    rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc,← map_inv]
    exact dial_mem f q s hq z hz d hd _ (by simp [h])
  have e' := (send f).range.mul_mem ((send f).range.mul_mem
    (show send f x ∈ (send f).range from ⟨_,rfl⟩) e)
    ((send f).range.inv_mem (show send f y ∈ _ from ⟨_,rfl⟩))
  simpa [mul_assoc] using e'

variable (m : Mosaic w) (l : m.Levels)

lemma ruler_le (v) (e) (i j) : m.ruler l v e i ≤ m.ruler l v e j + 1 := by
  induction e,v using m.vertex_cases with
  | boundary e v h =>
    simp [m.boundary_exp _ (m.exponents_ruler _) _ _ h]
  | block b hb v =>
    have hex := m.exponents_ruler l
    rw [m.vertex_exp l hex ⟨b,hb⟩ v i,m.vertex_exp l hex ⟨b,hb⟩ v j,
      m.boundary_exp l hex _ _ (m.boundary_start hb),
      m.boundary_exp l hex _ _ (m.boundary_start hb)]
    split_ifs <;> omega

variable [Algebra B R]

lemma mk_face_congr (hf : Function.Injective (algebraMap B R))
    (q : B →+* T) (s : B) (hq : ∀ b, q b = 0 → s ∣ b)
    (z : Rˣ) (hz : algebraMap B R s = z.val)
    {x y : m.Bases B} (h : m.sendBases q x = m.sendBases q y) (v) :
    Coset.mk B (m.face l (m.sendBases (algebraMap B R) x) z v) =
      Coset.mk B (m.face l (m.sendBases (algebraMap B R) y) z v) := by
  let a w := m.face l (m.sendBases (algebraMap B R) w) z
  have hu (e : E) : (a x v e)⁻¹ * a y v e ∈ (send (algebraMap B R)).range := by
    unfold a
    induction e,v using m.vertex_cases with
    | boundary e v hb =>
      rw [m.face_boundary _ _ _ _ _ hb,m.face_boundary _ _ _ _ _ hb,inv_mul_cancel]
      exact Subgroup.one_mem _
    | block b hb v =>
      rw [m.face_vertex _ _ _ ⟨b,hb⟩ v (m.exponents_ruler _),
        m.face_vertex _ _ _ ⟨b,hb⟩ v (m.exponents_ruler _)]
      exact dial_change _ hf q s hq z hz _ (m.ruler_le l (b.vertex v) b.factor)
        (x ⟨b,hb⟩) (y ⟨b,hb⟩) (congrFun h _)
  choose g hg using hu
  refine Coset.mk_eq_mk.mpr ⟨g,?_⟩
  funext e
  change a x v e * send (algebraMap B R) (g e) = a y v e
  rw [hg,mul_inv_cancel_left]

lemma close_face_z (I : Ideal R) (x : m.Bases B) {z t : Rˣ}
    (h : z.val - t.val ∈ I) (v) :
    Coset.Close I (Coset.mk B (m.face l (m.sendBases (algebraMap B R) x) z v))
      (Coset.mk B (m.face l (m.sendBases (algebraMap B R) x) t v)) := by
  refine Coset.close_mk_of_congr ?_
  unfold Gauge.Congr
  funext e
  let f := Ideal.Quotient.mk I
  have he : Units.map f.toMonoidHom z = Units.map f.toMonoidHom t :=
    Units.ext (Ideal.Quotient.eq.mpr h)
  change send f (m.face l _ z v e) = send f (m.face l _ t v e)
  induction e,v using m.vertex_cases with
  | boundary e v hv =>
    rw [m.face_boundary _ _ _ _ _ hv,m.face_boundary _ _ _ _ _ hv,dial_map,dial_map,he]
  | block b hb v =>
    rw [m.face_vertex _ _ _ ⟨b,hb⟩ v (m.exponents_ruler _),
      m.face_vertex _ _ _ ⟨b,hb⟩ v (m.exponents_ruler _)]
    simp only [map_mul,dial_map,he]

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
