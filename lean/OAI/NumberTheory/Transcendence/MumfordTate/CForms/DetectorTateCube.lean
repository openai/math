module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorTateAmbient
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.DetectorBox

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector.Tate

open CategoryTheory LaurentSeries HahnSeries Ambient Filter

variable {n : ℕ} {a b c' : Vertex n}

abbrev Shift (a : Vertex n) := {w : Finset (Fin n) // Disjoint a.isEnd w}

def origin (a : Vertex n) : Shift a := ⟨∅, by simp⟩

def shear (w : Finset (Fin n)) : Lattice n ≃+ Lattice n where
  toFun i := (i.1 + ∑ j ∈ w, i.2 j, i.2)
  invFun i := (i.1 - ∑ j ∈ w, i.2 j, i.2)
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := by
    ext
    · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
      abel
    · rfl

lemma shear_empty (i : Lattice n) : shear ∅ i = i := by simp [shear]

lemma shear_snd (w) (i : Lattice n) : (shear w i).2 = i.2 := rfl

lemma shear_of_snd_eq_zero (w) {i : Lattice n} (hi : i.2 = 0) : shear w i = i :=
  Prod.ext (by simp [shear, hi]) rfl

abbrev shift (f : a ⟶ b) := Vertex.Face.shift f

def pull (f : a ⟶ b) (w : Shift b) : Shift a :=
  ⟨shift f ∪ w.val, Finset.disjoint_left.mpr fun _ hj h => by
    rcases Finset.mem_union.mp h with h|h
    · exact (Finset.mem_sdiff.mp (Vertex.Face.sub f h)).2 hj
    · exact Finset.disjoint_left.mp w.prop (Vertex.Face.le f hj) h⟩

lemma shear_pull (f : a ⟶ b) (w : Shift b) (i : Lattice n) :
    shear (pull f w).val i = shear w.val (shear (shift f) i) := by
  have h : Disjoint (shift f) w.val :=
    Finset.disjoint_left.mpr fun _ hj =>
      Finset.disjoint_left.mp w.prop (Finset.mem_sdiff.mp (Vertex.Face.sub f hj)).1
  simp [pull, shear, Finset.sum_union h, add_assoc]


structure IsPacket {a : Vertex n} (x : Shift a → Ambient n ℚ) : Prop where
  shear (w) : Rel (shear w.val) (x (origin a)) (x w)
  integral : ∀ᶠ p in cofinite, ∀ w, x w ∈ integralRing p

lemma isPacket_algebraMap (a : Vertex n) (r : ℚ) :
    IsPacket (algebraMap ℚ (Shift a → Ambient n ℚ) r) := by
  change IsPacket (fun _ => mono 0 r)
  constructor
  · intro w
    simpa only [map_zero] using Rel.mono (g := shear w.val) 0 r
  · filter_upwards [eventually_localRat r] with _ hr _ using integralRing_mono 0 hr

def packets (a : Vertex n) : Subalgebra ℚ (Shift a → Ambient n ℚ) where
  carrier := {x | IsPacket x}
  add_mem' hx hy := by
    simp only [Set.mem_ofPred] at *
    exact ⟨fun w => (hx.shear w).add (hy.shear w),
      (hx.integral.and hy.integral).mono fun _ hp w => add_mem (hp.1 w) (hp.2 w)⟩
  mul_mem' hx hy := by
    simp only [Set.mem_ofPred] at *
    exact ⟨fun w => (hx.shear w).mul (hy.shear w),
      (hx.integral.and hy.integral).mono fun _ hp w => mul_mem (hp.1 w) (hp.2 w)⟩
  algebraMap_mem' := isPacket_algebraMap a

def RingAt (a : Vertex n) := ↥(packets a)

instance : CommRing (RingAt a) := inferInstanceAs (CommRing (packets a))
instance : Algebra ℚ (RingAt a) := inferInstanceAs (Algebra ℚ (packets a))

lemma packet (x : RingAt a) : IsPacket x.val := x.prop

def series (w : Shift a) : RingAt a →+* Ambient n ℚ :=
  (Pi.evalRingHom _ w).comp (packets a).val.toRingHom

def coef (i : Lattice n) : RingAt a →+ ℚ :=
  (c i).comp (series (origin a)).toAddMonoidHom

lemma c_shear (w : Shift a) (x : RingAt a) (i : Lattice n) :
    c (shear w.val i) (series w x) = coef i x :=
  (packet x).shear w i

lemma coef_ext {x y : RingAt a} (h : ∀ i, coef i x = coef i y) : x = y := by
  apply Subtype.ext
  funext w
  change series w x = series w y
  refine c_ext fun j => ?_
  obtain ⟨i, rfl⟩ := (shear w.val).surjective j
  rw [c_shear, c_shear, h]

lemma series_injective (w : Shift a) : Function.Injective (series w) :=
  fun _ _ h => coef_ext fun i => by rw [← c_shear w, ← c_shear w, h]

def face (f : a ⟶ b) : RingAt a →+* RingAt b where
  toFun x := ⟨fun w => series (pull f w) x, (show IsPacket _ from ⟨by
    intro w j
    obtain ⟨i, rfl⟩ := (shear (shift f)).surjective j
    rw [← shear_pull, c_shear, ← c_shear (pull f (origin b)), shear_pull]
    rw [show (origin b).val = ∅ from rfl, shear_empty],
    (packet x).integral.mono fun _ hp w => hp (pull f w)⟩)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma series_face (f : a ⟶ b) (x : RingAt a) (w) :
    series w (face f x) = series (pull f w) x := rfl

lemma coef_face (f : a ⟶ b) (x : RingAt a) (i) :
    coef (shear (shift f) i) (face f x) = coef i x := by
  have h := c_shear (pull f (origin b)) x i
  rw [shear_pull, show (origin b).val = ∅ from rfl, shear_empty] at h
  exact h


/-! ### Euler operators at the origin chart -/

def coord (d : Dir n) : Lattice n →+ ℤ where
  toFun i := d.elim i.1 i.2
  map_zero' := by cases d <;> rfl
  map_add' _ _ := by cases d <;> rfl

lemma coord_some (j : Fin n) (i : Lattice n) : coord (some j) i = i.2 j := rfl
lemma coord_none (i : Lattice n) : coord none i = i.1 := rfl

def coordIn (w : Shift a) (d : Dir n) : Lattice n →+ ℤ :=
  (coord d).comp (shear w.val).symm.toAddMonoidHom

lemma coordIn_shear (w : Shift a) (d : Dir n) (i : Lattice n) :
    coordIn w d (shear w.val i) = coord d i :=
  congrArg (coord d) ((shear w.val).symm_apply_apply i)

lemma coordIn_origin (d : Dir n) (i : Lattice n) :
    coordIn (origin a) d i = coord d i := by
  simpa only [show (origin a).val = ∅ from rfl, shear_empty] using coordIn_shear (origin a) d i

def derive (d : Dir n) (x : RingAt a) : RingAt a :=
  ⟨fun w => weight (coordIn w d) (series w x),
   (show IsPacket _ from ⟨fun w => ((packet x).shear w).weight (fun i => by
      rw [coordIn_shear, coordIn_origin]),
     (packet x).integral.mono fun _ hp w => integralRing_weight _ (hp w)⟩)⟩

lemma coef_derive (d : Dir n) (x : RingAt a) (i) :
    coef i (derive d x) = coord d i * coef i x := by
  rw [← coordIn_origin (a := a)]
  rfl

lemma coef_smul (r : ℚ) (x : RingAt a) (i) :
    coef i (r • x) = r * coef i x := rfl

lemma coef_one (i) :
    coef i (1 : RingAt a) = if 0 = i then 1 else 0 :=
  c_one i

def D (d : Dir n) : Derivation ℚ (RingAt a) (RingAt a) where
  toFun := derive d
  map_add' _ _ := coef_ext fun i => by
    rw [coef_derive, map_add, map_add, coef_derive, coef_derive, mul_add]
  map_smul' _ _ := coef_ext fun i => by
    rw [RingHom.id_apply, coef_derive, coef_smul, coef_smul, coef_derive, mul_left_comm]
  map_one_eq_zero' := show derive d 1 = (0 : RingAt a) from coef_ext fun i => by
    rw [coef_derive, coef_one, map_zero]
    split
    · subst i; simp
    · exact mul_zero _
  leibniz' x y := by
    rw [smul_eq_mul, smul_eq_mul, mul_comm y]
    apply series_injective (origin a)
    exact weight_mul _ (series _ x) (series _ y)

lemma coef_D (d : Dir n) (x : RingAt a) (i) :
    coef i (D d x) = coord d i * coef i x :=
  coef_derive ..

lemma series_D (d : Dir n) (x : RingAt a) (w) :
    series w (D d x) = weight (coordIn w d) (series w x) := rfl

lemma D_face_tor (f : a ⟶ b) (x : RingAt a) (j) :
    D (some j) (face f x) = face f (D (some j) x) := by
  refine coef_ext fun i => ?_
  obtain ⟨i, rfl⟩ := (shear (shift f)).surjective i
  rw [coef_D, coef_face, coef_face, coef_D]
  rfl

lemma D_face_base (f : a ⟶ b) (x : RingAt a) :
    D none (face f x) = face f (D none x + ∑ i ∈ shift f, D (some i) x) := by
  refine coef_ext fun i => ?_
  obtain ⟨i, rfl⟩ := (shear (shift f)).surjective i
  rw [coef_D, coef_face, coef_face, map_add, map_sum, coef_D]
  simp only [coef_D, coord_none, coord_some]
  change ((↑(i.1 + ∑ j ∈ shift f, i.2 j) : ℚ) * _) = _
  rw [Int.cast_add, Int.cast_sum, add_mul, Finset.sum_mul]


/-! ### Frobenius -/

def phi (p : Nat.Primes) : RingAt a →+* RingAt a where
  toFun x := ⟨fun w => stretch (pp p) (series w x),
    (show IsPacket _ from ⟨fun w => ((packet x).shear w).stretch _,
      (packet x).integral.mono fun _ hp w => integralRing_stretch _ (hp w)⟩)⟩
  map_zero' := series_injective (origin a) (map_zero (stretch (pp p)))
  map_one' := series_injective (origin a) (map_one (stretch (pp p)))
  map_add' x y := series_injective (origin a)
    (map_add (stretch (pp p)) (series _ x) (series _ y))
  map_mul' x y := series_injective (origin a)
    (map_mul (stretch (pp p)) (series _ x) (series _ y))

lemma coef_phi (p : Nat.Primes) (x : RingAt a) (i) :
    coef (p.val • i) (phi p x) = coef i x :=
  c_stretch (pp p) i (series (origin a) x)

lemma D_phi (p : Nat.Primes) (d : Dir n) (x : RingAt a) :
    D d (phi p x) = p.val * phi p (D d x) := by
  refine coef_ext fun i => ?_
  rw [coef_D, ← nsmul_eq_mul, map_nsmul]
  by_cases h : i ∈ Set.range (p.val • ·)
  · obtain ⟨i, rfl⟩ := h
    rw [map_nsmul, coef_phi, coef_phi, coef_D, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast,
      nsmul_eq_mul, mul_assoc]
  · have z (y : RingAt a) : coef i (phi p y) = 0 :=
      c_stretch_of_not (pp p) h (series (origin a) y)
    rw [z, z, mul_zero, smul_zero]

def O (p : Nat.Primes) (a : Vertex n) : Subring (RingAt a) :=
  ⨅ w, (integralRing p).comap (series w)

lemma mem_O {p : Nat.Primes} {x : RingAt a} :
    x ∈ O p a ↔ ∀ w, series w x ∈ integralRing p := by
  simp [O]

lemma phi_mod (p : Nat.Primes) {x : RingAt a} (hx : x ∈ O p a) :
    ∃ y ∈ O p a, phi p x = x ^ p.val + p.val * y := by
  refine ⟨(p.val : ℚ)⁻¹ • (phi p x - x ^ p.val), mem_O.mpr fun w => ?_, ?_⟩
  · exact integralRing_differential (mem_O.mp hx w)
  · rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast p.prop.ne_zero), one_smul]
    symm; exact add_sub_cancel (x ^ p.val) (phi p x)

def res (j : ℕ) : RingAt a →+ ℚ := coef (j, 0)

def cube (n : ℕ) : Box n where
  R := RingAt
  face := face
  face_id {a} x := series_injective (origin a) <| by
    rw [series_face, show pull (𝟙 a) (origin a) = origin a from Subtype.ext (Finset.empty_union _)]
  face_comp {a b c} f g x := series_injective (origin c) <| by
    rw [series_face, series_face, series_face,
      show pull (f ≫ g) (origin c) = pull f (pull g (origin c))
      from Subtype.ext (Finset.union_assoc ..)]
  D := D
  commute d d' x := coef_ext fun _ => by
    rw [coef_D, coef_D, coef_D, coef_D, mul_left_comm]
  D_face := D_face_tor
  D_face_base := D_face_base
  res := res
  res_face f j x := by
    simpa only [res, shear_of_snd_eq_zero _ (show ((j : ℤ), (0 : Exponent n)).2 = 0 from rfl)]
      using coef_face f x (j, 0)
  res_torus j x i := by simp [res, coef_D, coord_some]
  res_base j x := by simp [res, coef_D, coord_none]
  phi := phi
  phi_face _ _ _ := by rfl
  D_phi := D_phi
  res_phi p j x := by
    have e : p.val • (((j : ℤ), 0) : Lattice n) = ((↑(p.val * j) : ℤ), 0) :=
      by simp
    simpa only [res, e] using coef_phi p x (j, 0)
  O := O
  integral x := (packet x).integral.mono fun _ h => mem_O.mpr h
  rat_mem p r hr := by exact mem_O.mpr fun _ => integralRing_mono 0 hr
  face_mem p f _ hx := by exact mem_O.mpr fun w => mem_O.mp hx (pull f w)
  D_mem p d _ hx := by exact mem_O.mpr fun w => integralRing_weight (coordIn w d) (mem_O.mp hx w)
  res_mem p j _ hx := by exact mem_integralRing.mp (mem_O.mp hx (origin _)) (j, 0)
  phi_mod := phi_mod

/-! ### Filtration and completeness with respect to uniform denominator sets -/

def High (x : RingAt a) (i : ℤ) : Prop :=
  ∀ w, HasOrder (series w x) i

variable {x y : RingAt a} {i j : ℤ}

namespace High

lemma mono (hx : High x i) (h : j ≤ i) : High x j := fun w => (hx w).mono h

lemma zero : High (0 : RingAt a) i := fun _ => hasOrder_zero _

lemma one : High (1 : RingAt a) 0 := fun _ => hasOrder_one

lemma add (hx : High x i) (hy : High y i) : High (x+y) i :=
  fun w => (hx w).add (hy w)

lemma neg (hx : High x i) : High (-x) i := fun w => (hx w).neg

lemma sub (hx : High x i) (hy : High y i) : High (x-y) i :=
  fun w => (hx w).sub (hy w)

lemma mul (hx : High x i) (hy : High y j) : High (x*y) (i+j) :=
  fun w => (hx w).mul (hy w)

lemma pow (hx : High x i) (k : ℕ) : High (x^k) (k*i) :=
  fun w => (hx w).pow _

lemma mul₀ (hx : High x i) (hy : High y 0) : High (x*y) i :=
  (hx.mul hy).mono (by rw [add_zero])

lemma pow₀ (hx : High x 0) (k : ℕ) : High (x^k) 0 :=
  (hx.pow _).mono (by rw [mul_zero])

lemma of_sub (hxy : High (x-y) i) (hy : High y i) : High x i := by
  simpa only [sub_add_cancel] using hxy.add hy

lemma derive (hx : High x i) (d : Dir n) : High (D d x) i := by
  intro w
  rw [series_D, hasOrder_iff_c]
  intro k hk
  rw [c_weight, hasOrder_iff_c.mp (hx w) k hk, mul_zero]

lemma eq_of_forall (h : ∀ m : ℕ, High (x-y) m) : x = y :=
  sub_eq_zero.mp <| series_injective (origin a) <|
    eq_zero_of_forall_hasOrder fun k => (h k.toNat (origin a)).mono (by omega)

end High


lemma chain_limit (u : ℕ → RingAt a)
    (hu : ∀ m, High (u (m+1) - u m) m)
    (h : ∀ᶠ p in cofinite, ∀ m, u m ∈ O p a) :
    ∃ v, (∀ m, High (v - u m) m) ∧ (∀ p, (∀ m, u m ∈ O p a) → v ∈ O p a) := by
  choose s hs using fun w => exists_chain_limit (fun m => series w (u m)) (fun m => hu m w)
  have cs (w) (k : Lattice n) (m : ℕ) (hm : k.1 < m) :
      c k (s w) = c k (series w (u m)) := by
    have h0 := hasOrder_iff_c.mp (hs w m) k hm
    rwa [map_sub, sub_eq_zero] at h0
  have s_integ (p) (hp : ∀ m, u m ∈ O p a) (w) : s w ∈ integralRing p := by
    refine mem_integralRing.mpr fun k => ?_
    rw [cs w k (k.1.toNat+1) (by omega)]

    exact mem_integralRing.mp (mem_O.mp (hp _) w) _
  have pkt : IsPacket s := by
    refine ⟨fun w k => ?_, h.mono s_integ⟩
    let m := k.1.toNat + (shear w.val k).1.toNat + 1
    rw [cs _ _ m (by unfold m; omega), cs _ _ m (by unfold m; omega)]
    exact c_shear _ _ _
  exact ⟨⟨s, pkt⟩, fun m w => hs w m, fun p hp => mem_O.mpr (s_integ p hp)⟩

lemma eventually_O (x : RingAt a) : ∀ᶠ p in cofinite, x ∈ O p a :=
  (packet x).integral.mono fun _ hp => mem_O.mpr hp

lemma recurrence {ι : Type*} (t : ι → ι) (r : ι → RingAt a)
    (hx : High x 1) (hr : ∀ l, High (r l) 0)
    (h : ∀ᶠ p in cofinite, ∀ l, r l ∈ O p a) :
    ∃ s : ι → RingAt a, (∀ l, High (s l) 0) ∧ (∀ l, s l = r l + x * s (t l)) ∧
      (∀ p, x ∈ O p a → (∀ l, r l ∈ O p a) → ∀ l, s l ∈ O p a) := by
  obtain ⟨u, u0, us⟩ : ∃ u : ℕ → ι → RingAt a, (∀ l, u 0 l = 0) ∧
      ∀ m l, u (m+1) l = r l + x * u m (t l) :=
    ⟨Nat.rec (fun _ => 0) (fun _ v l => r l + x * v (t l)), fun _ => rfl, fun _ _ => rfl⟩
  have hu (m : ℕ) (l) : High (u (m+1) l - u m l) m := by
    induction m generalizing l with
    | zero =>
      rw [us, u0, u0]
      simpa using hr l
    | succ m ih =>
      rw [us, us m l]
      rw [add_sub_add_left_eq_sub, ← mul_sub]
      exact (hx.mul (ih _)).mono (by omega)
  have ui (p) (xp : x ∈ O p a) (rp : ∀ l, r l ∈ O p a) (l m) :
      u m l ∈ O p a := by
    induction m generalizing l with
    | zero => rw [u0]; exact zero_mem _
    | succ m ih => rw [us]; exact add_mem (rp _) (mul_mem xp (ih _))
  choose s hs si using fun l => chain_limit (fun m => u m l) (fun m => hu m l)
    (((eventually_O x).and h).mono fun p hp => ui p hp.1 hp.2 l)
  refine ⟨s, fun l => (hs l 0).of_sub (by rw [u0]; exact High.zero), fun l => High.eq_of_forall fun m => ?_,
    fun p xp rp l => si l p (ui p xp rp l)⟩
  have e : s l - (r l + x * s (t l)) =
      s l - u (m+1) l - x * (s (t l) - u m (t l)) := by
    rw [mul_sub, us]
    abel
  rw [e]
  exact ((hs l _).mono (by omega)).sub ((hx.mul (hs _ _)).mono (by omega))

def geom (x : RingAt a) := Ring.inverse (1-x)

lemma geom_spec (hx : High x 1) :
    (1-x) * geom x = 1 ∧ High (geom x) 0 ∧
      ∀ p, x ∈ O p a → geom x ∈ O p a := by
  obtain ⟨s, hs, eq, si⟩ := recurrence id (fun _ : Unit => 1) hx (fun _ => High.one)
    (Eventually.of_forall fun _ _ => one_mem _)
  have e : (1-x) * s () = 1 := by
    rw [sub_mul, one_mul, sub_eq_iff_eq_add]
    exact eq ()
  have hu := isUnit_iff_exists_inv.mpr ⟨s (), e⟩
  have he : geom x = s () :=
    hu.mul_left_cancel ((Ring.mul_inverse_cancel _ hu).trans e.symm)
  rw [he]
  exact ⟨e, hs (), fun p hp => si p hp (fun _ => one_mem _) ()⟩

lemma High.isUnit (hx : High (x-1) 1) : IsUnit x := by
  have e := (geom_spec hx.neg).1
  rw [show 1 - -(x-1) = x by abel] at e
  exact isUnit_iff_exists_inv.mpr ⟨_, e⟩


/-! ### The constant (torus-independent) field -/

def BaseField := ↥Base

instance : Field BaseField := inferInstanceAs (Field Base)

def rationalSeries : BaseField →+* ℚ⸨X⸩ := Base.subtype

lemma rationalSeries_injective : Function.Injective rationalSeries :=
  rationalSeries.injective

lemma rationalSeries_mem (r : BaseField) :
    rationalSeries r ∈ Base := r.prop

lemma base_packet (a : Vertex n) (r : BaseField) :
    IsPacket (fun _ : Shift a => ofBase (rationalSeries r)) := by
  constructor
  · intro w i
    rw [c_ofBase, c_ofBase, shear_snd]
    split
    · next h => rw [shear_of_snd_eq_zero _ h]
    · rfl
  · filter_upwards [mem_Base.mp (rationalSeries_mem r)] with p hp _
    refine mem_integralRing.mpr fun i => ?_
    rw [c_ofBase]; split
    · exact hp _
    · exact zero_mem _

def base (a : Vertex n) : BaseField →+* RingAt a where
  toFun r := ⟨_, base_packet a r⟩
  map_zero' := series_injective (origin a) (map_zero (ofBase.comp rationalSeries))
  map_one' := series_injective (origin a) (map_one (ofBase.comp rationalSeries))
  map_add' x y := series_injective (origin a) (map_add (ofBase.comp rationalSeries) x y)
  map_mul' x y := series_injective (origin a) (map_mul (ofBase.comp rationalSeries) x y)

lemma series_base (r : BaseField) (w : Shift a) :
    series w (base a r) = ofBase (rationalSeries r) := rfl

lemma coef_base (r : BaseField) (k) :
    coef k (base a r) = if k.2 = 0 then (rationalSeries r).coeff k.1 else 0 :=
  c_ofBase _ _

lemma res_base (r : BaseField) (m) :
    res m (base a r) = (rationalSeries r).coeff m := by
  simp [res, coef_base]

lemma face_base (f : a ⟶ b) (r : BaseField) :
    face f (base a r) = base b r := rfl

lemma D_tor_base (r : BaseField) (j) :
    D (some j) (base a r) = 0 := by
  refine coef_ext fun k => ?_
  rw [coef_D, coord_some, coef_base, map_zero]
  split
  · next h => simp [h]
  · exact mul_zero _


/-! ### Monomials and their estimates -/

def monoAt (a : Vertex n) (k : Lattice n) : RingAt a :=
  ⟨fun w => mono (shear w.val k) 1, show IsPacket _ from ⟨by
    intro w
    rw [show (origin a).val = ∅ from rfl, shear_empty]
    exact Rel.mono _ _,
    Eventually.of_forall fun _ _ => integralRing_mono _ (one_mem _)⟩⟩

lemma series_monoAt (w : Shift a) (k) :
    series w (monoAt a k) = mono (shear w.val k) 1 := rfl

lemma coef_monoAt (k l) :
    coef l (monoAt a k) = if k = l then 1 else 0 := by
  change c l (series (origin a) (monoAt a k)) = _
  rw [series_monoAt, show (origin a).val = ∅ from rfl, shear_empty, c_mono]
lemma monoAt_zero : monoAt a 0 = 1 :=
  coef_ext fun _ => by rw [coef_monoAt, coef_one]

lemma monoAt_mul (k l) :
    monoAt a k * monoAt a l = monoAt a (k+l) := by
  apply series_injective (origin a)
  rw [map_mul, series_monoAt, series_monoAt, series_monoAt, mono_mul, map_add, mul_one]

lemma monoAt_unit (k) : IsUnit (monoAt a k) :=
  isUnit_iff_exists_inv.mpr ⟨monoAt a (-k), by rw [monoAt_mul, add_neg_cancel, monoAt_zero]⟩

lemma D_monoAt (d : Dir n) (k) :
    D d (monoAt a k) = coord d k * monoAt a k := by
  refine coef_ext fun l => ?_
  rw [← zsmul_eq_mul, coef_D, map_zsmul, zsmul_eq_mul, coef_monoAt]
  split
  · subst l; rfl
  · rw [mul_zero, mul_zero]

lemma high_monoAt (k) (h : ∀ w : Shift a, i ≤ (shear w.val k).1) :
    High (monoAt a k) i :=
  fun w => (hasOrder_single _ _).mono (h w)

abbrev TopRing (n : ℕ) := RingAt (Vertex.full n)

def hor (M : ℕ) : Lattice n := (M, 0)
def vert (l : Fin n) : Lattice n := (1, Pi.single l 1)

def Q (M : ℕ) : TopRing n := monoAt _ (hor M)
def U (l : Fin n) : TopRing n := monoAt _ (vert l)
def V (M : ℕ) (l : Fin n) : TopRing n := monoAt _ (hor M - vert l)

lemma shear_hor (w) (M : ℕ) :
    shear w (hor M : Lattice n) = hor M :=
  shear_of_snd_eq_zero _ rfl

lemma shear_vert (w) (l : Fin n) :
    (shear w (vert l)).1 = 1 + if l ∈ w then 1 else 0 := by
  simp [shear, vert, Pi.single_apply]

variable {M : ℕ}

lemma highQ (hM : 5 ≤ M) : High (Q M : TopRing n) 1 :=
  high_monoAt _ fun w => by rw [shear_hor]; change 1 ≤ (M : ℤ); omega

lemma highU (l : Fin n) : High (U l) 1 :=
  high_monoAt _ fun w => by rw [shear_vert]; split <;> decide

lemma ratioV (hM : 5 ≤ M) (l : Fin n) :
    ∃ x, High x 1 ∧ V M l = U l * x := by
  refine ⟨monoAt _ (hor M - vert l - vert l), high_monoAt _ (fun w => ?_),
    by rw [U, monoAt_mul, add_sub_cancel, V]⟩
  rw [map_sub, map_sub, shear_hor, Prod.fst_sub, Prod.fst_sub, shear_vert]
  simp only [hor]
  split <;> omega

lemma highV (hM : 5 ≤ M) (l : Fin n) : High (V M l) 1 := by
  obtain ⟨x, hx, e⟩ := ratioV hM l
  rw [e]; exact ((highU l).mul hx).mono (by decide)

lemma UV (l : Fin n) : U l * V M l = Q M := by
  rw [U, V, monoAt_mul, add_sub_cancel, Q]
lemma U_unit (l : Fin n) : IsUnit (U l) := monoAt_unit _

lemma D_Q (m : Fin n) : D (some m) (Q M) = 0 := by
  simp [Q, D_monoAt, coord_some, hor]

lemma D_U (l m : Fin n) : D (some m) (U l) = (if l = m then 1 else 0) * U l := by
  simp [U, D_monoAt, coord_some, vert, Pi.single_apply, eq_comm (a := m)]

lemma D_V (l m : Fin n) : D (some m) (V M l) = -(if l = m then 1 else 0) * V M l := by
  simp [V, D_monoAt, coord_some, hor, vert, Pi.single_apply, eq_comm (a := m)]

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Detector.Tate
