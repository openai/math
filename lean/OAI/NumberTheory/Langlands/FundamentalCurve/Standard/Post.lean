module

public import OAI.NumberTheory.Langlands.Prime
public import OAI.NumberTheory.Langlands.PlacePt.PointRational
public import OAI.NumberTheory.Langlands.PointRestrict
public import OAI.NumberTheory.Langlands.FinPlace.Relative

/-!
# Sheets at a rational prime
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Post

/-!
A rational orbit is also partitioned by the field sheets. Count the compact
(K_F) orbits in a fixed time fiber. Over a place v there are precisely f_v such
orbits, by comparing time periods upstairs and downstairs. Thus the time-zero
stabilizers act trivially on the field sheets iff ∑f_v equals the full degree.
This recovers exactly when the prime is unramified, using only the
orbit/period description of stabilizers, no ordinary Galois inertia formula.
-/

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  {F : Type} [Field F] [NumberField F]

abbrev Above (F : Type) [Field F] [NumberField F] (p : FinPlace ℚ) :=
  {v : FinPlace F // v.restrict (algebraMap ℚ F) = p}

structure Setting (ι : ClosureHom ℚ F) (p : FinPlace ℚ) (x : PlacePt K) where
  base : x.rational = p
  b : Above F p → K
  atPlace (v) : (((1,b v) : TimeGroup K) • x).place ι = (v.val : Place F)

variable {ι : ClosureHom ℚ F} {p : FinPlace ℚ} {x : PlacePt K}

theorem setting (ι : ClosureHom ℚ F) (e : x.rational = p) :
    Nonempty (Setting ι p x) := by
  have ex (v : Above F p) : ∃ k : K, (((1,k) : TimeGroup K) • x).place ι = (v.val : Place F) := by
    obtain ⟨y,hy⟩ := PlacePt.place_surjective K ι v.val
    dsimp only at hy
    have h : x.rational = y.rational := by
      rw [e, ← y.restrict_rational ι, hy, Place.restrict_finite, v.property]
    obtain ⟨⟨t,k⟩,rfl⟩ := (PlacePt.rational_eq ..).mp h
    refine ⟨k, ?_⟩
    rw [← PlacePt.place_time_smul _ _ t, ← mul_smul, Prod.mk_mul_mk, mul_one, one_mul]
    exact hy
  choose b hb using ex
  exact ⟨⟨e,b,hb⟩⟩

abbrev fwd (g : K) : TimeGroup K := (1,g)

abbrev Sheet (F : Type) [Field F] [NumberField F] (p : FinPlace ℚ) :=
  Σ v : Above F p, ZMod (v.val.inertiaDeg ℚ)

scoped instance nz (v : FinPlace F) : NeZero (v.inertiaDeg ℚ) :=
  ⟨(v.inertiaDeg_pos _).ne'⟩

namespace Setting
variable (s : Setting ι p x)

abbrev start (v : Above F p) := fwd (s.b v) • x

def Reach (g : K) (v : Above F p) (n : ℤ) : Prop :=
  ∃ z : ZF K ι, ZF.subtype K ι z • s.start v = fwd g⁻¹ • x ∧
    z.1.toAdd = n • p.toPlace.period

def Reads (g : K) (c : Sheet F p) : Prop :=
  ∃ n : ℤ, (n : ZMod _) = c.2 ∧ s.Reach g c.1 n

theorem periods (v : Above F p) (n : ℤ) :
    (n • p.toPlace.period ∈ (v.val : Place F).times) ↔
      (n : ZMod (v.val.inertiaDeg ℚ)) = 0 := by
  rw [Place.finite_times, AddSubgroup.mem_zmultiples_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [← FinPlace.q_pow_inertiaDeg v.property]
  rw [Nat.cast_pow, Real.log_pow, Place.finite_period, dvd_def]
  refine exists_congr fun m => ?_
  erw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, mul_left_inj' (Place.finite_period_pos p).ne',
    mul_comm (m : ℝ), eq_comm]
  exact_mod_cast Iff.rfl

theorem shift_test {g : K} {v : Above F p} {n : ℤ} (h : s.Reach g v n) (m : ℤ) :
    s.Reach g v m ↔ (m : ZMod (v.val.inertiaDeg ℚ)) = n := by
  obtain ⟨z,e,t⟩ := h
  rw [← sub_eq_zero, ← Int.cast_sub, ← periods,
    ← show (s.start v).place ι = v.val from s.atPlace v,
    PlacePt.place_times]
  constructor
  · rintro ⟨w,f,r⟩
    refine ⟨z⁻¹ * w, ?_, ?_⟩
    · rw [PlacePt.mem_DF, PlacePt.mem_D, map_mul, mul_smul, f, ← e, map_inv, inv_smul_smul]
    · simp [r,t,add_mul,sub_eq_add_neg, add_comm]
  · rintro ⟨w,f,r⟩
    refine ⟨z * w, ?_, ?_⟩
    · rw [PlacePt.mem_DF, PlacePt.mem_D] at f
      rw [map_mul, mul_smul, f, e]
    · simp [t,r,sub_smul]

theorem reaches_place {g : K} {v : Above F p} {n : ℤ} (h : s.Reach g v n) :
    (fwd g⁻¹ • x).place ι = (v.val : Place F) := by
  obtain ⟨z,e,_⟩ := h
  rw [← e, PlacePt.place_smul]
  exact s.atPlace _
theorem single {g : K} {c d} (h : s.Reads g c) (h' : s.Reads g d) : c = d := by
  rcases c with ⟨v,a⟩
  rcases d with ⟨u,b⟩
  obtain ⟨m,e,h⟩ := h
  obtain ⟨n,f,h'⟩ := h'
  dsimp only at *
  have vu : v = u := Subtype.ext (Place.finite.inj
    ((s.reaches_place h).symm.trans (s.reaches_place h')))
  subst vu
  rw [← e, ← f, (s.shift_test h n).mp h']

theorem reads (g : K) : ∃ c, s.Reads g c := by
  have e := ((fwd g⁻¹ • x).restrict_rational ι).trans
    ((PlacePt.rational_smul ..).trans s.base)
  obtain ⟨v,h⟩ : ∃ v : Above F p, (fwd g⁻¹ • x).place ι = (v.val : Place F) := by
    cases d : (fwd g⁻¹ • x).place ι <;> rw [d] at e
    · exact ⟨⟨_, Place.finite.inj e⟩,rfl⟩
    · cases e
  obtain ⟨z,e⟩ := (PlacePt.place_eq_place ..).mp ((s.atPlace v).trans h.symm)
  have t : z.1.toAdd ∈ (Place.finite p).times := by
    erw [← s.base, PlacePt.rational_times]
    refine ⟨(fwd g⁻¹)⁻¹ * (ZF.subtype K ι z * fwd (s.b v)), ?_, ?_⟩
    · erw [PlacePt.mem_D, mul_smul, mul_smul, e, inv_smul_smul]
    · change ((1 : Multiplicative ℝ)⁻¹ * (z.1 * 1)).toAdd = _
      rw [inv_one, one_mul, mul_one]
  obtain ⟨m,w⟩ := t
  exact ⟨⟨v,m⟩,m,rfl,z,e,w.symm⟩

theorem all (c : Sheet F p) : ∃ g, s.Reads g c := by
  rcases c with ⟨v,a⟩
  obtain ⟨m,rfl⟩ := ZMod.intCast_surjective a
  let z : ZF K ι := (Multiplicative.ofAdd (m • p.toPlace.period),1)
  obtain ⟨d,dh,dt⟩ := (PlacePt.rational_times x z.1.toAdd).mp (by
    rw [s.base]
    exact ⟨m,rfl⟩)
  let u := ZF.subtype K ι z * fwd (s.b v)
  have e : (u * d⁻¹).1 = 1 := by
    change z.1 * 1 * d.1⁻¹ = 1
    rw [mul_one, Multiplicative.toAdd.injective dt, mul_inv_cancel]
  refine ⟨(u * d⁻¹).2⁻¹,m,rfl,z,?_,rfl⟩
  rw [inv_inv, show fwd (u * d⁻¹).2 = _ from Prod.ext e.symm rfl, mul_smul,
    inv_smul_eq_iff.mpr ((PlacePt.mem_D ..).mp dh).symm]
  exact (mul_smul ..).symm

def code (g : K) := (s.reads g).choose
theorem coded (g) : s.Reads g (s.code g) := (s.reads g).choose_spec

theorem code_eq (g h : K) :
    s.code g = s.code h ↔
      ∃ k ∈ KF K ι, fwd k • fwd g⁻¹ • x = fwd h⁻¹ • x := by
  constructor
  · intro e
    obtain ⟨m,b,r⟩ := s.coded h
    obtain ⟨n,c,z,f,t⟩ : s.Reads g (s.code h) := e ▸ s.coded g
    obtain ⟨w,j,u⟩ := (s.shift_test r n).mpr (c.trans b.symm)
    have a : fwd ↑(w * z⁻¹).2 = ZF.subtype K ι (w * z⁻¹) :=
      Prod.ext (by change 1 = w.1 * z.1⁻¹; rw [Multiplicative.toAdd.injective
        (u.trans t.symm), mul_inv_cancel]) rfl
    exact ⟨_, (w * z⁻¹).2.property, by rw [a, map_mul, map_inv, mul_smul, ← f, inv_smul_smul, j]⟩
  · rintro ⟨k,hk,e⟩
    refine s.single ?_ (s.coded h)
    obtain ⟨n,c,z,f,t⟩ := s.coded g
    refine ⟨n,c,(1,⟨k,hk⟩) * z, ?_, ?_⟩
    · rw [map_mul, mul_smul, f]; exact e
    · change (1 * z.1).toAdd = _
      rwa [one_mul]
def post : K ⧸ (KF K ι).toSubgroup → Sheet F p :=
  Quotient.lift s.code (by
    intro g h e
    have t := (KF K ι).toSubgroup.inv_mem ((QuotientGroup.leftRel_apply).mp e)
    rw [mul_inv_rev, inv_inv] at t
    refine (s.code_eq g h).mpr ⟨_, t, ?_⟩
    rw [← mul_smul, fwd, fwd, Prod.mk_mul_mk, one_mul, mul_inv_cancel_right])

theorem surjective : Function.Surjective s.post := by
  intro c
  obtain ⟨g,h⟩ := s.all c
  exact ⟨g, s.single (s.coded _) h⟩

theorem injective (good : goodPrime K p (KF K ι)) : Function.Injective s.post := by
  rintro ⟨g⟩ ⟨h⟩ e
  obtain ⟨k,hk,r⟩ := (s.code_eq g h).mp e
  apply Quotient.sound
  apply QuotientGroup.leftRel_apply.mpr
  have d := good (fwd h⁻¹ • x) ((PlacePt.rational_smul ..).trans s.base) (k * (g⁻¹ * h)) (by
    rw [PlacePt.mem_D]
    change fwd _ • _ = _
    rw [← mul_smul, fwd, fwd, Prod.mk_mul_mk, one_mul, mul_assoc k,
      mul_inv_cancel_right, ← r]
    rw [← mul_smul, fwd, Prod.mk_mul_mk, one_mul])
  exact ((KF K ι).toSubgroup.mul_mem_cancel_left hk).mp d
theorem mem (inj : Function.Injective s.post) (k) (h : fwd k ∈ x.D) : k ∈ KF K ι := by
  have t : (↑(k⁻¹) : K ⧸ (KF K ι).toSubgroup) = ↑(1 : K) := by
    apply inj
    refine (s.code_eq k⁻¹ 1).mpr ⟨1,(KF K ι).one_mem,?_⟩
    rw [inv_inv, (x.mem_D _).mp h, inv_one]
  have := QuotientGroup.leftRel_apply.mp (Quotient.exact t)
  rwa [inv_inv, mul_one] at this

end Setting
theorem count :
    Nat.card (Sheet F p) = Module.finrank ℚ F ↔ p.Unram F := by
  have e : Nat.card (Sheet F p) = ∑ w : Above F p, w.val.inertiaDeg ℚ := by
    simp [Nat.card_eq_fintype_card, Sheet, Fintype.card_sigma]
  rw [e, ← FinPlace.sum_ramIdx_mul_inertiaDeg (L := F) (v := p)]
  rw [Finset.sum_eq_sum_iff_of_le (by
    intro i _
    exact Nat.le_mul_of_pos_left _ (i.val.ramIdx_pos _))]
  constructor
  · intro h v hv
    apply Nat.eq_of_mul_eq_mul_right (v.inertiaDeg_pos ℚ)
    rw [one_mul]
    exact (h ⟨v,hv⟩ (Finset.mem_univ _)).symm
  · intro h i _
    rw [h i.val i.property, one_mul]

theorem good_iff (index : (KF K ι).toSubgroup.index = Module.finrank ℚ F) :
    goodPrime K p (KF K ι) ↔ p.Unram F := by
  rw [← count, ← index]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := PlacePt.place_surjective K (.id ℚ) p
    obtain ⟨s⟩ := setting ι (show x.rational = p from hx)
    exact (Nat.card_congr (Equiv.ofBijective s.post ⟨s.injective h,s.surjective⟩)).symm
  · intro h x hx
    obtain ⟨s⟩ := setting ι hx
    exact s.mem (s.surjective.bijective_of_nat_card_le h.ge).1

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Post
