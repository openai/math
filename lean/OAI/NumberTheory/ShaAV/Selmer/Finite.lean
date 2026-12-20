module

public import OAI.NumberTheory.ShaAV.Statement.Selmer
public import OAI.NumberTheory.ShaAV.Statement.Restrict
public import OAI.NumberTheory.ShaAV.Statement.Points
public import OAI.NumberTheory.ShaAV.Pow.API

public section

noncomputable section

namespace SAV.AbVar

variable {k : Type} [Field k] (A : AbVar k)
  (K : Type) [Field K] [Algebra k K]
  {L : Type} [Field L] [Algebra k L]
  (n : ℕ)

theorem mkHn_eq_zero (z : A.Zn K n) :
    A.mkHn K n z = 0 ↔ ∃ Q, n • Q = 0 ∧ A.d K Q = z.val :=
  QuotientAddGroup.eq_zero_iff _

theorem smul_Hn (x : A.Hn K n) : n • x = 0 := by
  obtain ⟨z, rfl⟩ := A.mkHn_surjective K n x
  rw [← map_nsmul, show n • z = 0 from Subtype.ext z.property, map_zero]

section restriction

variable {K}

theorem resHn_mk (f : Lift k K L) (z : A.Zn K n) :
    A.resHn f n (A.mkHn K n z) = A.mkHn L n (A.resZn f n z) :=
  rfl

/-- Independence of the lift. -/
theorem resHn_eq (f g : Lift k K L) (h : f.base = g.base) :
    A.resHn f n = A.resHn g n := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z, rfl⟩ := A.mkHn_surjective K n x
  rw [resHn_mk, resHn_mk, ← sub_eq_zero, ← map_sub, mkHn_eq_zero]
  exact A.resZ_difference f g h n _ z.property

theorem resHn_id (x : A.Hn K n) : A.resHn (Lift.id k K) n x = x := by
  obtain ⟨z, rfl⟩ := A.mkHn_surjective K n x
  rw [resHn_mk]
  exact congrArg (A.mkHn K n) (Subtype.ext (A.resZ_id _))

theorem resHn_comp {M : Type} [Field M] [Algebra k M] (g : Lift k L M) (f : Lift k K L)
    (x : A.Hn K n) :
    A.resHn (g.comp f) n x = A.resHn g n (A.resHn f n x) := by
  obtain ⟨z, rfl⟩ := A.mkHn_surjective K n x
  rw [resHn_mk, resHn_mk, resHn_mk]
  exact congrArg (A.mkHn M n) (Subtype.ext (A.resZ_comp g f _))

end restriction

/-- Map forgetting the level constraint on coefficients. -/
def toWC : A.Hn K n →+ A.H1 K :=
  QuotientAddGroup.map _ _ (A.Zn K n).subtype (by
    rintro z ⟨Q, -, eQ⟩
    exact ⟨Q, eQ⟩)

theorem toWC_mk (z : A.Zn K n) :
    A.toWC K n (A.mkHn K n z) = A.mkClass K z.val := by
  rfl

theorem toWC_res (f : Lift k K L) (x : A.Hn K n) :
    A.toWC L n (A.resHn f n x) = A.res f (A.toWC K n x) := by
  obtain ⟨z, rfl⟩ := A.mkHn_surjective K n x
  rfl

theorem toWC_inc {m : ℕ} (h : n ∣ m) (x : A.Hn K n) :
    A.toWC K m (A.incHn K h x) = A.toWC K n x := by
  obtain ⟨z, rfl⟩ := A.mkHn_surjective K n x
  rfl

section kummer

variable {A K n} {P : A.Point K} {x : A.Hn K n}

theorem IsKummer.unique (h : A.IsKummer K n P x) {y} (h' : A.IsKummer K n P y) :
    x = y := by
  obtain ⟨Q, hQ, z, eQ, rfl⟩ := h
  obtain ⟨R, hR, z', eR, rfl⟩ := h'
  rw [← sub_eq_zero, ← map_sub, mkHn_eq_zero]
  exact ⟨Q - R, by rw [smul_sub, hQ, hR, sub_self], by rw [map_sub, eQ, eR]; rfl⟩

theorem IsKummer.zero (h : A.IsKummer K n P x) : A.toWC K n x = 0 := by
  obtain ⟨Q, -, z, eQ, rfl⟩ := h
  rw [toWC_mk, mkClass_eq_zero]
  exact ⟨Q, eQ⟩

theorem IsKummer.res (h : A.IsKummer K n P x) (f : Lift k K L) :
    A.IsKummer L n (A.map f.base P) (A.resHn f n x) := by
  obtain ⟨Q, hQ, z, eQ, rfl⟩ := h
  exact ⟨A.map f.top Q, by rw [← map_nsmul, hQ]; exact A.map_toClosure f P,
    A.resZn f n z, by rw [← resZ_d, eQ]; rfl, rfl⟩

end kummer

/-- The kernel of the forgetful map is the Kummer image. -/
theorem toWC_eq_zero [CharZero K] (x : A.Hn K n) :
    A.toWC K n x = 0 ↔ ∃ P, A.IsKummer K n P x := by
  refine ⟨?_, fun ⟨_, h⟩ => h.zero⟩
  obtain ⟨z, rfl⟩ := A.mkHn_surjective K n x
  rw [toWC_mk, mkClass_eq_zero]
  rintro ⟨Q, eQ⟩
  have : A.d K (n • Q) = 0 := by rw [map_nsmul, eQ]; exact z.property
  obtain ⟨P, hP⟩ := (A.d_eq_zero_iff _).mp this
  exact ⟨P, Q, hP.symm, z, eQ, rfl⟩

section power

variable {n} [CharZero k] [PowAPI]

/-- Any class killed by n lifts to A[n]-cohomology. -/
theorem mem_range_toWC (hn : 0 < n) (x : A.H1 K) :
    x ∈ (A.toWC K n).range ↔ n • x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [← map_nsmul, smul_Hn, map_zero]
  · obtain ⟨z, rfl⟩ := A.mkClass_surjective K x
    rw [← map_nsmul, mkClass_eq_zero]
    rintro ⟨Q, eQ⟩
    obtain ⟨R, rfl⟩ := PowAPI.surj A _ hn Q
    change A.d K (n • R) = _ at eQ
    let y : A.Zn K n := ⟨z - A.d K R, by
      change n • _ = 0
      rw [smul_sub, ← map_nsmul, eQ, sub_self]⟩
    refine ⟨A.mkHn K n y, ?_⟩
    rw [toWC_mk]
    change A.mkClass K (z - _) = _
    rw [map_sub, (A.mkClass_eq_zero _).mpr ⟨R, rfl⟩, sub_zero]

variable [CharZero K]

theorem exists_isKummer (hn : 0 < n) (P : A.Point K) : ∃ x, A.IsKummer K n P x := by
  obtain ⟨Q, hQ⟩ := PowAPI.surj A _ hn (A.toGeom K P)
  change n • Q = _ at hQ
  let z : A.Zn K n := ⟨A.d K Q, by
    change n • _ = 0
    rw [← map_nsmul, hQ, d_eq_zero_iff]
    exact ⟨P, rfl⟩⟩
  exact ⟨_, Q, hQ, z, rfl, rfl⟩

/-- Kummer map. -/
def pointHn (hn : 0 < n) : A.Point K →+ A.Hn K n where
  toFun P := (A.exists_isKummer K hn P).choose
  map_zero' := (A.exists_isKummer K hn _).choose_spec.unique (A.isKummer_zero _ _)
  map_add' P Q := (A.exists_isKummer K hn _).choose_spec.unique
    ((A.exists_isKummer K hn P).choose_spec.add (A.exists_isKummer K hn Q).choose_spec)

theorem isKummer_pointHn (hn : 0 < n) (P : A.Point K) :
    A.IsKummer K n P (A.pointHn K hn P) :=
  (A.exists_isKummer K hn P).choose_spec

theorem isKummer_iff (hn : 0 < n) (P : A.Point K) (x : A.Hn K n) :
    A.IsKummer K n P x ↔ A.pointHn K hn P = x := by
  exact ⟨(A.isKummer_pointHn K hn P).unique, fun h => h ▸ A.isKummer_pointHn K hn P⟩

/-- Kernel of the Kummer map. -/
theorem pointHn_eq_zero (hn : 0 < n) (P : A.Point K) :
    A.pointHn K hn P = 0 ↔ ∃ Q, n • Q = P := by
  constructor
  · rw [← isKummer_iff]
    rintro ⟨R, hR, z, eR, hz⟩
    obtain ⟨T, hT, eT⟩ := (A.mkHn_eq_zero K n z).mp hz
    have : A.d K (R - T) = 0 := by rw [map_sub, eR, eT, sub_self]
    obtain ⟨Q, hQ⟩ := (A.d_eq_zero_iff _).mp this
    exact ⟨Q, A.map_injective (toClosure k K) (by
      rw [map_nsmul, hQ, smul_sub, hR, hT, sub_zero]; rfl)⟩
  · rintro ⟨Q, rfl⟩
    rw [map_nsmul, smul_Hn]

/-- Kummer map written on the quotient by n. -/
def kummerQuot (hn : 0 < n) : A.Point K ⧸ (nsmulAddMonoidHom n).range →+ A.Hn K n :=
  QuotientAddGroup.lift _ (A.pointHn K hn) (fun P => (A.pointHn_eq_zero K hn P).mpr)

theorem kummerQuot_mk (hn : 0 < n) (P : A.Point K) :
    A.IsKummer K n P (A.kummerQuot K hn P) :=
  A.isKummer_pointHn K hn P

theorem kummerQuot_injective (hn : 0 < n) : Function.Injective (A.kummerQuot K hn) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨P, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  exact fun h => (QuotientAddGroup.eq_zero_iff P).mpr ((A.pointHn_eq_zero K hn P).mp h)

theorem mem_range_kummerQuot (hn : 0 < n) (x : A.Hn K n) :
    x ∈ (A.kummerQuot K hn).range ↔ ∃ P, A.IsKummer K n P x := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨P, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
    exact ⟨P, A.kummerQuot_mk K hn P⟩
  · rintro ⟨P, h⟩
    exact ⟨P, (A.kummerQuot_mk K hn P).unique h⟩

end power

variable [NumberField K]

/-- The Selmer group is exactly the preimage of Sha. -/
theorem mem_sel_iff (x : A.Hn K n) : x ∈ A.Sel K n ↔ A.toWC K n x ∈ A.Sha K := by
  rw [mem_Sha_iff]
  exact forall_congr' fun v => by rw [← toWC_res, toWC_eq_zero]

theorem smul_sel (x : A.Sel K n) : n • x = 0 :=
  Subtype.ext (A.smul_Hn K n x.val)

/-- Projection to Sha. -/
def toSha : A.Sel K n →+ A.Sha K :=
  ((A.toWC K n).comp (A.Sel K n).subtype).codRestrict _ (fun x =>
    (A.mem_sel_iff K n x.val).mp x.property)

theorem toSha_val (x : A.Sel K n) : (A.toSha K n x).val = A.toWC K n x.val := by
  rfl

theorem toSha_transition (p : ℕ) {i j : ℕ} (h : i ≤ j) (x : A.Sel K (p ^ i)) :
    A.toSha K _ (A.transition K p i j h x) = A.toSha K _ x :=
  Subtype.ext (A.toWC_inc K _ _ _)

variable {n} [CharZero k] [PowAPI]

theorem mem_sel_kummerQuot (hn : 0 < n) (x : A.Hn K n) :
    x ∈ A.Sel K n ↔ ∀ v : Place K, A.resHn (v.lift k) n x ∈ (A.kummerQuot v.Completion hn).range :=
  forall_congr' fun _ => (A.mem_range_kummerQuot _ hn _).symm

theorem mem_range_toSha (hn : 0 < n) (x : A.Sha K) :
    x ∈ (A.toSha K n).range ↔ n • x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [← map_nsmul, smul_sel, map_zero]
  · intro hx
    obtain ⟨y, hy⟩ := (A.mem_range_toWC K hn x.val).mpr (congrArg Subtype.val hx)
    have : y ∈ A.Sel K n := (A.mem_sel_iff K n y).mpr (hy.symm ▸ x.property)
    exact ⟨⟨y, this⟩, Subtype.ext hy⟩

/-- Kummer map to Sel. -/
def pointSel (hn : 0 < n) : A.Point K →+ A.Sel K n :=
  (A.pointHn K hn).codRestrict _ fun P =>
    (A.mem_sel_iff K n _).mpr (by rw [(A.isKummer_pointHn K hn P).zero]; exact AddSubgroup.zero_mem _)

theorem isKummer_pointSel (hn : 0 < n) (P : A.Point K) :
    A.IsKummer K n P (A.pointSel K hn P).val :=
  A.isKummer_pointHn K hn P

theorem pointSel_eq_zero (hn : 0 < n) (P : A.Point K) :
    A.pointSel K hn P = 0 ↔ ∃ Q, n • Q = P :=
  Subtype.ext_iff.trans (A.pointHn_eq_zero K hn P)

theorem toSha_eq_zero (hn : 0 < n) (x : A.Sel K n) :
    A.toSha K n x = 0 ↔ ∃ P, A.pointSel K hn P = x := by
  rw [Subtype.ext_iff, toSha_val, AddSubgroup.coe_zero, toWC_eq_zero]
  refine exists_congr fun P => ?_
  rw [Subtype.ext_iff]
  exact A.isKummer_iff K hn P x.val

omit [PowAPI] in
theorem level_pos (p : ℕ) [Fact p.Prime] (i : ℕ) : 0 < p ^ i :=
  pow_pos (Fact.out : p.Prime).pos i

/-- On points the Selmer transition corresponds to multiplication. -/
theorem transition_pointSel (p : ℕ) [Fact p.Prime] {i j : ℕ} (h : i ≤ j) (P : A.Point K) :
    A.transition K p i j h (A.pointSel K (level_pos p i) P) =
      A.pointSel K (level_pos p j) (p ^ (j - i) • P) := by
  have e : p ^ j = p ^ (j - i) * p ^ i := by rw [← pow_add, Nat.sub_add_cancel h]
  exact Subtype.ext (((A.isKummer_pointSel K (level_pos p i) P).inc e).unique
    (A.isKummer_pointSel K (level_pos p j) _))

end SAV.AbVar
