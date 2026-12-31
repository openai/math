module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Linear
public import OAI.NumberTheory.Langlands.ResidueBundle
import OAI.NumberTheory.Langlands.LatticeModifications.Transitive
import OAI.NumberTheory.Langlands.Diagonals
import OAI.NumberTheory.Langlands.WittVector.Unit

/-! # Ghost gauges: first and higher digits -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lat
open _root_.CategoryTheory AG

variable {p : ℕ} [Fact p.Prime] {n r : ℕ} {R : Type} [CommRing R]
  [ZeroCast R p] [PerfectRing R p]
  {L M : Lat p n R} {g g' : MatUnit n (Ghost p R)}

lemma exists_gaugeEquiv (d : L.sub ≃ₗ[WittVector p R] M.sub) :
    ∃ g, ∃ h : L.gauge g = M, gaugeEquiv g h = d := by
  obtain ⟨a, ha⟩ := (existsUnique_aut d).exists
  obtain ⟨g,rfl⟩ := MatUnit.aut.surjective a
  exact ⟨g, transport_eq d _ ha, LinearEquiv.ext fun x =>
    Subtype.ext ((gaugeEquiv_val ..).trans (ha x))⟩


lemma diffCriterion (r : ℕ) (h : L.gauge g = M) (h' : L.gauge g' = M) :
    L.SameJet r g g' ↔ ∀ x : L.sub, (gaugeEquiv g h x - gaugeEquiv g' h' x).val ∈
      (shrinkBy r M).sub := by
  subst M
  simp only [AddSubgroupClass.coe_sub, gaugeEquiv_val]
  exact ⟨fun e x => e.sub r le_rfl _ x.property,
    fun e => ⟨h'.symm, fun m hm x hx =>
      shrinkBy_anti (L.gauge g) (by exact_mod_cast hm : (m:ℤ) ≤ r) (e ⟨x,hx⟩)⟩⟩

lemma mem_shrinkBy_nat (r : ℕ) (x : L.sub) :
    x.val ∈ (shrinkBy r L).sub ↔ ∃ y : L.sub, (p : WittVector p R)^r • y = x := by
  simp only [shrink_def, mem_transport, scale_nat]
  exact ⟨fun ⟨y,hy,e⟩ => ⟨⟨y,hy⟩,Subtype.ext e⟩,
    fun ⟨y,e⟩ => ⟨_,y.property,congrArg Subtype.val e⟩⟩

omit [ZeroCast R p] [PerfectRing R p] in
lemma p_pow_inj (r : ℕ) {x y : L.sub}
    (h : (p : WittVector p R)^r • x = (p : WittVector p R)^r • y) : x = y := by
  refine Subtype.ext ((scale (p := p) (r : ℤ)).injective ?_)
  rw [scale_nat, scale_nat]
  exact congrArg Subtype.val h

lemma gaugeEquiv_one (x : L.sub) : gaugeEquiv 1 L.gauge_one x = x := by
  apply Subtype.ext
  simp [gaugeEquiv_val]


lemma SameJet.loop (s : L.SameJet r g 1) : L.gauge g = L := s.tgt.trans L.gauge_one

private lemma deriv_aux (s : L.SameJet r g 1) :
    ∃ d : L.sub →ₗ[WittVector p R] L.sub, ∀ x,
      (p : WittVector p R)^r • d x = gaugeEquiv g s.loop x - x := by
  have h := (diffCriterion r s.loop L.gauge_one).mp s
  simp only [mem_shrinkBy_nat, gaugeEquiv_one] at h
  choose d hd using h
  refine ⟨⟨⟨d,?_⟩,?_⟩,hd⟩
  · intro x y
    apply p_pow_inj r; rw [smul_add, hd, hd, hd, map_add]; abel
  · intro a x
    change d _ = a • d x
    apply p_pow_inj r; rw [smul_comm, hd, hd, map_smul, smul_sub]

def deriv (s : L.SameJet r g 1) : L.sub →ₗ[WittVector p R] L.sub := (deriv_aux s).choose

lemma deriv_apply (s : L.SameJet r g 1) (x) :
    (p : WittVector p R)^r • deriv s x = gaugeEquiv g s.loop x - x :=
  (deriv_aux s).choose_spec x


lemma gaugeEquiv_mul {N : Lat p n R} (h : L.gauge g = M) (h' : M.gauge g' = N)
    (hm : L.gauge (g'*g) = N) (x : L.sub) :
    gaugeEquiv (g'*g) hm x = gaugeEquiv g' h' (gaugeEquiv g h x) := by
  apply Subtype.ext
  rw [gaugeEquiv_val, gaugeEquiv_val, gaugeEquiv_val, map_mul]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Lat

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lat
open _root_.CategoryTheory AG

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n r : ℕ} {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
  {L M N : Lat p n A} {a b c : lat p k n A} {g g' : MatUnit n (Ghost p A)}

abbrev resDigit (a : lat p k n A) := (lat.red p k n).obj a

variable (ea : L.pt = a) (eb : M.pt = b)

omit [ZeroCast k p] [PerfectRing k p] [PerfectRing A p] in
private lemma surj_c : Function.Surjective (WittVector.constantCoeff (p := p) (R := A)) :=
  fun x => ⟨WittVector.teichmuller p x, by simp⟩

lemma surjective_residue : Function.Surjective (lat.residue ea) :=
  (lat.isBC_residue ea).surjective_of_ringHom surj_c

lemma residue_zero_iff (x : L.sub) :
    lat.residue ea x = 0 ↔ x.val ∈ (shrinkBy 1 L).sub := by
  rw [← lat.redEquiv_red, ← red_zero_shrink, LinearEquiv.map_eq_zero_iff]

def resAct (h : L.gauge g = M) : resDigit a ≃ₗ[A] resDigit b :=
  (lat.isBC_residue ea).compare ((lat.isBC_residue eb).comp (IsBC.equiv (gaugeEquiv g h)))

lemma resAct_residue (h : L.gauge g = M) (x : L.sub) :
    resAct ea eb h (lat.residue ea x) = lat.residue eb (gaugeEquiv g h x) :=
  (lat.isBC_residue ea).compare_apply ((lat.isBC_residue eb).comp (IsBC.equiv (gaugeEquiv g h))) x

lemma resAct_eq_iff (h : L.gauge g = M) (h' : L.gauge g' = M) :
    resAct ea eb h = resAct ea eb h' ↔ L.SameJet 1 g g' := by
  have D := diffCriterion 1 h h'
  simp only [Nat.cast_one, ← residue_zero_iff eb, _root_.map_sub,
    sub_eq_zero, ← resAct_residue ea eb] at D
  rw [D, LinearEquiv.ext_iff, (surjective_residue ea).forall]

lemma exists_resAct (f : resDigit a ≃ₗ[A] resDigit b) :
    ∃ g, ∃ h : L.gauge g = M, resAct ea eb h = f := by
  obtain ⟨d,hd⟩ := (lat.isBC_residue ea).exists_equiv_of_quotient
    (lat.isBC_residue eb) L.rank M.rank surj_c
    (fun _ => (WittVector.isUnit_iff_coeff_zero _).mpr) f
  obtain ⟨g,h,rfl⟩ := exists_gaugeEquiv d
  refine ⟨g,h,LinearEquiv.ext fun x => ?_⟩
  obtain ⟨x,rfl⟩ := surjective_residue ea x
  rw [resAct_residue, hd]


lemma resAct_mul (ec : N.pt = c) (h : L.gauge g = M) (h' : M.gauge g' = N)
    (hm : L.gauge (g'*g) = N) (v : resDigit a) :
    resAct ea ec hm v = resAct eb ec h' (resAct ea eb h v) := by
  obtain ⟨x,rfl⟩ := surjective_residue ea v
  rw [resAct_residue, resAct_residue, resAct_residue, gaugeEquiv_mul h h']

def tan (s : L.SameJet r g 1) : resDigit a →ₗ[A] resDigit a :=
  (lat.isBC_residue ea).lift ((lat.residue ea).comp (deriv s))

lemma tan_residue (s : L.SameJet r g 1) (x : L.sub) :
    tan ea s (lat.residue ea x) = lat.residue ea (deriv s x) :=
  (lat.isBC_residue ea).lift_apply ((lat.residue ea).comp (deriv s)) x

lemma tan_eq_iff (s : L.SameJet r g 1) (s' : L.SameJet r g' 1) :
    tan ea s = tan ea s' ↔ L.SameJet (r+1) g g' := by
  rw [LinearMap.ext_iff, (surjective_residue ea).forall,
    ← Nat.cast_succ, diffCriterion (r+1) s.loop s'.loop]
  refine forall_congr' fun x => ?_
  have e : (p : WittVector p A)^r • (deriv s x - deriv s' x) =
      gaugeEquiv g s.loop x - gaugeEquiv g' s'.loop x := by
    rw [smul_sub,deriv_apply,deriv_apply]; abel
  rw [tan_residue,tan_residue,← sub_eq_zero,← _root_.map_sub,residue_zero_iff,← e,
    ← Nat.cast_one (R := ℤ),mem_shrinkBy_nat,mem_shrinkBy_nat]
  refine exists_congr fun y => ?_
  rw [pow_add,mul_smul]
  exact ⟨fun h => by rw [h], p_pow_inj _⟩

lemma tan_mul (hr : 0 < r) (s : L.SameJet r g 1) (s' : L.SameJet r g' 1)
    (m : L.SameJet r (g'*g) 1) :
    tan ea m = tan ea s + tan ea s' := by
  rw [LinearMap.ext_iff,(surjective_residue ea).forall]
  intro x
  have hx : lat.residue ea (gaugeEquiv g s.loop x) = lat.residue ea x := by
    rw [← resAct_residue ea ea,
      (resAct_eq_iff ea ea s.loop L.gauge_one).mpr (s.lower (by exact_mod_cast hr)),
      resAct_residue,gaugeEquiv_one]
  have e : deriv m x = deriv s x + deriv s' (gaugeEquiv g s.loop x) := by
    apply p_pow_inj r
    rw [smul_add,deriv_apply,deriv_apply,deriv_apply,gaugeEquiv_mul s.loop s'.loop]
    abel
  rw [tan_residue,LinearMap.add_apply,e,map_add,← tan_residue,← tan_residue,hx]


lemma exists_tan (hr : 0 < r) (f : resDigit a →ₗ[A] resDigit a) :
    ∃ g, ∃ s : L.SameJet r g 1, tan ea s = f := by
  let := Module.compHom (resDigit a) (WittVector.constantCoeff (p := p) (R := A))
  have := L.rank.projective
  let h := lat.residue ea
  let t := f.comp h
  let h' : L.sub →ₗ[WittVector p A] resDigit a :=
    ⟨h.toAddMonoidHom, fun x y => map_smulₛₗ h x y⟩
  let t' : L.sub →ₗ[WittVector p A] resDigit a :=
    ⟨t.toAddMonoidHom, fun x y => map_smulₛₗ t x y⟩
  obtain ⟨d,hd⟩ := Module.projective_lifting_property h' t' (surjective_residue ea)
  let u : L.sub →ₗ[WittVector p A] L.sub := LinearMap.id + (p : WittVector p A)^r • d
  have red (x) : h (u x) = h x := by
    simp only [u,LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
      map_add,map_smulₛₗ,map_pow,map_natCast]
    simp [ZeroCast.eq_zero A p, zero_pow (Nat.ne_of_gt hr)]
  have surj := (lat.isBC_residue ea).surjective_of_quotient
    (lat.isBC_residue ea) L.rank.toFiniteProjective surj_c
    (fun _ => (WittVector.isUnit_iff_coeff_zero _).mpr)
    u LinearMap.id red Function.surjective_id
  obtain ⟨g,hg,e⟩ := exists_gaugeEquiv (LinearEquiv.ofBijective u
    ⟨L.rank.injective_of_surjective L.rank surj,surj⟩)
  have spec (x) : gaugeEquiv g hg x - x = (p : WittVector p A)^r • d x := by
    rw [e]
    exact add_sub_cancel_left x _
  have s : L.SameJet r g 1 := by
    rw [diffCriterion r hg L.gauge_one]
    intro x
    rw [gaugeEquiv_one,mem_shrinkBy_nat]
    exact ⟨_,(spec x).symm⟩
  refine ⟨g,s,LinearMap.ext fun x => ?_⟩
  obtain ⟨x,rfl⟩ := surjective_residue ea x
  have e : deriv s x = d x := p_pow_inj r ((deriv_apply s x).trans (spec x))
  rw [tan_residue,e]
  exact DFunLike.congr_fun hd x


variable (φ : A ⟶ B) {a' b' : lat p k n B}
  (fa : (L.map φ.hom.toRingHom).pt = a') (fb : (M.map φ.hom.toRingHom).pt = b')
  (ha : (lat p k n).map φ a = a') (hb : (lat p k n).map φ b = b')

omit [PerfectRing k p] in
private lemma gaugeEquiv_baseMap (h : L.gauge g = M)
    (h' : (L.map φ.hom.toRingHom).gauge (MatUnit.map (Ghost.map φ.hom.toRingHom) g) =
      M.map φ.hom.toRingHom) (x : L.sub) :
    gaugeEquiv _ h' (baseMap _ _ x) = baseMap _ _ (gaugeEquiv _ h x) := by
  apply Subtype.ext
  rw [gaugeEquiv_val,baseMap_apply,baseMap_apply,gaugeEquiv_val]
  exact (MatUnit.aut_map (Ghost.map φ.hom.toRingHom) g x.val)

lemma resAct_map (h : L.gauge g = M)
    (h' : (L.map φ.hom.toRingHom).gauge (MatUnit.map (Ghost.map φ.hom.toRingHom) g) =
      M.map φ.hom.toRingHom) (x : resDigit a) :
    resAct fa fb h' ((lat.red ..).map φ ha x) = (lat.red ..).map φ hb (resAct ea eb h x) := by
  obtain ⟨x,rfl⟩ := surjective_residue ea x
  rw [lat.map_residue φ ea fa ha _ (baseMap _ _ x) (fun _ => rfl),
    resAct_residue, resAct_residue,gaugeEquiv_baseMap φ h,
    lat.map_residue φ eb fb hb _ (baseMap _ _ (gaugeEquiv _ h x)) (fun _ => rfl)]

lemma tan_map (s : L.SameJet r g 1)
    (s' : (L.map φ.hom.toRingHom).SameJet r (MatUnit.map (Ghost.map φ.hom.toRingHom) g) 1)
    (x : resDigit a) :
    tan fa s' ((lat.red ..).map φ ha x) = (lat.red ..).map φ ha (tan ea s x) := by
  obtain ⟨x,rfl⟩ := surjective_residue ea x
  have h := congrArg (baseMap φ.hom.toRingHom L) (deriv_apply s x)
  rw [map_smulₛₗ,map_pow,map_natCast,_root_.map_sub,← gaugeEquiv_baseMap φ s.loop s'.loop,
    ← deriv_apply s'] at h
  rw [tan_residue,lat.map_residue φ ea fa ha _ (baseMap _ _ x) (fun _ => rfl),
    tan_residue, ← p_pow_inj _ h,
    lat.map_residue φ ea fa ha _ (baseMap _ _ (deriv s x)) (fun _ => rfl)]

end OAI.NumberTheory.Langlands.LatticeModifications.Lat
