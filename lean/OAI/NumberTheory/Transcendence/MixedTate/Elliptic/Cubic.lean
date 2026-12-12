module

public import OAI.NumberTheory.Transcendence.Geo.Point.Ev
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Line

/-!
# Short plane cubics

Over a base scheme with coefficients p and q we construct the projective
cubic, as closed subscheme of the relative plane. We give point APIs
including the affine coordinates, y² = 4x³−px−q.

These schemes will serve as models for elliptic curves and for families.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

/-- We work with 6 invertible and nonsingular equations throughout. -/
structure Cubic (S : Scheme.{0}) where
  p : S.Raw
  q : S.Raw
  rp : S.RegOn Set.univ p
  rq : S.RegOn Set.univ q
  six (x : S) : IsUnit (6 : S.Os x)
  disc (x : S) : IsUnit (p x ^ 3 - 27 * q x ^ 2)

namespace Cubic

variable {S : Scheme.{0}} (C : Cubic S)
variable {R : Type} [CommRing R]

abbrev Plane := PSpace (Fin 3)

/-- Homogeneous cubic, on projective coordinates. -/
def eqn (p q : R) (v : Fin 3 → R) : R :=
  v 1 ^ 2 * v 2 - 4 * v 0 ^ 3 + p * v 0 * v 2 ^ 2 + q * v 2 ^ 3

lemma map_eqn {A : Type} [CommRing A] (f : R →+* A) (p q : R) (v : Fin 3 → R) :
    f (eqn p q v) = eqn (f p) (f q) (f ∘ v) := by
  simp [eqn, map_ofNat]

lemma scale_eqn (a p q : R) (v : Fin 3 → R) :
    eqn p q (fun i => a * v i) = a ^ 3 * eqn p q v := by
  unfold eqn; ring

open PSpace

def section3 : (S ⨯ Plane).Raw :=
  eqn ((prod.fst : S ⨯ Plane ⟶ S).rawMap C.p) ((prod.fst : S ⨯ Plane ⟶ S).rawMap C.q) (relX S)

lemma reg_section3 : (relO1 S (Fin 3) ^ 3).Reg C.section3 := by
  unfold section3 eqn
  let h := reg_relX S (ι := Fin 3)
  refine .add (.add (.sub ?_ ?_) ?_) ?_
  · rw [pow_succ]
    exact ((h 1).pow 2).mul (h 2)
  · refine ((h 0).pow 3).left_mul fun x => ?_
    exact (Scheme.RegAt.line ((S ⨯ Plane).regAtSubring x |> (ofNat_mem · 4)))
  · rw [mul_assoc, pow_succ']
    refine ((h 0).mul ((h 2).pow 2)).left_mul fun x => ?_
    exact ((C.rp _ trivial).map prod.fst x).line
  · refine ((h 2).pow 3).left_mul fun x => ?_
    exact ((C.rq _ trivial).map prod.fst x).line

def ideal : (S ⨯ Plane).IdealSheafData :=
  (Scheme.IdealSheafData.exists_ideal_line C.reg_section3).choose

lemma stalk (x) : C.ideal.stalk x = Ideal.span {C.section3 x} :=
  (Scheme.IdealSheafData.exists_ideal_line C.reg_section3).choose_spec x

lemma ker_iff {T : Scheme.{0}} (f : T ⟶ S ⨯ Plane) :
    C.ideal ≤ f.ker ↔ f.rawMap C.section3 = 0 := by
  rw [f.le_ker_iff_stalk]
  simp only [C.stalk, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
    RingHom.mem_ker]
  exact ⟨fun h => funext h, fun h x => congrFun h x⟩

private lemma proj : IsProjective (C.ideal.subschemeι ≫ prod.fst) := by
  have := IsProjective.of_isClosedImmersion C.ideal.subschemeι
  infer_instance

def space : SFT S where
  X := C.ideal.subscheme
  π := C.ideal.subschemeι ≫ prod.fst
  sft := by
    have := C.proj
    exact {}

def emb : C.space.X ⟶ Plane :=
  C.ideal.subschemeι ≫ prod.snd

lemma inc : prod.lift C.space.π C.emb = C.ideal.subschemeι :=
  prod.hom_ext (prod.lift_fst ..) (prod.lift_snd ..)

instance : IsClosedImmersion (prod.lift C.space.π C.emb) := by
  rw [inc]; exact inferInstanceAs (IsClosedImmersion C.ideal.subschemeι)

instance : IsProjective C.space.π := C.proj

def z (i : Fin 3) : C.space.X.Raw := C.emb.rawMap (PSpace.X i)

lemma coords : HasCoords C.emb C.z := hasCoords_pull_X _

lemma section3_pull {T : Scheme.{0}} (b : T ⟶ S) (g : T ⟶ Plane) :
    (prod.lift b g).rawMap C.section3 =
      eqn (b.rawMap C.p) (b.rawMap C.q) (fun i => g.rawMap (PSpace.X i)) := by
  rw [section3, map_eqn, Function.comp_def]
  simp only [← RingHom.comp_apply (hnp := (prod.lift b g).rawMap), ← Scheme.Hom.comp_rawMap,
    prod.lift_fst, prod.lift_snd]

lemma eqn_z : eqn (C.space.π.rawMap C.p) (C.space.π.rawMap C.q) C.z = 0 := by
  unfold z
  erw [← section3_pull, inc, ← ker_iff]
  change C.ideal ≤ C.ideal.subschemeι.ker
  simp

variable {T : Scheme.{0}}

lemma hom_ext (f g : T ⟶ C.space.X) (h : f ≫ C.space.π = g ≫ C.space.π)
    (e : f ≫ C.emb = g ≫ C.emb) : f = g := by
  rw [← cancel_mono (prod.lift C.space.π C.emb), prod.comp_lift, prod.comp_lift, h, e]

lemma hom_iff (b : T ⟶ S) (g : T ⟶ Plane) (v : Fin 3 → T.Raw) (hv : HasCoords g v) :
    (∃ f : T ⟶ C.space.X, f ≫ C.space.π = b ∧ f ≫ C.emb = g) ↔
      eqn (b.rawMap C.p) (b.rawMap C.q) v = 0 := by
  obtain ⟨u,hu⟩ := hv
  rw [← funext hu, scale_eqn, ((u.isUnit).pow _).mul_right_eq_zero, ← section3_pull]
  constructor
  · rintro ⟨f,rfl,rfl⟩
    rw [← prod.comp_lift, Scheme.Hom.comp_rawMap, RingHom.comp_apply, section3_pull]
    exact (congrArg f.rawMap C.eqn_z).trans (map_zero _)
  · intro h
    have he : (prod.lift C.space.π C.emb).ker ≤ (prod.lift b g).ker := by
      rw [inc]
      change C.ideal.subschemeι.ker ≤ _
      simpa using (C.ker_iff _).mpr h
    let f := IsClosedImmersion.lift _ _ he
    have e := IsClosedImmersion.lift_fac _ _ he
    exact ⟨f, by simpa only [Category.assoc, prod.lift_fst] using e =≫ prod.fst, by simpa only [Category.assoc, prod.lift_snd] using e =≫ prod.snd⟩

lemma pt_ext (x y : C.space.X.pt R) (h : C.space.π.pt x = C.space.π.pt y)
    (e : C.emb.pt x = C.emb.pt y) : x = y :=
  Scheme.pt.ext (C.hom_ext _ _ (congrArg Scheme.pt.hom h) (congrArg Scheme.pt.hom e))

lemma pt_iff (b : S.pt R) (g : Plane.pt R) (v : Fin 3 → R) (hv : Rep g v) :
    (∃ x, C.space.π.pt x = b ∧ C.emb.pt x = g) ↔
      eqn (b.ev C.p) (b.ev C.q) v = 0 := by
  rw [← Sp.raw_injective.eq_iff, map_eqn, map_zero,
    b.raw_ev (C.rp.mono (Set.subset_univ _)), b.raw_ev (C.rq.mono (Set.subset_univ _)),
    Function.comp_def, ← C.hom_iff _ _ _ hv.hasCoords]
  exact ⟨fun ⟨x,h,e⟩ => ⟨x.hom, congrArg Scheme.pt.hom h, congrArg Scheme.pt.hom e⟩,
    fun ⟨f,h,e⟩ => ⟨⟨f⟩, Scheme.pt.ext h, Scheme.pt.ext e⟩⟩

lemma eqn_pt (x : C.space.X.pt R) {v} (hv : Rep (C.emb.pt x) v) :
    eqn ((C.space.π.pt x).ev C.p) ((C.space.π.pt x).ev C.q) v = 0 :=
  (C.pt_iff _ _ _ hv).mp ⟨x,rfl,rfl⟩

lemma local_eq {r s : R} (h : ∀ {A : Type} [CommRing A] [IsLocalRing A]
    (f : R →+* A), f r = f s) : r = s :=
  Sp.raw_injective (funext fun x => h ((Sp R).ptOs x).toRingHom)

/-- Compatibility for regular ratio coordinates and raw evaluation. -/
lemma normVec_ev {ι : Type} {x : (PSpace ι).pt R} {i} (h : InChart x i) (j) :
    normVec i x j = x.ev ((PSpace ι).rawOf _ (ratio i j)) := by
  apply local_eq
  intro A _ _ f
  rw [← h.normVec_map, (h.map f).normVec_eq_eval, ← x.ev_map f, Scheme.pt.ev_eq_eval]
  · exact (PSpace ι).regOn_rawOf _ _ _ (inChart_iff.mp (h.map f))
  · refine ((PSpace ι).regOn_rawOf _ _).mono ?_
    rintro _ ⟨z,rfl⟩
    exact h (show z ∈ (⊤ : (Sp R).Opens) from trivial)

/-- Standard charts and coordinates. -/
def U (i : Fin 3) : C.space.X.Opens := C.emb ⁻¹ᵁ chart i

def r (i j : Fin 3) : C.space.X.Raw := C.emb.rawMap (Plane.rawOf _ (ratio i j))

lemma reg_r (i j) : C.space.X.RegOn (C.U i) (C.r i j) :=
  (Plane.regOn_rawOf _ _).map C.emb

lemma inChart_emb (x : C.space.X.pt R) (i) :
    InChart (C.emb.pt x) i ↔ Set.range x.hom ⊆ C.U i :=
  ⟨fun h _ ⟨_,e⟩ => e ▸ h trivial, fun h z _ => h (Set.mem_range_self z)⟩

lemma rep_iff {x : C.space.X.pt R} {i : Fin 3} {v : Fin 3 → R}
    (hv : v i = 1) :
    Rep (C.emb.pt x) v ↔ Set.range x.hom ⊆ C.U i ∧ ∀ j, x.ev (C.r i j) = v j := by
  rw [← inChart_emb]
  constructor
  · intro h
    have hi := h.inChart_iff.mpr (show IsUnit (v i) by simp [hv])
    refine ⟨hi, fun j => ?_⟩
    simpa only [normVec_ev hi, Scheme.pt.ev_pt, hv, one_mul] using! h.mul_normVec hi j
  · rintro ⟨hi,h⟩
    rw [hi.rep_iff, hv]
    refine ⟨isUnit_one, fun j => ?_⟩
    rw [normVec_ev hi, Scheme.pt.ev_pt, one_mul]
    exact h j

lemma exists_point (b : S.pt R) {i : Fin 3} {v : Fin 3 → R} (hv : v i = 1)
    (e : eqn (b.ev C.p) (b.ev C.q) v = 0) :
    ∃ x, C.space.π.pt x = b ∧ Rep (C.emb.pt x) v := by
  have h : Unimod v := unimod_of_isUnit (i := i) (by simp [hv])
  obtain ⟨x,hx,hg⟩ := (C.pt_iff b _ v (rep_ofVec v h)).mpr e
  exact ⟨x,hx,hg.symm ▸ rep_ofVec ..⟩

lemma unique_point {x y : C.space.X.pt R} {v}
    (e : C.space.π.pt x = C.space.π.pt y)
    (hx : Rep (C.emb.pt x) v) (hy : Rep (C.emb.pt y) v) :
    x = y := C.pt_ext x y e (hx.ofVec_eq.symm.trans hy.ofVec_eq)

lemma normVec_r {x : C.space.X.pt R} {i : Fin 3}
    (hi : Set.range x.hom ⊆ C.U i) (j) :
    normVec i (C.emb.pt x) j = x.ev (C.r i j) := by
  rw [normVec_ev ((C.inChart_emb x i).mpr hi), Scheme.pt.ev_pt]; rfl

lemma rep_r {x : C.space.X.pt R} {i : Fin 3}
    (hi : Set.range x.hom ⊆ C.U i) :
    Rep (C.emb.pt x) (fun j => x.ev (C.r i j)) := by
  simp_rw [← C.normVec_r hi]
  exact ((C.inChart_emb x i).mpr hi).rep

lemma ev_self {x : C.space.X.pt R} {i : Fin 3}
    (hi : Set.range x.hom ⊆ C.U i) :
    x.ev (C.r i i) = 1 := by
  rw [← C.normVec_r hi]
  exact ((C.inChart_emb x i).mpr hi).normVec_self

/-! ### The affine part -/

abbrev aff := C.U 2
abbrev x := C.r 2 0
abbrev y := C.r 2 1

lemma reg_x : C.space.X.RegOn C.aff C.x := C.reg_r _ _
lemma reg_y : C.space.X.RegOn C.aff C.y := C.reg_r _ _

lemma rep_aff {a : C.space.X.pt R} (h : Set.range a.hom ⊆ C.aff) :
    Rep (C.emb.pt a) ![a.ev C.x, a.ev C.y, 1] := by
  convert C.rep_r h using 1
  funext i
  fin_cases i
  · rfl
  · rfl
  exact (C.ev_self h).symm

lemma eqn_aff {p q X Y : R} :
    eqn p q ![X,Y,1] = 0 ↔ Y ^ 2 = 4 * X ^ 3 - p * X - q := by
  rw [← sub_eq_zero (a := Y ^ 2)]
  rw [show eqn p q ![X,Y,1] = Y ^ 2 - (4 * X ^ 3 - p * X - q) by
    change Y^2 * 1 - 4*X^3 + p*X*1^2 + q*1^3 = _
    ring]

lemma cubic_ev {a : C.space.X.pt R} (h : Set.range a.hom ⊆ C.aff) :
    a.ev C.y ^ 2 =
      4 * a.ev C.x ^ 3 - (C.space.π.pt a).ev C.p * a.ev C.x - (C.space.π.pt a).ev C.q :=
  eqn_aff.mp (C.eqn_pt a (C.rep_aff h))

lemma aff_ext (a b : C.space.X.pt R) (ha : Set.range a.hom ⊆ C.aff)
    (hb : Set.range b.hom ⊆ C.aff) (he : C.space.π.pt a = C.space.π.pt b)
    (hx : a.ev C.x = b.ev C.x) (hy : a.ev C.y = b.ev C.y) :
    a = b :=
  C.unique_point he (C.rep_aff ha) (by rw [hx,hy]; exact C.rep_aff hb)

lemma exists_aff (b : S.pt R) (X Y : R)
    (h : Y ^ 2 = 4 * X ^ 3 - b.ev C.p * X - b.ev C.q) :
    ∃ a, C.space.π.pt a = b ∧ Set.range a.hom ⊆ C.aff ∧
      a.ev C.x = X ∧ a.ev C.y = Y := by
  obtain ⟨a, ha, he⟩ := C.exists_point b (i := 2) rfl (eqn_aff.mpr h)
  obtain ⟨h',hxy⟩ := (C.rep_iff (i := 2) rfl).mp he
  exact ⟨a,ha,h',hxy 0,hxy 1⟩

lemma range_local {X : Scheme.{0}} {U : X.Opens} [IsLocalRing R] {a : X.pt R} :
    Set.range a.hom ⊆ U ↔ a.support ∈ U :=
  ⟨fun h => h (Set.mem_range_self _), fun h _ ⟨i,e⟩ =>
    e ▸ (a.specializes_support i).mem_open U.isOpen h⟩

section Local

variable [IsLocalRing R]

lemma ev_p (b : S.pt R) : b.ev C.p = b.eval C.p :=
  b.ev_eq_eval (C.rp _ trivial)

lemma ev_q (b : S.pt R) : b.ev C.q = b.eval C.q :=
  b.ev_eq_eval (C.rq _ trivial)

lemma rep_eval {a : C.space.X.pt R} {i} (h : a.support ∈ C.U i) :
    Rep (C.emb.pt a) (fun j => a.eval (C.r i j)) := by
  simp_rw [← a.ev_eq_eval (C.reg_r _ _ _ h)]
  exact C.rep_r (range_local.mpr h)

lemma self_eval {a : C.space.X.pt R} {i} (h : a.support ∈ C.U i) :
    a.eval (C.r i i) = 1 := by
  rw [← a.ev_eq_eval (C.reg_r _ _ _ h)]
  exact C.ev_self (range_local.mpr h)

lemma rep_aff_eval {a : C.space.X.pt R} (h : a.support ∈ C.aff) :
    Rep (C.emb.pt a) ![a.eval C.x, a.eval C.y, 1] := by
  rw [← a.ev_eq_eval (C.reg_x _ h), ← a.ev_eq_eval (C.reg_y _ h)]
  exact C.rep_aff (range_local.mpr h)

lemma cubic_eval {a : C.space.X.pt R} (h : a.support ∈ C.aff) :
    a.eval C.y ^ 2 =
      4 * a.eval C.x ^ 3 - (C.space.π.pt a).eval C.p * a.eval C.x - (C.space.π.pt a).eval C.q := by
  rw [← C.ev_p, ← C.ev_q]
  exact eqn_aff.mp (C.eqn_pt a (C.rep_aff_eval h))

lemma rep_mem_iff {a : C.space.X.pt R} {v} (h : Rep (C.emb.pt a) v) (i) :
    a.support ∈ C.U i ↔ IsUnit (v i) :=
  inChart_iff.symm.trans h.inChart_iff

lemma rep_local_iff {a : C.space.X.pt R} {i} {v : Fin 3 → R}
    (hv : v i = 1) :
    Rep (C.emb.pt a) v ↔ a.support ∈ C.U i ∧ ∀ j, a.eval (C.r i j) = v j := by
  rw [C.rep_iff hv, range_local]
  exact and_congr_right fun h => forall_congr' fun j => by rw [a.ev_eq_eval (C.reg_r _ _ _ h)]

lemma aff_local_iff {a : C.space.X.pt R} {X Y : R} :
    Rep (C.emb.pt a) ![X,Y,1] ↔
      a.support ∈ C.aff ∧ a.eval C.x = X ∧ a.eval C.y = Y := by
  constructor
  · intro h
    obtain ⟨ha,hxy⟩ := (C.rep_local_iff (i := 2) rfl).mp h
    exact ⟨ha,hxy 0,hxy 1⟩
  · rintro ⟨ha,rfl,rfl⟩
    exact C.rep_aff_eval ha

include C

lemma six_eval (b : S.pt R) : IsUnit (6 : R) := by
  simpa [map_ofNat] using (C.six b.support).map b.evalOs

lemma two_eval (b : S.pt R) : IsUnit (2 : R) := by
  have h := C.six_eval b
  rw [show (6 : R) = 2*3 by norm_num] at h
  exact isUnit_of_mul_isUnit_left h

lemma four_eval (b : S.pt R) : IsUnit (4 : R) := by
  rw [show (4 : R) = 2^2 by norm_num]; exact (C.two_eval b).pow _

lemma disc_eval (b : S.pt R) :
    IsUnit (b.eval C.p ^ 3 - 27 * b.eval C.q ^ 2) := by
  simpa [map_ofNat] using! (C.disc b.support).map b.evalOs

end Local

lemma exists_hom (b : T ⟶ S) {v : Fin 3 → T.Raw} {L : T.Line}
    (h : L.Generates v) (e : eqn (b.rawMap C.p) (b.rawMap C.q) v = 0) :
    ∃ f : T ⟶ C.space.X, f ≫ C.space.π = b ∧ HasCoords (f ≫ C.emb) v := by
  obtain ⟨g,hg⟩ := PSpace.exists_hom h
  obtain ⟨f,hf,ef⟩ := (C.hom_iff b g v hg).mpr e
  exact ⟨f,hf,ef.symm ▸ hg⟩

lemma exists_inf :
    ∃ f : S ⟶ C.space.X, f ≫ C.space.π = 𝟙 _ ∧ HasCoords (f ≫ C.emb) ![0,1,0] := by
  refine C.exists_hom (𝟙 _) (L := 1) ⟨?_, fun x => ?_⟩ ?_
  · intro i x
    fin_cases i
    · exact (S.regAt_zero x).line
    · exact (S.regAt_one x).line
    · exact (S.regAt_zero x).line
  · exact ⟨1, isUnit_one⟩
  · change 1^2 * 0 - 4*0^3 + _ * 0 * 0^2 + _ * 0^3 = (0:S.Raw)
    ring

/-- The point at infinity. -/
def inf : S ⟶ C.space.X := C.exists_inf.choose

@[simp] lemma inf_π : C.inf ≫ C.space.π = 𝟙 _ := C.exists_inf.choose_spec.1

lemma inf_coords : HasCoords (C.inf ≫ C.emb) ![0,1,0] := C.exists_inf.choose_spec.2

lemma π_inf (b : S.pt R) : C.space.π.pt (C.inf.pt b) = b := by
  rw [← Scheme.pt.pt_comp, inf_π, Scheme.pt.pt_id]

lemma rep_inf [IsLocalRing R] (b : S.pt R) :
    Rep (C.emb.pt (C.inf.pt b)) ![0,1,0] := by
  rw [← Scheme.pt.pt_comp]
  convert C.inf_coords.rep b using 1
  funext i
  fin_cases i
  · exact (map_zero b.eval).symm
  · exact (map_one b.eval).symm
  · exact (map_zero b.eval).symm

lemma inf_not_mem [IsLocalRing R] (b : S.pt R) : (C.inf.pt b).support ∉ C.aff :=
  (C.rep_mem_iff (C.rep_inf b) 2).not.mpr not_isUnit_zero

lemma inf_of_not_mem {K : Type} [Field K] (a : C.space.X.pt K) (ha : a.support ∉ C.aff) :
    a = C.inf.pt (C.space.π.pt a) := by
  obtain ⟨v,hv⟩ := exists_rep (C.emb.pt a)
  have h2 : v 2 = 0 := not_ne_iff.mp fun h => ha ((C.rep_mem_iff hv 2).mpr h.isUnit)
  have e := C.eqn_pt a hv
  simp only [eqn, h2, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, sub_eq_zero] at e
  have h0 : v 0 = 0 := by
    by_contra h
    exact mul_ne_zero (C.four_eval (C.space.π.pt a)).ne_zero (pow_ne_zero _ h) e.symm
  have u : IsUnit (v 1) := by
    obtain ⟨i,hi⟩ := hv.unimod.exists_isUnit
    fin_cases i
    · exact (hi.ne_zero h0).elim
    · exact hi
    · exact (hi.ne_zero h2).elim
  refine C.unique_point (C.π_inf _).symm hv ?_
  convert (C.rep_inf _).unit_smul u.unit using 1
  funext i
  change v i = v 1 * _
  fin_cases i
  · exact h0.trans (mul_zero _).symm
  · exact (mul_one _).symm
  · exact h2.trans (mul_zero _).symm

lemma cubic {w} (h : w ∈ C.aff) :
    C.y w ^ 2 = 4 * C.x w ^ 3 - C.space.π.rawMap C.p w * C.x w - C.space.π.rawMap C.q w := by
  simpa [Scheme.pt.eval_pt] using C.cubic_eval (a := C.space.X.ptOs w) (by simpa)

lemma exists_hom_aff (b : T ⟶ S) (X Y : T.Raw)
    (hx : T.RegOn Set.univ X) (hy : T.RegOn Set.univ Y)
    (e : Y ^ 2 = 4 * X ^ 3 - b.rawMap C.p * X - b.rawMap C.q) :
    ∃ f : T ⟶ C.space.X, f ≫ C.space.π = b ∧ HasCoords (f ≫ C.emb) ![X,Y,1] := by
  refine C.exists_hom b (L := 1) ⟨?_, fun _ => ⟨2, isUnit_one⟩⟩ (eqn_aff.mpr e)
  intro i t
  fin_cases i
  · exact (hx t trivial).line
  · exact (hy t trivial).line
  · exact (T.regAt_one t).line

end Cubic
end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
