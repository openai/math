module

public import OAI.NumberTheory.Transcendence.Deep.Integral.DLog

public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.LogDerivative

/-!
# Two-term presentation of a dlog roof
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline

open Cx

namespace Two

universe u v

variable {S T : Site} {A : AbSh S} {B : AbSh S} (q : A.Hom B)

def term (i : ℤ) : AbSh S :=
  if i = 0 then q.kernel else if i = 1 then A else AbSh.const _ PUnit

lemma sub (p : S.pt) {i : ℤ} (h : i ≠ 0) (g : i ≠ 1) :
    Subsingleton ((term q i).stalk p) := by
  rw [term, ite_eq_right h, ite_eq_right g]
  exact (inferInstance : Subsingleton PUnit)

def d {i j : ℤ} (h : i + 1 = j) : (term q i).Hom (term q j) := by
  by_cases hi : i = 0
  · subst i j
    exact q.kernelι
  exact 0

/-- Two-term complex [ker q → A]. -/
def cx : CxSh S where
  stalk p := {
    E i := (term q i).stalk p
    d h := (d q h).app p
    d_d {i j k} _ _ x := by
      by_cases h : 0 ≤ i
      · exact (sub q p (by omega) (by omega)).allEq _ _
      · rw [(sub q p (by omega) (by omega)).allEq x 0, map_zero, map_zero]
  }
  sheets i := (term q i).sheets
  additive i := (term q i).additive
  d_map h := (d q h).map

lemma subE (p : S.pt) {i : ℤ} (h : i ≠ 0) (g : i ≠ 1) :
    Subsingleton (((cx q).stalk p).E i) := sub q p h g

lemma ge : (cx q).IsGE 0 :=
  fun p _ h => sub q p (by omega) (by omega)

section

variable {q} {p : S.pt} {X : Cx}
    (a : q.kernel.stalk p →+ X.E 0)
    (b : A.stalk p →+ X.E 1)
    (h : ∀ x, X.d rfl (a x) = b x.1)
    (z : ∀ x, X.d rfl (b x) = 0)

def send (i : ℤ) : ((cx q).stalk p).E i →+ X.E i := by
  by_cases e : i = 0
  · subst i; exact a
  by_cases e' : i = 1
  · subst i; exact b
  exact 0

def desc : (cx q).stalk p ⟶ₖ X where
  f := send a b
  comm {i j} e x := by
    subst j
    by_cases hi : i = 0
    · subst i; exact h x
    by_cases hi' : i = 1
    · subst i; exact z x
    · rw [(subE q p hi hi').allEq x 0]
      simp

end

lemma ext {q : A.Hom B} {p : S.pt} {X : Cx} {f g : (cx q).stalk p ⟶ₖ X}
    (a : ∀ x : q.kernel.stalk p, f.f 0 x = g.f 0 x)
    (b : ∀ x : A.stalk p, f.f 1 x = g.f 1 x) : f = g := by
  refine Cx.Hom.ext (fun i x => ?_)
  by_cases h : i = 0
  · subst i; exact a x
  by_cases h' : i = 1
  · subst i; exact b x
  rw [(subE q p h h').allEq x 0, map_zero, map_zero]

def out {X : CxSh S} (a : q.kernel.Hom (X.term 0)) (b : A.Hom (X.term 1))
    (h : ∀ p x, (X.stalk p).d rfl (a.app p x) = b.app p x.1)
    (z : ∀ p x, (X.stalk p).d rfl (b.app p x) = 0) :
    (cx q).Hom X where
  app p := desc _ _ (h p) (z p)
  map i := by
    by_cases hi : i = 0
    · subst i; exact a.map
    by_cases hi' : i = 1
    · subst i; exact b.map
    simp only [desc, send, dite_eq_right hi, dite_eq_right hi']
    exact fun _ _ _ => (X.sheets i).good_zero _

def reduce : (cx q).Hom (B.single 1) :=
  out q 0 ((AbSh.single.mk 1 B).comp q)
    (fun p x => by
      change 0 = single.mk 1 (q.app p x.1)
      rw [show q.app p x.1 = 0 from x.2, map_zero])
    (fun _ _ => rfl)

lemma reduce_one (p : S.pt) (x : A.stalk p) :
    ((reduce q).app p).f 1 x = single.mk 1 (q.app p x) := rfl

def add : (A.single 1).Hom (cx q) :=
  AbSh.Hom.descSingle (.id A)
    (fun p x => by rw [Cx.cycle_iff rfl]; rfl)

lemma add_one (p : S.pt) (x : A.stalk p) :
    ((add q).app p).f 1 (single.mk 1 x) = x := by
  exact single.val_mk 1 x

lemma qiso (h : ∀ p, Function.Surjective (q.app p)) (p : S.pt) :
    ((reduce q).app p).Qiso := by
  intro i
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x
    obtain ⟨x,hx,rfl⟩ := Cx.cl_surj x
    rw [Hom.H_cl _ hx, cl_eq_zero hx, cl_eq_zero (hx.map _)]
    intro e
    by_cases h0 : i = 0
    · subst i
      rw [cycle_iff rfl] at hx
      have : x = 0 := Subtype.ext hx
      rw [this]
      exact bdry_zero ..
    by_cases h1 : i = 1
    · subst i
      have e' : single.mk 1 (q.app p x) = 0 := (single.bdry _).mp e
      have hx' : q.app p x = 0 := by simpa using congrArg single.val e'
      exact (bdry_iff (show (0 : ℤ)+1=1 from rfl) _).mpr ⟨⟨x,hx'⟩, rfl⟩
    rw [(subE q p h0 h1).allEq x 0]
    exact bdry_zero ..
  · intro y
    obtain ⟨y,_,rfl⟩ := Cx.cl_surj y
    by_cases hi : i = 1
    · subst i
      obtain ⟨x,hx⟩ := h p (single.val y)
      have z : ((cx q).stalk p).Cycle (i := 1) x := by erw [cycle_iff rfl]; rfl
      refine ⟨_, (Hom.H_cl _ z).trans (congrArg _ ?_)⟩
      exact (congrArg (single.mk 1) hx).trans (single.mk_val y)
    obtain rfl : y = 0 := (single.subsingleton hi).allEq _ _
    exact ⟨0,by simp⟩

variable {A' : AbSh T} {B' : AbSh T} (q' : A'.Hom B') (u : A.Arrow A')

def Respects : Prop :=
  ∀ (p : T.pt) (x : q.kernel.stalk (u.base p)), q'.app p (u.app p x.1) = 0

def kmap (h : Respects q q' u) (p : T.pt) :
    q.kernel.stalk (u.base p) →+ q'.kernel.stalk p where
  toFun x := ⟨u.app p x.1, h p x⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)

def map (h : Respects q q' u) : (cx q).Arrow (cx q') where
  base := u.base
  app p := desc (kmap q q' u h p) (u.app p) (fun _ => rfl) (fun _ => rfl)
  map i := by
    by_cases hi : i = 0
    · subst i
      exact u.map.comp (u.base.pull_map q.kernelι.map)
    by_cases hi' : i = 1
    · subst i; exact u.map
    simp only [desc, send, dite_eq_right hi, dite_eq_right hi']
    exact fun _ _ _ => ((cx q').sheets i).good_zero _

end Two

/-! ## PD logarithms in positive torsion

Adapted from Deep/Integral/PDTools. The change here is truncation by
vanishing of factorials, rather than by vanishing of divided powers;
this works even without any bounded PD filtration.
-/
namespace PDLog
open Deep Finset

variable {R : Type*} [CommRing R]
variable {I : Ideal R}

private lemma binomial_sum_inv (x : R) (L : ℕ) (hx : x^(L+1) = 0) (j : ℕ) :
    (1-x)^(j+1) * (∑ i ∈ range (L+1), x^i * ↑((i+j).choose i)) = 1 := by
  induction j with
  | zero =>
    simpa [hx] using (mul_neg_geom_sum x (L+1))
  | succ j ih =>
    rw [pow_succ, mul_assoc]
    refine Eq.trans ?_ ih
    congr 1
    rw [sub_mul, one_mul]
    conv_lhs => rhs; rw [sum_range_succ, mul_add, ← mul_assoc, ← pow_succ', hx]
    rw [zero_mul, add_zero, sum_range_succ' _ L, sum_range_succ' _ L,
      add_sub_right_comm, mul_sum, ← sum_sub_distrib]
    simp only [Nat.choose_zero_right]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [show i + 1 + (j + 1) = (i + 1 + j).succ by omega, Nat.choose_succ_succ,
      show i + 1 + j = i + (j + 1) by omega, Nat.cast_add, pow_succ']
    ring

private lemma sum_triangle_rectangle (f : ℕ → ℕ → R) (N : ℕ)
    (h : ∀ i j, N ≤ i ∨ N ≤ j → f i j = 0) :
    (∑ m ∈ range (N+N), ∑ i ∈ range (m+1), f i (m-i)) =
     ∑ i ∈ range N, ∑ j ∈ range N, f i j := by
  rw [sum_range_diag_flip]
  calc
    _ = ∑ i ∈ range N, ∑ j ∈ range (N+N-i), f i j := by
      symm
      exact sum_subset (range_mono (by omega)) fun i _ hi =>
        sum_eq_zero fun j _ => h _ _ (.inl (by simpa using hi))
    _ = _ := sum_congr rfl fun i hi => by
      rw [mem_range] at hi
      symm
      exact sum_subset (range_mono (by omega)) fun j _ hj =>
        h _ _ (.inr (by simpa using hj))

lemma tail {L : ℕ} (h : (L.factorial : R) = 0) {n : ℕ} (hn : L ≤ n) :
    (n.factorial : R) = 0 :=
  zero_dvd_iff.mp (h ▸ Nat.cast_dvd_cast (Nat.factorial_dvd_factorial hn))

lemma resize (d : DividedPowers I) {L K : ℕ} (h : L ≤ K) (x : R)
    (hh : (L.factorial : R) = 0) :
    pmLog d L x = pmLog d K x := by
  refine sum_subset (range_mono h) fun i _ hi => ?_
  have : L ≤ i := by simpa using hi
  rw [tail hh this, mul_zero, zero_mul]

private lemma pmLog_sub (d : DividedPowers I) (L : ℕ) {x y : R}
    (hx : x ∈ I) (hy : y ∈ I)
    (h : (L.factorial : R) = 0) :
    pmLog d L (y+x) - pmLog d L x =
    ∑ j ∈ range (L+1), ∑ i ∈ range (L+1),
      (-1)^(j+i) * ↑(j+i).factorial * (d (j+1) y * d i x) := by
  have lh : L ≤ L+1+(L+1) := by omega
  rw [resize d lh (y+x) h, resize d lh x h]
  unfold pmLog
  rw [← sum_sub_distrib]
  refine Eq.trans ?_ (sum_triangle_rectangle (fun j i =>
    (-1)^(j+i) * ↑(j+i).factorial * (d (j+1) y * d i x)) _ ?_)
  · apply sum_congr rfl
    intro m _
    rw [d.dpow_add' hy hx, sum_range_succ', d.dpow_zero hy, one_mul, Nat.sub_zero,
      mul_add, add_sub_cancel_right, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [show m + 1 - (j+1) = m-j by omega, show j+(m-j) = m by omega]
  · intro j i e
    rw [tail h (show L ≤ j+i by omega), mul_zero, zero_mul]

lemma mul (d : DividedPowers I) (L : ℕ) {x y : R}
    (hx : x ∈ I) (hy : y ∈ I)
    (h : (L.factorial : R) = 0) :
    pmLog d L ((1+x)*(1+y)-1) = pmLog d L x + pmLog d L y := by
  rw [show (1+x)*(1+y)-1 = (1+x)*y+x by ring, ← sub_eq_iff_eq_add',
    pmLog_sub d L hx (I.mul_mem_left _ hy) h,
    resize d (Nat.le_succ L) y h]
  apply sum_congr rfl
  intro j _
  have hxpow : (-x)^(L+1) = 0 := by
    rw [neg_pow, ← d.factorial_mul_dpow_eq_pow hx, tail h (Nat.le_succ L), zero_mul, mul_zero]
  have hinv := binomial_sum_inv _ L hxpow j
  rw [sub_neg_eq_add] at hinv
  conv_rhs =>
    rw [← mul_one (_ * d _ y)]
    right
    rw [← hinv, mul_sum]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [d.dpow_mul hy, ← Nat.add_choose_mul_factorial_mul_factorial j i, Nat.cast_mul,
    Nat.cast_mul, pow_add, neg_pow x, ← d.factorial_mul_dpow_eq_pow (n := i) hx,
    add_comm i j]
  ring

/-- Differential identity in minimal form. If D is a derivation with
`D (γ_{n+1} x) = γ_n x * D x`, take `mult z = z/(1+x) * D x`. -/
lemma deriv {T : Type*} [AddCommGroup T]
    (d : DividedPowers I) (L : ℕ) {x : R} (hx : x ∈ I)
    (h : (L.factorial : R) = 0)
    (D mult : R →+ T) (hD : ∀ i, D (d (i+1) x) = mult (d i x * (1+x))) :
    D (pmLog d L x) = mult 1 := by
  have hg : (∑ i ∈ range L, (-x)^i) * (1+x) = 1 := by
    rw [← sub_neg_eq_add, geom_sum_mul_neg, neg_pow, ← d.factorial_mul_dpow_eq_pow hx,
        h, zero_mul, mul_zero, sub_zero]
  rw [← hg, sum_mul, map_sum]
  unfold pmLog
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  have cast : (((-1)^i * (i.factorial : ℤ) : ℤ) : R) =
      (-1)^i * ↑i.factorial := by simp
  rw [neg_pow x, ← d.factorial_mul_dpow_eq_pow (n := i) hx, ← mul_assoc, mul_assoc _ _ (1+x),
    ← cast, ← zsmul_eq_mul, ← zsmul_eq_mul, map_zsmul, map_zsmul, hD]

end PDLog

namespace PDLog
open Deep

variable {S T : Site} (A : TraySh S)

def Torsion : Prop :=
  ∃ n : ℕ, ∀ s, (n.factorial : (A.stalk s).deg0) = 0

abbrev U := A.cdga.deg0.unitsAb
abbrev V := A.res.A.unitsAb

def q : (U A).Hom (V A) where
  app := (Picard.unitsArr A.red.ring).app
  map := by
    have h := (Picard.unitsArr A.red.ring).map
    erw [Geom.pull_id] at h
    exact h

lemma surj (s) : Function.Surjective ((q A).app s) := by
  intro u
  change Additive (A.stalk s).res.Aˣ at u
  obtain ⟨x,e⟩ := (A.stalk s).red_ring_surjective u.toMul.val
  obtain ⟨v,rfl⟩ := (A.stalk s).red_ring_isUnit x (e.symm ▸ u.toMul.isUnit)
  exact ⟨Additive.ofMul v, Additive.toMul.injective (Units.ext e)⟩

def v (s) (x : (q A).kernel.stalk s) : (A.stalk s).deg0ˣ := x.1.toMul

lemma mem (s) (x : (q A).kernel.stalk s) :
    (v A s x).val - 1 ∈ (A.stalk s).J := by
  rw [← (A.stalk s).red_zero, map_sub, map_one, sub_eq_zero]
  exact congrArg (fun u => u.toMul.val) x.2

variable {A}

def log0 (h : Torsion A) : (q A).kernel.Hom (A.cdga.cx.term 0) where
  app s := {
    toFun x := pmLog (R := (A.stalk s).deg0) (A.stalk s).pd h.choose ((v A s x).val - 1)
    map_zero' := by
      rw [show v A s 0 = 1 from rfl, Units.val_one, sub_self, pmLog_zero]
    map_add' x y := by
      simpa only [add_sub_cancel] using!
        mul (A.stalk s).pd h.choose (mem A s x) (mem A s y) (h.choose_spec s)
  }
  map := by
    intro W F hF
    have hv : A.src.A.sheets.Good (fun s x => (v A s (F s x)).val) :=
      (q A).kernelι.map hF
    exact A.good_pmLog _ (hv.sub (A.src.A.sheets.good_one W)) (fun s x => mem A s _) _

variable (A) in
abbrev roof := Two.cx (q A)

/-- Logarithmic derivative on residue units, via a two-term complex. -/
def log (h : Torsion A) : (roof A).Hom A.cdga.cx := by
  refine Two.out (q A) (log0 h) (dlogTerm A.cdga) ?_
    (fun s x => GA.Piece.val_injective ((A.stalk s).d_dlogUnit x.toMul))
  intro s x
  apply GA.Piece.val_injective
  let M := A.stalk s
  let u := v A s x
  let g : M.deg0 →+ M := {
    toFun a := a • M.dlogUnit u
    map_zero' := zero_smul ..
    map_add' _ _ := add_smul ..
  }
  have hx : u.val - 1 ∈ M.J := mem A s x
  refine (deriv M.pd h.choose hx (h.choose_spec s)
      (M.d.comp M.incl0.toAddMonoidHom) g ?_).trans (one_smul ..)
  intro i
  rw [add_sub_cancel]
  change M.d ↑(M.pd _ _) = (_ : M.deg0) • M.dlogUnit u
  have : u.val • M.dlogUnit u = M.d u.val := M.unit_dlogUnit u
  rw [M.d_dpow i hx, mul_smul, this]
  simp

variable (A)

abbrev resUnits := unitsOne A.res.A

abbrev project : (roof A).Hom (resUnits A) := Two.reduce (q A)

abbrev inject : (unitsOne A.cdga.deg0).Hom (roof A) := Two.add (q A)

lemma log_inject (h : Torsion A) :
    (log h).comp (inject A) = dlog A.cdga := by
  refine CxSh.Hom.ext (fun p => single.desc_ext (fun u => ?_))
  change ((log h).app p).f 1 (((Two.add (q A)).app p).f 1 _) = _
  erw [Two.add_one, dlog_mk]

lemma project_inject :
    (project A).arrow.comp (inject A).arrow = unitsOneMap A.red.ring := by
  refine CxSh.Arrow.ext (Geom.id_comp _)
    (fun p => heq_of_eq (single.desc_ext (fun u => ?_)))
  change ((project A).app p).f 1 (((Two.add (q A)).app p).f 1 _) = _
  erw [Two.add_one, unitsOneMap_mk]

variable {A} {B : TraySh T} (φ : A.Arrow B)

abbrev uMap : (U A).Arrow (U B) := Picard.unitsArr φ.cdga.toMap.deg0
abbrev vMap : (V A).Arrow (V B) := Picard.unitsArr φ.res.toMap.ring

lemma uv (p : T.pt) (x : (U A).stalk (φ.base p)) :
    (vMap φ).app p ((q A).app (φ.base p) x) =
      (q B).app p ((uMap φ).app p x) :=
  Additive.toMul.injective (Units.ext ((φ.toMap.app p).res_red_ring x.toMul.val))

lemma respects : Two.Respects (q A) (q B) (uMap φ) :=
  fun p x => (uv φ p x.1).symm.trans
    ((congrArg ((vMap φ).app p) x.2).trans (map_zero _))

def map : (roof A).Arrow (roof B) := Two.map _ _ _ (respects φ)

lemma project_map :
    (project B).arrow.comp (map φ) =
      (unitsOneMap φ.res.toMap.ring).comp (project A).arrow := by
  refine CxSh.Arrow.ext ((Geom.comp_id φ.base).trans (Geom.id_comp φ.base).symm)
    (fun p => heq_of_eq (Two.ext (fun _ => ?_) (fun x => ?_)))
  · exact (single.subsingleton (by decide)).allEq _ _
  · change single.mk 1 ((q B).app p ((uMap φ).app p x)) =
      ((unitsOneMap _).app p).f 1 (single.mk 1 _)
    erw [← uv, unitsOneMap_mk]

lemma map_inject :
    (map φ).comp (inject A).arrow =
      (inject B).arrow.comp (unitsOneMap φ.cdga.toMap.deg0) := by
  refine CxSh.Arrow.ext ((Geom.id_comp φ.base).trans (Geom.comp_id φ.base).symm)
    (fun p => heq_of_eq (single.desc_ext (fun u => ?_)))
  change ((map φ).app p).f 1 (((Two.add (q A)).app (φ.base p)).f 1 _) =
    ((Two.add (q B)).app p).f 1 (((unitsOneMap _).app p).f 1 _)
  erw [Two.add_one, unitsOneMap_mk, Two.add_one]
  rfl

lemma log_map (h : Torsion A) (k : Torsion B) :
    φ.cdga.cx.comp (log h).arrow = (log k).arrow.comp (map φ) := by
  refine CxSh.Arrow.ext ((Geom.id_comp φ.base).trans (Geom.comp_id φ.base).symm)
    (fun p => heq_of_eq (Two.ext (fun x => ?_) (fun x => ?_)))
  · change (q A).kernel.stalk (φ.base p) at x
    let f := φ.toMap.app p
    let y := Two.kmap _ _ _ (respects φ) p x
    change f.f0 (pmLog (A.stalk (φ.base p)).pd h.choose ((v A (φ.base p) x).val - 1)) =
      pmLog _ k.choose ((v B p y).val - 1)
    rw [resize _ (le_max_left h.choose k.choose) _ (h.choose_spec _),
      resize _ (le_max_right h.choose k.choose) _ (k.choose_spec _),
      map_pmLog f.f0 _ (B.stalk p).pd _ _
        (fun i => f.map_dpow i (mem A (φ.base p) x)),
      map_sub, map_one]
    rfl
  · exact GA.Piece.val_injective ((φ.cdga.toMap.app p).map_dlogUnit x.toMul)

lemma map_comp {W : Site} {C : TraySh W} (ψ : B.Arrow C) :
    map (ψ.comp φ) = (map ψ).comp (map φ) :=
  CxSh.Arrow.ext rfl (fun _ => heq_of_eq (Two.ext (fun _ => rfl) (fun _ => rfl)))

end PDLog

end OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline
