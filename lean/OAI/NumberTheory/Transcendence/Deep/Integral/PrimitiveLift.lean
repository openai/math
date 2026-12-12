module

public import OAI.NumberTheory.Transcendence.Deep.Integral.Val
public import OAI.NumberTheory.Transcendence.Deep.Primitive.PrimitiveSpec
public import OAI.NumberTheory.Transcendence.Deep.Et.RecordIso
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Blocks
import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact

/-!
# Extension of the primitive comparison through PD coefficients

Fix one pair. We go from `PrimitiveComparison` to comparison with
coefficients in each of our period rings, each finite exponent.

The steps modulo p:

* Extension by successive graded pieces for finite length;
* Direct sum argument (PD block decomposition) for infinite length.
  Here we use cohomological continuity for compact sites.

Then extend through powers of p. Both finite induction arguments are
short exact sequences of comparisons, with kernel exhibited by
multiplication by a global element, hence with morphisms of sheaves by
inspection.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.Deep.PM

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

/-! ## Dévissage of comparisons -/

/-- Data for comparison. Each scalar extends to the valuation site. -/
structure Test (X : PairScheme) where
  R : Type
  [ring : CommRing R]
  val : RingSh.{1,0} (ValSite X)
  ι : ∀ q, R →+* val.stalk q
  good : ∀ x, val.sheets.Global (fun q => ι q x)

namespace Test

attribute [instance] ring

variable {X : PairScheme}

def arrow (A : Test X) : (AbSh.const (EtSite X.left) A.R).Arrow A.val.toAbSh where
  base := ValSite.left X
  app q := (A.ι q).toAddMonoidHom
  map := by
    change ((ValSite.left X).pullSheets (.const _ A.R)).Map A.val.sheets
      (fun q => A.ι q)
    rw [Geom.pull_const]
    exact Sheets.map_from_const A.good

abbrev cx (A : Test X) := A.arrow.constSingle 0

/-- Success of one comparison. -/
def Pass (A : Test X) : Prop := A.cx.rg.Qiso

structure Square (A B : Test X) where
  f : A.R →+ B.R
  g : ∀ q, A.val.stalk q →+ B.val.stalk q
  map : A.val.sheets.Map B.val.sheets (fun q => g q)
  comm : ∀ q x, g q (A.ι q x) = B.ι q (f x)

variable {A B C : Test X}

abbrev Square.top (u : Square A B) := Et.coeffPost X.left u.f

abbrev Square.sh (u : Square A B) : A.val.toAbSh.Hom B.val.toAbSh := ⟨u.g, u.map⟩

abbrev Square.bot (u : Square A B) := u.sh.single 0

lemma Square.rg (u : Square A B) :
    u.bot.rg.comp A.cx.rg = B.cx.rg.comp u.top.rg := by
  rw [← CxSh.Hom.rg_arrow, ← CxSh.Hom.rg_arrow u.top, ← CxSh.Arrow.rg_comp, ← CxSh.Arrow.rg_comp]
  apply congrArg
  refine CxSh.Arrow.ext
    ((Geom.comp_id (ValSite.left X)).trans (Geom.id_comp _).symm)
    (fun q => heq_of_eq ?_)
  exact Cx.Hom.ext fun _ x => Cx.single.ext (u.comm q (Cx.single.val x))

lemma pass_sum (cs : CohCompactSite.{1,0,0} (EtSite X.left))
    (ct : CohCompactSite.{1,0,0} (ValSite X))
    {I : Type} (u : I → Square A B)
    (hf : IsSum (fun i => (u i).f))
    (hg : ∀ q, IsSum (fun i => (u i).g q)) (ha : A.Pass) : B.Pass := by
  have ht : ShSum (fun i => (u i).top) := fun _ n => hf.single 0 n
  have hb : ShSum (fun i => (u i).bot) := fun q n => (hg q).single 0 n
  intro n
  refine (ht.rg_H cs ⟨0, fun _ => Cx.single.isGE⟩ n).square_bijective
    (hb.rg_H ct ⟨0, fun _ => Cx.single.isGE⟩ n) _ _ ?_ (ha n)
  intro i x
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← (u i).rg, Cx.Hom.comp_H]
  rfl

private lemma zero_rg {S : Site} (F : CxSh S) (h : ∀ q n, Subsingleton ((F.stalk q).E n))
    (n : ℤ) : Subsingleton (F.Rsections.H n) := by
  have E : (CxSh.Hom.id F).rg.H n = 0 := by
    rw [show CxSh.Hom.id F = 0 from CxSh.Hom.ext fun q =>
      Cx.Hom.ext fun i _ => (h q i).elim _ _, CxSh.Hom.rg_zero, Cx.Hom.zero_H]
  rw [CxSh.Hom.rg_id, Cx.Hom.id_H] at E
  exact ⟨fun x y => (DFunLike.congr_fun E x).trans (DFunLike.congr_fun E y).symm⟩

lemma pass_zero (hf : Subsingleton A.R) (hg : ∀ q, Subsingleton (A.val.stalk q)) :
    A.Pass := by
  intro n
  have := zero_rg (CxSh.const (EtSite X.left) (Cx.single 0 A.R))
    (fun _ _ => ⟨fun _ _ => Cx.single.ext (hf.elim _ _)⟩) n
  have := zero_rg (A.val.toAbSh.single 0)
    (fun q _ => ⟨fun _ _ => Cx.single.ext ((hg q).elim _ _)⟩) n
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩

section
variable {R U V : Type*} [CommRing R] [AddCommGroup U] [AddCommGroup V]

/-- Presentation of the SES by a multiplication operator on its middle term. -/
structure Presents (z : R) (a : R →+ U) (b : R →+ V) : Prop where
  onto : Surjective a
  surj : Surjective b
  ker_a (x : R) : z * x = 0 ↔ a x = 0
  ker_b (x : R) : b x = 0 ↔ z ∣ x

lemma Presents.lift {z : R} {a : R →+ U} {b : R →+ V} (h : Presents z a b) :
    ∃ i : U →+ R, (∀ x, i (a x) = z * x) ∧ Injective i ∧ Exact i b := by
  obtain ⟨i, e⟩ := (a.liftOfSurjective h.onto).symm.surjective
    ⟨AddMonoidHom.mul z, fun x hx => (h.ker_a x).mpr hx⟩
  have E (x) : i (a x) = z * x := congrArg (fun g => g.val x) e
  refine ⟨i, E, (injective_iff_map_eq_zero _).mpr ?_, fun x => ?_⟩
  · exact h.onto.forall.mpr fun x => by rw [E, h.ker_a]; exact id
  · rw [h.ker_b]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, E y⟩
    · rintro ⟨u, rfl⟩
      obtain ⟨y, rfl⟩ := h.onto u
      exact ⟨y, E y⟩

end

lemma pass_extension (a : Square B A) (b : Square B C) (z : B.R)
    (hf : Presents z a.f b.f)
    (hg : ∀ q, Presents (B.ι q z) (a.g q) (b.g q))
    (ha : A.Pass) (hc : C.Pass) : B.Pass := by
  obtain ⟨f, he, hfi, hfe⟩ := hf.lift
  choose g hge hgi hgex using fun q => (hg q).lift
  let u : Square A B :=
    { f := f
      g := g
      comm := fun q => hf.onto.forall.mpr fun x => by
        rw [← a.comm, hge, he, map_mul]
      map := a.map.of_surjective (fun q => (hg q).onto)
        (fun U _ h => ((B.good z U).mul h).congr fun q _ => (hge q _).symm) }
  have ht : CxSh.ShortExact u.top b.top :=
    fun _ => Cx.single.shortExact_map 0 f b.f hfi hfe hf.surj
  have hb : CxSh.ShortExact u.bot b.bot :=
    fun q => Cx.single.shortExact_map 0 (g q) (b.g q) (hgi q) (hgex q) (hg q).surj
  exact (ht.rg.maps hb.rg _ _ _ u.rg b.rg).mid ha hc

end Test


open ValSite

variable {p : ℕ} [Fact p.Prime]
variable {R : Type} [CommRing R] [FontaineBase p R]
variable {s t : Cut} {L : ℕ∞} {n m : ℕ}

/-! ## Algebraic dévissage -/

lemma exp_presents (n : ℕ) :
    Test.Presents ((p : PD p R L (n+1 : ℕ)) ^ n)
      (PD.lower le_rfl (by exact_mod_cast Nat.succ_pos n : ((1 : ℕ) : ℕ∞) ≤ _)).toAddMonoidHom
      (PD.lower le_rfl (by exact_mod_cast Nat.le_succ n : (n : ℕ∞) ≤ _)).toAddMonoidHom where
  onto := PD.lower_surj _ _
  surj := PD.lower_surj _ _
  ker_a x := PD.smul_zero_iff rfl _ x
  ker_b x := PD.ker_exp _ x

lemma len_presents {i : ℕ} (e : Cyclo p R) (hi : (i : ℕ∞) < L) (hl : L ≤ (i+1 : ℕ)) :
    Test.Presents (PD.γ L 1 e i)
      (PD.θ₀ (zero_le.trans_lt hi) zero_lt_one).toAddMonoidHom
      (PD.lower hi.le le_rfl).toAddMonoidHom where
  onto := PD.θ₀_surj _ _
  surj := PD.lower_surj _ _
  ker_a x := by
    change _ ↔ PD.θ₀ (zero_le.trans_lt hi) zero_lt_one x = 0
    rw [mul_comm, PD.θ₀_zero, PD.J_decomp, PD.p_zero]
    simp only [zero_dvd_iff, sub_eq_zero]
    rw [show (∃ y, y ∈ PD.fil p R L 1 1 ∧ x = y) ↔ x ∈ PD.fil p R L 1 1 by simp]
    rw [← PD.graded_ker e hi, PD.fil_bot hl]
    rfl
  ker_b x := by
    refine (PD.ker_len hi.le x).trans ?_
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := PD.graded_surj e hx
      exact ⟨a, (sub_eq_zero.mp (PD.vanish hl ha)).trans (mul_comm ..)⟩
    · rintro ⟨y, rfl⟩
      exact Ideal.mul_mem_right _ _ (PD.γ_mem ..)

/-! ## Mod p maps (converting between Red and Ideal Quotient) -/

variable (p R) in
def block (L : ℕ∞) : ModP R p →+* PD p R L 1 :=
  (PD.block L).comp Red.mathlib.symm.toRingHom

variable (p R) in
def theta (hl : 0 < L) : PD p R L 1 →+* ModP R p :=
  Red.mathlib.toRingHom.comp (PD.θ₀ hl zero_lt_one)

lemma theta_block (hl : 0 < L) (x : ModP R p) :
    theta p R hl (block p R L x) = x ^ p := by
  change Red.mathlib (PD.θ₀ _ _ (PD.block _ (Red.mathlib.symm x))) = _
  rw [PD.θ₀_block, map_pow, RingEquiv.apply_symm_apply]

lemma block_mk (x : R) :
    block p R L (Ideal.Quotient.mk _ x) = τ p R L 1 x := by
  change PD.block L (Red.mathlib.symm _) = _
  rw [← Red.mathlib_of, RingEquiv.symm_apply_apply, PD.block_tau]
  rfl

lemma block_surj {L : ℕ∞} (h : L ≤ p) : Surjective (block p R L) :=
  (PD.block_surj h).comp Red.mathlib.symm.surjective

lemma theta_presents {i : ℕ} (e : Cyclo p R) (hi : (i : ℕ∞) < L) (hl : L ≤ (i+1 : ℕ)) :
    Test.Presents (PD.γ L 1 e i)
      (theta p R (zero_le.trans_lt hi)).toAddMonoidHom
      (PD.lower hi.le le_rfl).toAddMonoidHom where
  onto := Red.mathlib.surjective.comp (PD.θ₀_surj _ _)
  surj := PD.lower_surj _ _
  ker_a x := ((len_presents e hi hl).ker_a x).trans (map_eq_zero_iff _ Red.mathlib.injective).symm
  ker_b := (len_presents e hi hl).ker_b

lemma piece_isSum (e : Cyclo p R) :
    IsSum (fun i => (AddMonoidHom.mul.flip (PD.γ ⊤ 1 e (p*i))).comp
      (block p R ⊤).toAddMonoidHom) := by
  have h : IsSum (PD.piece ⊤ e) := by
    have E : Finsupp.liftAddHom (PD.piece ⊤ e) = (PD.blocks e).toAddMonoidHom := by
      ext
      simp [PD.blocks_single]
    unfold IsSum
    rw [E]
    exact (PD.blocks e).bijective
  refine h.transport (.id _) (Red.mathlib (p := p) (R := R)).toRingHom.toAddMonoidHom ?_ bijective_id
    Red.mathlib.surjective
  intro i x
  rw [AddMonoidHom.id_apply, PD.piece_eq]
  change _ = PD.block _ (Red.mathlib.symm (Red.mathlib x)) * _
  rw [RingEquiv.symm_apply_apply]

/-! ## Comparisons over \(R\) -/

variable (p) {X : PairScheme} (u : X.right ⟶ Sp R)

abbrev testRed : Test X where
  R := ModP R p
  val := smallMod X p
  ι := (smallModConst u p).stalk
  good x := (smallModConst u p).good.global (Sheets.global_const _ x)

omit [Fact (Nat.Prime p)] [FontaineBase p R] in
lemma testRed_cx : (testRed p u).cx = modCompareCx u p := rfl

variable [ValOK p X]

abbrev testPD (s : Cut) (n : ℕ) : Test X where
  R := PD p R s.len n
  val := PDSh p (input X) s n
  ι q := PD.map p s.len n (smallConst u q)
  good := global_map p (input X) s n (smallConst u).stalk
    (fun x => (smallConst u).good.global (Sheets.global_const _ x))

abbrev lowerSq (k : t ≤ s) (h : m ≤ n) :
    Test.Square (testPD p u s n) (testPD p u t m) where
  f := (PD.lower (Cut.len_mono k) (by exact_mod_cast h)).toAddMonoidHom
  g _ := (PD.lower (Cut.len_mono k) (by exact_mod_cast h)).toAddMonoidHom
  map := (lowerSh p (input X) k h).vertical
  comm _ x := PD.lower_map _ _ _ x

abbrev blockSq (s : Cut) : Test.Square (testRed p u) (testPD p u s 1) where
  f := (block p R s.len).toAddMonoidHom
  g _ := (block p _ s.len).toAddMonoidHom
  map := by
    refine ((small X).mkMod p).good.of_surjective (fun q => (small X).mkMod_surjective p q) ?_
    exact fun _ _ h => (τ_sheets p (input X) s 1 h).congr fun _ _ => (block_mk _).symm
  comm q x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    let f : R →+* (small X).stalk q := smallConst u q
    change block p _ s.len (Ideal.Quotient.mk _ (f x)) =
      PD.map p s.len 1 f (block p R s.len (Ideal.Quotient.mk _ x))
    rw [block_mk, block_mk]
    exact (map_τ ..).symm

abbrev thetaSq (hl : 0 < L) : Test.Square (testPD p u (.fine L) 1) (testRed p u) where
  f := (theta p R hl).toAddMonoidHom
  g _ := (theta p _ hl).toAddMonoidHom
  comm q x := by
    let y := PD.θ₀ hl zero_lt_one x
    let f : R →+* (small X).stalk q := smallConst u q
    change Red.mathlib (PD.θ₀ hl zero_lt_one (PD.map p L 1 f x)) =
      smallModConst u p q (Red.mathlib y)
    erw [PD.θ₀_map]
    change Red.mathlib (Red.map p f y) = _
    obtain ⟨a, ha⟩ := Red.surj p R y
    erw [← ha, Red.map_of, Red.mathlib_of, Red.mathlib_of]
    rfl
  map := by
    have ht : (testPD p u (.fine 1) 1).val.sheets.Map (testRed p u).val.sheets
        (fun q => theta p _ (L := 1) zero_lt_one) := by
      have hp : (1 : ℕ∞) ≤ p := by exact_mod_cast NeZero.one_le (n := p)
      refine (blockSq p u (.fine 1)).map.of_surjective (fun _ => block_surj hp) ?_
      intro _ _ h
      exact (h.pow p).congr fun _ _ => (theta_block _ _).symm
    have h1 : 1 ≤ L := by exact Order.add_one_le_of_lt hl
    have l := (lowerSq p u (t := .fine 1) (s := .fine L) (by simpa) (le_refl 1)).map
    intro _ _ h
    exact (ht (l h)).congr fun _ _ => congrArg Red.mathlib (PD.θ₀_lower _ _ h1 le_rfl _)

/-! ## Infinite length -/

abbrev Test.Square.rightMul {A B : Test X} (w : Test.Square A B) (z : B.R) :
    Test.Square A B where
  f := (AddMonoidHom.mul.flip z).comp w.f
  g q := (AddMonoidHom.mul.flip (B.ι q z)).comp (w.g q)
  map _ _ h := (w.map h).mul (B.good z _)
  comm q x := by
    change w.g q (A.ι q x) * B.ι q z = B.ι q (w.f x * z)
    rw [w.comm, map_mul]

lemma pass_blocks (cs : CohCompactSite.{1,0,0} (EtSite X.left))
    (ct : CohCompactSite.{1,0,0} (ValSite X))
    (red : (testRed p u).Pass) (e : Cyclo p R) (sl : s.len = ⊤) :
    (testPD p u s 1).Pass := by
  refine Test.pass_sum cs ct
    (fun i => (blockSq p u s).rightMul (PD.γ s.len 1 e (p*i))) ?_ ?_ red
  · change IsSum (fun i =>
      (AddMonoidHom.mul.flip (PD.γ s.len 1 e (p*i))).comp
        (block p R s.len).toAddMonoidHom)
    rw [sl]
    exact piece_isSum e
  · intro q
    let f : R →+* (small X).stalk q := smallConst u q
    change IsSum (fun i =>
      (AddMonoidHom.mul.flip (PD.map p s.len 1 f (PD.γ s.len 1 e (p*i)))).comp
        (block p ((small X).stalk q) s.len).toAddMonoidHom)
    simp only [PD.map_γ]
    rw [sl]
    exact piece_isSum (e.map f)

/-! ## Finite lengths and conclusion -/

lemma PD_len_zero (N : ℕ∞) : Subsingleton (PD p R 0 N) :=
  ⟨fun _ _ => sub_eq_zero.mp (PD.vanish (i := 0) le_rfl (PD.mem_zero _))⟩

lemma PD_exp_zero : Subsingleton (PD p R L 0) :=
  subsingleton_of_zero_eq_one ((PD.killed p R L 0).symm.trans (pow_zero _))

lemma pass_len (red : (testRed p u).Pass) (e : Cyclo p R) (i : ℕ) :
    (testPD p u (.fine i) 1).Pass := by
  induction i with
  | zero =>
    exact Test.pass_zero (PD_len_zero p _) (fun _ => PD_len_zero p _)
  | succ i ih =>
    have hi : (i : ℕ∞) < (i+1 : ℕ) := by exact_mod_cast Nat.lt_succ_self i
    have k : Cut.fine i ≤ .fine (i+1 : ℕ) := by simp
    refine Test.pass_extension (thetaSq p u (zero_le.trans_lt hi))
      (lowerSq p u k le_rfl) (PD.γ _ 1 e i) (theta_presents e hi le_rfl) ?_ red ih
    intro q
    let f : R →+* (small X).stalk q := smallConst u q
    change Test.Presents (PD.map p (i+1 : ℕ) 1 f (PD.γ _ 1 e i)) _ _
    rw [PD.map_γ]
    exact theta_presents (e.map f) hi le_rfl

theorem pass_PD (cs : CohCompactSite.{1,0,0} (EtSite X.left))
    (ct : CohCompactSite.{1,0,0} (ValSite X))
    (red : (testRed p u).Pass) (s : Cut) (n : ℕ) :
    (testPD p u s n).Pass := by
  have base : (testPD p u s 1).Pass := by
    let e := FontaineBase.root p R
    cases s with
    | coarse => exact pass_blocks p u cs ct red e rfl
    | fine L =>
      induction L with
      | top => exact pass_blocks p u cs ct red e rfl
      | coe i => exact pass_len p u red e i
  induction n with
  | zero => exact Test.pass_zero (PD_exp_zero p) (fun _ => PD_exp_zero p)
  | succ n ih =>
    refine Test.pass_extension (lowerSq p u (le_refl s) (Nat.succ_pos n))
      (lowerSq p u (le_refl s) (Nat.le_succ n)) ((p : PD p R s.len (n+1 : ℕ)) ^ n)
      (exp_presents n) ?_ base ih
    intro q
    let f : R →+* (small X).stalk q := smallConst u q
    change Test.Presents
      (PD.map p s.len (n+1 : ℕ) f ((p : PD p R s.len (n+1 : ℕ)) ^ n)) _ _
    rw [map_pow, map_natCast]
    exact exp_presents n

end OAI.NumberTheory.Transcendence.Deep.PM
