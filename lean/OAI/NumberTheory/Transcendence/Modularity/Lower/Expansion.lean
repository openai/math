module

public import OAI.NumberTheory.Transcendence.Modularity.Lower.Generators
public import OAI.NumberTheory.Transcendence.Modularity.Classicality.QC
public import OAI.NumberTheory.Transcendence.Modularity.Multiplier.Spec
import OAI.NumberTheory.Transcendence.Modularity.Descent.Jacquet
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmFactor
import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalAdOp

/-!
# Products, expansions and action

Final part of the proof of `Modularity.Lower`.

* Realize our family in adelic quasimodular cusp forms. Evaluate on a suitable set
  (stable under good Hecke moves); every Fourier coefficient tuple lies in the
  Whittaker module, and coefficient 1 assumes all the specified generators.
* Multiply by a diamond multiplier congruent to 1 on this set. The coefficient
  at 1 is unchanged (as a tuple) modulo the maximal-ideal-of-scalars times the module.
* Write these products as sums of packet pieces. By semisimplicity and local
  equivariance, the pieces still pass the away-from-p probes with diamond changed to Iwahori.
* Congruence on the set of all legal arguments is stable under acting (on both
  sides) by good Hecke operators, since these can be written as sums of right
  translations staying inside this set. Therefore also by the interpolant
  from `Lower.Family`, which kills the right side while acting by the gap
  on the left.
* Conclude `Lower.assemblyStep` using the reduction `of_action` from
  `Lower.Generators`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Lower
open Nat (Primes)
open Arith Arith.Local Filter

variable {p : Primes} {q : Primes} {b : Base p} {I : Type} {F : Family b I}

open UpperHalfPlane

/-! ### Allowed arguments -/

/-- Sufficient triangular moves at good primes. -/
inductive Move (q : Primes) : GLq q → Prop where
  | one : Move q 1
  | unip {g} : Move q g → ∀ x, Move q (GLq.n q x * g)
  | diag {g} : Move q g → ∀ y, Move q (GLq.a q y * g)
  | cent {g} : Move q g → Move q (GLq.z q (GLq.πq q) * g)

lemma Move.mul {g h} (hg : Move q g) (hh : Move q h) : Move q (g*h) := by
  induction hg with
  | one => simpa
  | unip _ _ ih => rw [mul_assoc]; exact ih.unip _
  | diag _ _ ih => rw [mul_assoc]; exact ih.diag _
  | cent _ ih => rw [mul_assoc]; exact ih.cent

namespace Family

variable (F)

structure Legal (g : GLAd) : Prop where
  at_p : g p = 1
  bad : ∀ q ∈ F.bad, ∃ y, g q = GLq.a q y
  good : ∀ q, F.Good q → Move q (g q)

def point (y : Vectors.Args) : GLAd :=
  ⟨fun q => if q ∈ F.bad then GLq.a q (y q) else 1,
    F.bad.eventually_cofinite_notMem.mono (fun _ h => by simp [h])⟩

lemma point_in (y) (h : q ∈ F.bad) : F.point y q = GLq.a q (y q) :=
  ite_eq_left h

lemma point_out (y) (h : q ∉ F.bad) : F.point y q = 1 :=
  ite_eq_right h

lemma legal_point (y) : F.Legal (F.point y) := by
  refine ⟨F.point_out _ F.p_not_bad, fun _ h => ⟨_, F.point_in _ h⟩, fun q h => ?_⟩
  rw [F.point_out _ (F.good_iff.mp h).2]
  exact .one

variable {F}

lemma Legal.shift {g} (hg : F.Legal g) (hq : F.Good q) {k} (hk : Move q k) :
    F.Legal (g * GLAd.single q k) := by
  constructor
  · simp [hq.ne.symm,hg.at_p]
  · intro v hv
    have ne := ne_of_mem_of_not_mem hv (F.good_iff.mp hq).2
    simpa [ne] using hg.bad v hv
  · intro v hv
    rcases eq_or_ne v q with rfl|hne
    · simpa using (hg.good v hv).mul hk
    · simpa [hne] using hg.good v hv

end Family

namespace Vectors

variable (V : Vectors F)

/-- Realized quasimodular cusp form. -/
def form (i) := (F.e i).realize (V.v i)

def coeff (g : GLAd) (r : ℚ) (i) := Q r ((V.form i).val g)

lemma sphW_mem (hq : F.Good q) (y) {t d : I → ℂ}
    (ht : t ∈ F.T) (hd : d ∈ F.T) :
    (fun i => GLq.sphW q (t i) (d i) y) ∈ F.T := by
  -- As in Descent's tests_sphW.
  have eu n : (fun i => eulerCoeff (t i) (d i) n) ∈ F.T := by
    convert (eulerCoeff (R := F.T) ⟨_,ht⟩ ⟨_,hd⟩ n).property using 1
    funext i
    exact (eulerCoeff_map ((Pi.evalRingHom _ i).comp F.T.subtype)
      ⟨_,ht⟩ ⟨_,hd⟩ n).symm
  simp only [GLq.sphW, div_eq_mul_inv, ← inv_pow]
  split
  · exact F.T.mul_mem (eu _) (F.T.pow_mem (F.qinv_mem hq.ne) _)
  · exact F.T.zero_mem

lemma W_mem [Packets] [GLq.Whittaker] (hq : F.Good q) {k} (hk : Move q k) (y) :
    V.W q (GLq.a q y * k) ∈ F.T := by
  induction hk generalizing y with
  | one =>
    rw [mul_one]
    convert sphW_mem hq y hq.T_mem (F.T.mul_mem (F.const_mem (.natCast p q)) hq.S_mem)
      using 1
    funext i
    obtain ⟨hf,hg⟩ := (V.loc i q).spherical hq
    exact (F.e i).L_spherical (hq.packet i) hf hg y
  | diag _ z ih =>
    rw [← mul_assoc, ← map_mul]; exact ih (y * z)
  | unip _ x ih =>
    rw [← mul_assoc,G2.a_n,mul_assoc]
    convert F.T.mul_mem (F.const_mem (Descent.pnorm_ψ p (y.val * x)).le) (ih y) using 1
    funext i
    rw [W,map_mul,Module.End.mul_apply]
    exact (F.e i).L_whitt q _ _
  | cent _ ih =>
    rw [← mul_assoc, ← G2.z_comm,mul_assoc]
    convert F.T.mul_mem hq.S_mem (ih y) using 1
    funext i
    rw [W,map_mul,Module.End.mul_apply]
    exact (congrArg _ ((F.e i).S_loc (hq.packet i) _)).trans (map_smul ..)

lemma W_p (y) (i) :
    V.W p (GLq.a p y) i = if GLq.ordq p y = 0 then 1 else 0 :=
  (V.loc i p).depleted rfl y

lemma W_p_mem (x : ℚˣ) :
    (fun _ => (x.val : ℂ)) * V.W p (GLq.a p (Ifd.rat x p)) ∈ F.T := by
  by_cases h : GLq.ordq p (Ifd.rat x p) = 0
  · have he : V.W p (GLq.a p (Ifd.rat x p)) = 1 := by ext; simp [V.W_p,h]
    rw [he, mul_one]
    apply F.const_mem
    rw [Integral,pnorm_def,map_ratCast, ← map_ratCast (algebraMap ℚ_[p] (Qpbar p)),
        norm_algebraMap']
    simpa using ((GLq.ordq_zero ..).mp h).le
  · have he : V.W p (GLq.a p (Ifd.rat x p)) = 0 := by ext; simp [V.W_p,h]
    rw [he, mul_zero]
    exact F.T.zero_mem

lemma W_good_one (hq : F.Good q) {k} (hk : k ∈ GLq.K q) (i) :
    V.W q k i = 1 := by
  obtain ⟨hf,eh⟩ := (V.loc i q).spherical hq
  rw [W,((F.e i).loc q).mem_Fixed.mp hf _ hk, eh]

variable [QC.API]

lemma coeff_eq (g : GLAd) {r : ℚ} (hr : 0 < r) (i) :
    V.coeff g r i = r * ∏ᶠ q, V.W q ((GLAd.a (Ifd.rat (Units.mk0 r hr.ne')) * g) q) i := by
  rw [coeff, form, QC.API.Q_realize _ _ _ _ hr, ← Entry.W_apply,V.W_gl]
  rfl

theorem coeff_point (y) : V.coeff (F.point y) 1 = V.product y := by
  funext i
  rw [V.coeff_eq _ (by simp),Rat.cast_one,one_mul,
    show Units.mk0 (1 : ℚ) _ = 1 from Units.ext rfl,map_one,map_one,one_mul,
    product, Finset.prod_apply]
  rw [finprod_eq_prod_of_mulSupport_subset (s := F.bad)]
  · exact Finset.prod_congr rfl fun q h => by rw [F.point_in y h,Y]
  · intro q h
    by_contra hq
    apply h
    beta_reduce
    rw [F.point_out y hq]
    rcases eq_or_ne q p with rfl|hne
    · simpa using V.W_p 1 i
    · exact V.W_good_one (F.good_iff.mpr ⟨hne,hq⟩) (one_mem _) i

theorem coeff_mem [Packets] [GLq.Whittaker] {g} (hg : F.Legal g) (r) :
    V.coeff g r ∈ V.M := by
  rcases le_or_gt r 0 with hr|hr
  · have e : V.coeff g r = 0 := funext fun i => QC.Q_nonpos (V.form i).property _ hr
    rw [e]; exact V.M.zero_mem
  let x := Ifd.rat (Units.mk0 r hr.ne')
  let h := GLAd.a x * g
  let s := insert p F.bad
  have hf : {q | ¬ (F.Good q ∧ h q ∈ GLq.K q)}.Finite := F.cof.and h.2
  have hs : s ⊆ hf.toFinset := by
    intro q hq
    rw [hf.mem_toFinset]
    exact fun hp => (Finset.mem_insert.mp hq).elim (F.good_iff.mp hp.1).1 (F.good_iff.mp hp.1).2
  let w q := V.W q (h q)
  have ec : V.coeff g r = (fun _ => (r : ℂ)) * ∏ q ∈ hf.toFinset, w q := by
    funext i
    rw [V.coeff_eq g hr, Pi.mul_apply, Finset.prod_apply]
    congr 1
    apply finprod_eq_prod_of_mulSupport_subset
    intro q hq
    exact hf.mem_toFinset.mpr fun hp => hq (V.W_good_one hp.1 hp.2 i)
  have et : (∏ q ∈ hf.toFinset \ s, w q) ∈ F.T := by
    refine prod_mem fun q hq => ?_
    have hv : F.Good q := F.good_iff.mpr (by simpa [s] using (Finset.mem_sdiff.mp hq).2)
    simpa [w,h] using V.W_mem hv (hg.good q hv) (x q)
  have ep : (fun _ => (r : ℂ)) * w p ∈ F.T := by
    have e : h p = GLq.a p (x p) := by simp [h,hg.at_p]
    unfold w
    rw [e]
    exact V.W_p_mem (Units.mk0 r hr.ne')
  have eb : (∏ q ∈ F.bad, w q) ∈ V.M := by
    choose! y hy using hg.bad
    convert V.product_mem (fun q => x q * y q) using 1
    exact Finset.prod_congr rfl fun q hq => by simp [w,h,hy q hq,Y]
  rw [ec, ← Finset.prod_sdiff hs, Finset.prod_insert F.p_not_bad,
    mul_left_comm, ← mul_assoc (fun _ => (r : ℂ))]
  exact V.M.smul_mem ⟨_,et⟩ (V.M.smul_mem ⟨_,ep⟩ eb)

end Vectors

/-! ### Multiplier -/

namespace Base

abbrev char (b : Base p) := GLq.dia b.s b.χ 1

abbrev flip (b : Base p) := b.char ^ (p.val - 1)

lemma char_pow (b : Base p) (a) : b.char a ^ p.val = 1 := by
  rw [char,GLq.dia_apply,MonoidHom.one_apply,mul_one, ← MonoidHom.pow_apply,b.pow]
  rfl

lemma flip_char (b : Base p) (a) : b.flip a * b.char a = 1 := by
  rw [flip,MonoidHom.pow_apply,← pow_succ,Nat.sub_add_cancel p.prop.one_lt.le,b.char_pow]

structure WeightUp (b : Base p) where
  k : ℕ
  h : GLAd → ℍ → ℂ
  good : Multiplier.DiamondLike p b.s b.flip k h

lemma exists_weightUp (b : Base p) [Multiplier.DiamondTheorem] : Nonempty b.WeightUp := by
  have hp : p.val = 3 ∨ p.val = 5 := by
    have hu := b.good.small
    obtain ⟨n, hn⟩ := p.prop.odd_of_ne_two b.hp
    have := p.prop.two_le
    omega
  obtain ⟨k, -, h, hh⟩ := Multiplier.DiamondTheorem.exists_diamond p hp b.s b.hs b.ne b.flip
    (fun a => by rw [flip,MonoidHom.pow_apply,pow_right_comm,b.char_pow,one_pow])
    (fun a ha => by
      have h := ((GLq.mem_Kp ..).mp ha).2
      simp only [pow_one] at h
      have e := (GLq.iRed_eq b.s a 1).mpr ⟨h _ _,h _ _⟩
      simp [flip,char,GLq.dia_apply,e])
  exact ⟨k,h,hh⟩

end Base

section

variable (V : Vectors F) (H : b.WeightUp) [QC.API]

namespace Vectors

def raised (i) := H.good.toMultiplier.multiply (V.form i)

lemma raised_congr [Packets] [GLq.Whittaker] {g} (hg : F.Legal g) :
    V.coeff g 1 - (fun i => Q 1 ((V.raised H i).val g)) ∈ F.J • V.M := by
  let h := (fun _ => (1 : ℂ)) - H.h g
  have hh : Regular h := regularAlgebra.sub_mem (Regular.const 1) (H.good.regular g)
  have hp (t) : pnorm p (Q t h) < 1 := by
    have hz := Complex.isPrimitiveRoot_exp p p.prop.ne_zero
    rw [map_sub, Q_const, ← neg_sub, AbsoluteValue.map_neg]
    exact (H.good.congr _ hz g (by rw [hg.at_p]; exact one_mem _) t).trans_lt
      ((Red.of_prime hz.pow_eq_one).close (Red.one p)).lt
  let s := (hh.finite_support 1).toFinset
  have hs : (∑ t ∈ s, fun i => Q t h * V.coeff g (1-t) i) ∈ F.J • V.M :=
    sum_mem fun t _ => F.small_mul_mem _ (hp t) (V.coeff_mem hg _)
  convert hs using 1
  funext i
  rw [Pi.sub_apply, Finset.sum_apply]
  simp only [coeff]
  rw [← hh.Q_mul (QC.regular (V.form i).property g) 1 s
        (fun _ hl hn => (hh.finite_support 1).mem_toFinset.mpr ⟨hl,hn⟩)]
  rw [show h = 1 - H.h g from rfl, sub_mul, one_mul,map_sub]
  rfl

lemma raised_pass (i) (hne : q ≠ p) :
    Passes ((F.panel i).set b.s .iw q)
      ((QC.rep ((F.e i).wt + H.k)).pull (GLAd.single q)) (V.raised H i) := by
  have h : Passes (F.panel i q) ((QC.rep (F.e i).wt).pull (GLAd.single q)) (V.form i) :=
    (V.pass_gl hne i).map ((F.e i).realize.pull _)
  rcases eq_or_ne q b.s with rfl|hne'
  · rw [Panel.set_self,Passes.iw,Rep.mem_Fixed]
    rw [F.panel_s] at h
    intro a ha
    let j : GLq.I b.s := ⟨a,ha⟩
    have e : (QC.rep (F.e i).wt).ρ (GLAd.single _ a) (V.form i) = b.char j • V.form i :=
      h.dia j
    refine (H.good.toMultiplier.multiply_char _ (b.flip j) (fun x => ?_) (V.form i)).trans ?_
    · rw [H.good.diamond x _ ((GLAd.single_mem_K ..).mpr (GLq.K0_le _ _ ha)) (by simpa)]
      congr 2
      exact Subtype.ext (by simp [j])
    · rw [e,map_smul,smul_smul,b.flip_char,one_smul]
      rfl
  · rw [Panel.set_ne _ hne']
    refine h.map_K (σ := (QC.rep ((F.e i).wt + H.k)).pull (GLAd.single q))
      ((F.tame i).good q hne) (H.good.toMultiplier.multiply (k := (F.e i).wt)) ?_
    intro g hg x
    symm
    refine (H.good.toMultiplier.multiply_char _ 1 (fun y => ?_) x).trans (one_smul ℂ _)
    rw [H.good.diamond y _ ((GLAd.single_mem_K ..).mpr hg) (by simp [hne'.symm]),
      show (⟨_,_⟩ : GLq.I b.s) = 1 from Subtype.ext (by simp [hne'.symm]),map_one]

end Vectors

/-! ### Packet pieces -/

structure Piece where
  e : Entry
  v : e.gl

def Piece.value (x : Piece) (g : GLAd) : ℂ := Q 1 ((x.e.realize x.v).val g)

def Piece.Good (x : Piece) (q : Primes) : Prop :=
  x.e.Good q ∧ x.v ∈ (x.e.gl.pull (GLAd.single q)).Fixed (GLq.K q)

def Vectors.start (i : I) : Piece := ⟨F.e i, V.v i⟩

omit [QC.API] in
lemma Vectors.start_good [Packets] (i) (h : F.Good q) : (V.start i).Good q := by
  have ha := V.pass_gl h.ne i
  rw [h.sph, Passes.sph] at ha
  exact ⟨h.packet i,ha⟩

omit [QC.API] in
def qcEval (w : ℕ) (g : GLAd) : QC.rep w →ₗ[ℂ] ℂ :=
  Q 1 ∘ₗ LinearMap.proj g ∘ₗ (QC w).subtype

lemma split_eval [Packets] {w : ℕ} (y : QC.rep w) :
    ∃ (J : Type) (_ : Fintype J) (x : J → Piece),
      (∀ j, (x j).v ≠ 0 ∧ ∃ L : (QC.rep w).Hom' (x j).e.gl, L y = (x j).v) ∧
      ∀ g, qcEval w g y = ∑ j, (x j).value g := by
  classical
  let D := {e : Entry // e.wt = w}
  let P (d : D) := d.val.gl
  let f (d : D) : (P d).Hom' (QC.rep w) := d.val.realizeAt d.property
  let lift := Rep.dsumLift P f
  have h : Function.Surjective lift := by
    change Function.Surjective lift.toLinearMap
    apply LinearMap.range_eq_top.mp
    rw [eq_top_iff, ← QC.API.span_realize]
    refine iSup_le fun e => iSup_le fun he => ?_
    rintro _ ⟨v,rfl⟩
    exact ⟨_, Rep.dsumLift_In P f ⟨e,he⟩ v⟩
  obtain ⟨proj,hproj⟩ :=
    (Rep.IsSS.dsum (P := P) fun d => d.val.gl_ai.ss).split lift h
  let s := DFinsupp.support (proj y)
  let v d := Rep.dsumProj P d (proj y)
  let piece (d : D) : Piece := ⟨d.val, v d⟩
  refine ⟨s, inferInstance, fun d => piece d.val, fun j =>
    ⟨DFinsupp.mem_support_iff.mp j.property, (Rep.dsumProj P j.val).comp proj,rfl⟩, fun g => ?_⟩
  have he : ∑ d ∈ s, f d (v d) = y := by
    simp_rw [← Rep.dsumLift_In P f, ← map_sum]
    unfold s v
    rw [Rep.dsum_sum_support]
    exact hproj y
  rw [← s.sum_attach] at he
  exact (congrArg (qcEval w g) he.symm).trans (map_sum ..)

/-- Indexing and coefficients for simultaneous congruences against the initial family. -/
structure Decomposition where
  J : I → Type
  [finite : ∀ i, Fintype (J i)]
  term : ∀ i, J i → Piece
  tests (i j) : ((F.panel i).set b.s .iw).Tests p (term i j).e
  good (i j q) : F.Good q → (term i j).Good q
  congr (g) : F.Legal g →
    (fun i => (V.start i).value g - ∑ j, (term i j).value g) ∈ F.J • V.M

omit [QC.API] in
lemma Piece.from_pass [Packets] (x : Piece) (hne : x.v ≠ 0) {a}
    (h : Passes a (x.e.gl.pull (GLAd.single q)) x.v) :
    a.Hits p x.e ∧ (a = .sph → x.Good q) := by
  obtain ⟨f,hf⟩ := (x.e.hasFactor q).exists_detect hne
  have ht : a.Hits p x.e := (h.map f).hits hf
  refine ⟨ht, ?_⟩
  rintro rfl
  exact ⟨(Probe.sph_hits _).mp ht, Passes.sph.mp h⟩

theorem Vectors.decomposition [Packets] [GLq.Whittaker] [Multiplier.DiamondTheorem] :
    Nonempty (Decomposition V) := by
  obtain ⟨H⟩ := b.exists_weightUp
  choose J fin term maps eq using fun i => split_eval (V.raised H i)
  have both (i j q) (hne : q ≠ p) :
      ((F.panel i).set b.s .iw q).Hits p (term i j).e ∧
      ((F.panel i).set b.s .iw q = .sph → (term i j).Good q) := by
    obtain ⟨hz,L,eh⟩ := maps i j
    have h := (V.raised_pass H i hne).map (L.pull (GLAd.single q))
    exact (term i j).from_pass hz (by rw [← eh]; exact h)
  exact ⟨{
    J := J
    term := term
    tests i j q h := (both i j q h).1
    good i j q h := (both i j q h.ne).2 (by rw [Panel.set_ne _ h.ne_s,h.sph])
    congr g h := by
      simp_rw [← eq]
      exact V.raised_congr H h
  }⟩

end

attribute [local instance] Decomposition.finite

/-! ### Acting by good Hecke moves on coefficient congruences -/

def last (q : Primes) := GLq.d q (GLq.πq q)

def standard (q : Primes) (n : Fin q.val) :=
  GLq.n q n.val * GLq.a q (GLq.πq q)

def central (q : Primes) := GLq.z q (GLq.πq q)

lemma central_move (q) : Move q (central q) := by
  simpa [central] using Move.cent (.one (q := q))

lemma last_move (q) : Move q (last q) := by
  have h := (central_move q).diag ((GLq.πq q)⁻¹)
  rwa [map_inv, central, ← G2.a_d, inv_mul_cancel_left] at h

lemma standard_move (q n) : Move q (standard q n) := by
  unfold standard
  exact .unip (by simpa using Move.diag .one (GLq.πq q)) _

namespace Piece

def evalAt (x : Piece) (g : GLAd) : x.e.gl →ₗ[ℂ] ℂ :=
  (qcEval x.e.wt g).comp x.e.realize.toLinearMap

lemma evalAt_v (x g) : evalAt x g x.v = x.value g := rfl

lemma evalAt_apply (x g k) :
    evalAt x g (x.e.gl.ρ k x.v) = x.value (g * k) := by
  change qcEval _ g (x.e.realize _) = _
  rw [x.e.realize.map_ρ]
  rfl

variable [Packets] {x : Piece}

lemma Good.T_mul (h : x.Good q) (g : GLAd) :
    x.e.T q * x.value g =
      (∑ n, x.value (g * GLAd.single q (standard q n))) +
        x.value (g * GLAd.single q (last q)) := by
  have e : x.e.T q • x.v = GLAd.opT x.e.gl q x.v := (x.e.T_gl h.2).symm
  have he := congrArg (x.evalAt g) e
  rw [map_smul,evalAt_v, GLAd.opT_def,GLAd.opU_def,LinearMap.add_apply,map_add,
     LinearMap.sum_apply,map_sum] at he
  simp only [← evalAt_apply]
  exact he

lemma Good.S_mul (h : x.Good q) (g : GLAd) :
    x.e.S q * x.value g = x.value (g * GLAd.single q (central q)) := by
  have e : x.e.S q • x.v = GLAd.opS x.e.gl q x.v := (x.e.S_gl h.1 x.v).symm
  have he := congrArg (x.evalAt g) e
  rw [map_smul,evalAt_v, GLAd.opS_def,evalAt_apply] at he
  exact he

end Piece

namespace Decomposition

variable {V : Vectors F} (D : Decomposition V)

abbrev Idx := I ⊕ (Σ i, D.J i)

def piece : D.Idx → Piece :=
  Sum.elim V.start (fun j => D.term j.1 j.2)

def values (g : GLAd) (u) := (D.piece u).value g

def diff : (D.Idx → ℂ) →ₗ[ℂ] (I → ℂ) where
  toFun z i := z (.inl i) - ∑ j, z (.inr ⟨i,j⟩)
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]; ring
  map_smul' _ _ := by ext; simp [← Finset.mul_sum, mul_sub]

def Cong (a : D.Idx → ℂ) : Prop :=
  ∀ g, F.Legal g → D.diff (a * D.values g) ∈ F.J • V.M

/-- Multipliers preserving congruences, simultaneously on all legal arguments. -/
def ring : Subring (D.Idx → ℂ) where
  carrier := {b | ∀ a, D.Cong a → D.Cong (a * b)}
  zero_mem' _ _ _ _ := by rw [mul_zero,zero_mul,map_zero]; exact Submodule.zero_mem _
  add_mem' h k a ha g hg := by
    rw [mul_add,add_mul,map_add]
    exact Submodule.add_mem _ (h a ha g hg) (k a ha g hg)
  neg_mem' h a ha g hg := by
    rw [mul_neg,neg_mul,map_neg]
    exact Submodule.neg_mem _ (h a ha g hg)
  one_mem' a ha := by rwa [mul_one]
  mul_mem' h k a ha := by rw [← mul_assoc]; exact k _ (h a ha)

lemma one_cong : D.Cong 1 := by
  intro g hg
  rw [one_mul]
  exact D.congr g hg

lemma ring_cong {a} (ha : a ∈ D.ring) : D.Cong a := by
  simpa using ha 1 D.one_cong

lemma const_mem (z : ℂ) (hz : Integral p z) : (fun _ => z) ∈ D.ring := by
  intro a ha g hg
  rw [mul_comm a,mul_assoc]
  change D.diff (z • (a * D.values g)) ∈ _
  rw [map_smul]
  exact (F.J • V.M).smul_mem ⟨_, F.const_mem hz⟩ (ha g hg)

variable [Packets]

lemma piece_good (hq : F.Good q) (u) : (D.piece u).Good q := by
  cases u with
  | inl i => exact V.start_good i hq
  | inr j => exact D.good j.1 j.2 q hq

/-- Acting with T. -/
lemma T_mem (hq : F.Good q) : (fun u => (D.piece u).e.T q) ∈ D.ring := by
  intro a ha g hg
  have he : (fun u => (D.piece u).e.T q) * D.values g =
      (∑ n, D.values (g * GLAd.single q (standard q n))) +
          D.values (g * GLAd.single q (last q)) := by
    funext u
    rw [Pi.add_apply,Finset.sum_apply]
    exact (D.piece_good hq u).T_mul g
  rw [mul_assoc, he,mul_add,Finset.mul_sum,map_add,map_sum]
  exact add_mem (sum_mem fun n _ => ha _ (hg.shift hq (standard_move _ n)))
    (ha _ (hg.shift hq (last_move _)))

lemma S_mem (hq : F.Good q) : (fun u => (D.piece u).e.S q) ∈ D.ring := by
  intro a ha g hg
  have he : (fun u => (D.piece u).e.S q) * D.values g =
      D.values (g * GLAd.single q (central q)) :=
    funext fun u => (D.piece_good hq u).S_mul g
  rw [mul_assoc, he]
  exact ha _ (hg.shift hq (central_move _))

lemma rich :
    Rich p (Sum.elim F.e (fun j : (Σ i, D.J i) => (D.term j.1 j.2).e)) D.ring := by
  have he : Sum.elim F.e (fun j : (Σ i, D.J i) => (D.term j.1 j.2).e) =
      (fun u => (D.piece u).e) := funext fun u => by cases u <;> rfl
  rw [he]
  exact ⟨D.const_mem, F.cof.mono fun _ h => ⟨D.T_mem h, D.S_mem h⟩⟩

omit [Packets] in
lemma diff_left (g) :
    D.diff (Sum.elim F.X (fun _ => 0) * D.values g) = F.X * V.coeff g 1 := by
  funext i
  simp only [diff,LinearMap.coe_mk,AddHom.coe_mk, Pi.mul_apply, Sum.elim_inl,
    Sum.elim_inr, zero_mul, Finset.sum_const_zero, sub_zero]
  rfl

include D in
theorem act [Finite I] [QC.API] [Pat.Counts] [GLq.Theory] [Weighted] [FrobeniusDensity]
    (y) : F.X * V.product y ∈ F.J • V.M := by
  have hc := D.ring_cong (F.interpolate (fun j : (Σ i, D.J i) => (D.term j.1 j.2).e)
    (fun j => ⟨j.1, D.tests j.1 j.2⟩) D.rich)
  rw [← V.coeff_point, ← D.diff_left]
  exact hc _ (F.legal_point y)

end Decomposition

theorem assemblyStep [Packets] [Bridge] [GLq.Whittaker] [ProductTheory]
    [Pat.Counts] [GLq.Theory] [Weighted] [FrobeniusDensity] [QC.API] [Multiplier.DiamondTheorem]
    (bm : Volume.BM) :
    Lower :=
  of_action bm (fun V y => V.decomposition.elim fun D => D.act y)

end OAI.NumberTheory.Transcendence.Modularity.Lower
