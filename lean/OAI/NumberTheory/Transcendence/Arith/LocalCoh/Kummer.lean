module

public import OAI.NumberTheory.Transcendence.Arith.LocalCoh.Defs
public import OAI.NumberTheory.Transcendence.Arith.CentralLift.Ninety
public import OAI.NumberTheory.Transcendence.Shared.ModCyc
import OAI.NumberTheory.Transcendence.Arith.CFT.Globalize
import OAI.NumberTheory.Transcendence.Arith.Place.Log
import OAI.NumberTheory.Transcendence.Shared.PadicMod

/-!
# Continuous Kummer cocycles

We count cocycles directly, using all pth roots of local elements;
the ambiguity by roots of unity then cancels the variable root factor
from the pth-power index. Reuse the local power calculation from the
CFT layer, as well as Hilbert 90.

We also lift to ℤp-twisted cocycles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.LocalCoh

open Representation Module Filter Function
open scoped Topology

open Local CentralLift
variable {p : ℕ} [Fact p.Prime]

open Topology IntermediateField

/-- An open subgroup; flexible presentation so we can iterate taking
stabilizers. -/
structure Base (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] where
  σ : G →* GQp p
  op : IsOpenEmbedding σ

namespace Base

variable {G : Type} [Group G] [TopologicalSpace G]
variable (b : Base p G)

def deg := b.σ.range.index

def w := (cycRed p).comp b.σ

def T := line b.w

lemma lc_w : IsLocallyConstant b.w :=
  (lc_cycRed p).comp_continuous b.op.continuous

lemma lc_T : IsLocallyConstant b.T := lc_line b.lc_w

def sub (S : Subgroup G) (h : IsOpen (S : Set G)) : Base p S where
  σ := b.σ.comp S.subtype
  op := b.op.comp h.isOpenEmbedding_subtypeVal

lemma deg_sub (S : Subgroup G) (h) : (b.sub S h).deg = S.index * b.deg := by
  dsimp [deg,sub]
  rw [MonoidHom.range_comp,Subgroup.range_subtype]
  exact Subgroup.index_map_of_injective _ b.op.injective

include b in
lemma compact : CompactSpace G := by
  constructor
  rw [b.op.isEmbedding.isCompact_iff, Set.image_univ]
  exact (b.σ.range.isClosed_of_isOpen b.op.isOpen_range).isCompact

def K := fixedField b.σ.range

lemma mem_K (x) : x ∈ b.K ↔ ∀ g, b.σ g x = x := by
  simp [K,mem_fixedField_iff]

lemma fixing : b.K.fixingSubgroup = b.σ.range :=
  InfiniteGalois.fixingSubgroup_fixedField
    ⟨_,b.σ.range.isClosed_of_isOpen b.op.isOpen_range⟩

lemma finrank_K : finrank ℚ_[p] b.K = b.deg := by
  rw [finrank_eq_fixingSubgroup_index,b.fixing]
  rfl

instance : FiniteDimensional ℚ_[p] b.K := by
  apply FiniteDimensional.of_finrank_pos
  rw [b.finrank_K, deg, Subgroup.index_eq_card]
  have : DiscreteTopology (GQp p ⧸ b.σ.range) :=
    QuotientGroup.discreteTopology_iff.mpr b.op.isOpen_range
  have := finite_of_compact_of_discrete (X := GQp p ⧸ b.σ.range)
  exact Nat.card_pos

def act : G →* MulAut (Qpbar p)ˣ := spin.comp b.σ

lemma act_val (g) (x) : (b.act g x).val = b.σ g x := rfl

lemma lc_act (x) : IsLocallyConstant (fun g => b.act g x) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
  filter_upwards [(b.op.continuous.tendsto g).eventually
    (eventually_krull_apply_eq (Algebra.IsAlgebraic.isAlgebraic x.val) _)]
    with h hh using Units.ext hh

def inc : b.Kˣ →* (Qpbar p)ˣ :=
  Units.map b.K.val.toMonoidHom

lemma inj_inc : Injective b.inc :=
  fun _ _ h => Units.ext (Subtype.ext (congrArg Units.val h))

@[simp] lemma act_inc (g) (x) : b.act g (b.inc x) = b.inc x :=
  Units.ext ((b.mem_K _).mp x.val.prop g)

lemma range_inc {x} : x ∈ b.inc.range ↔ ∀ g, b.act g x = x := by
  constructor
  · rintro ⟨_,rfl⟩; exact fun g => b.act_inc ..
  · intro h
    let v : b.K := ⟨x,(b.mem_K _).mpr fun g => congrArg Units.val (h g)⟩
    have : v ≠ 0 := fun hv => x.ne_zero (congrArg Subtype.val hv)
    exact ⟨Units.mk0 v this,Units.ext rfl⟩

lemma h90 [IsTopologicalGroup G] {x} (hx : IsLocallyConstant x)
    (h : ∀ g h, x (g*h) = b.act g (x h) * x g) :
    ∃ α, ∀ g, x g = b.act g α / α := by
  let := b.compact
  have e : x 1 = 1 := by simpa using h 1 1
  obtain ⟨a,ha⟩ := ninety b.σ b.op.continuous x (fun g u => (h g u).trans (mul_comm ..))
    ((hx.eventually_eq 1).mono fun _ h => h.trans e)
    (fun g h => by rw [b.op.injective (h.trans (map_one b.σ).symm),e])
  exact ⟨a⁻¹,fun g => by rw [ha,map_inv,inv_div_inv]; rfl⟩

variable (p) in
def ι : qbar →+* Qpbar p :=
  (IsAlgClosed.lift (R := ℚ)).toRingHom

def R := b.inc.range.comap (powMonoidHom p)

open Subgroup in
private lemma index_calc {A B : Type} [CommGroup A] [CommGroup B]
    (j : A →* B) (hj : Injective j)
    (n c : ℕ) (hs : Surjective (powMonoidHom (α := B) n))
    (h : (powMonoidHom (α := A) n).range.index =
      c * Nat.card (powMonoidHom (α := A) n).ker) :
    j.range.relIndex (j.range.comap (powMonoidHom n)) =
      c * Nat.card (powMonoidHom (α := B) n).ker := by
  let p := powMonoidHom (α := B) n
  let q := powMonoidHom (α := A) n
  let R := j.range.comap p
  have eq : p.comp j = j.comp q := MonoidHom.ext fun a => (map_pow j a n).symm
  have hμ : p.ker ≤ R := fun x hx => show p x ∈ j.range by rw [show p x = 1 from hx]; exact one_mem _
  have hr : j.range ≤ R := fun x hx => j.range.pow_mem hx n
  have f := relIndex_map_map p j.range R
  rw [sup_eq_left.mpr hμ, map_comap_eq_self_of_surjective hs,
      MonoidHom.map_range, eq, ← MonoidHom.map_range] at f
  have g := relIndex_map_map_of_injective q.range ⊤ hj
  rw [← MonoidHom.range_eq_map, relIndex_top_right] at g
  have e : p.ker.comap j = q.ker := by
    ext a
    change p (j a) = 1 ↔ q a = 1
    rw [← MonoidHom.comp_apply,eq,MonoidHom.comp_apply]
    exact (map_eq_one_iff j hj)
  have eqk := relIndex_map_map_of_injective ⊥ (p.ker.comap j) hj
  rw [Subgroup.map_bot,Subgroup.map_comap_eq,e, relIndex_bot_left,relIndex_bot_left] at eqk
  have eqp := relIndex_inf_mul_relIndex ⊥ j.range p.ker
  rw [bot_inf_eq,relIndex_bot_left,relIndex_bot_left,eqk] at eqp
  change j.range.relIndex R = c * Nat.card p.ker
  rw [← relIndex_mul_relIndex _ _ _ le_sup_left (sup_le hr hμ),
    ← f,g,h,relIndex_sup_left,← eqp]
  ring

lemma surj_pow : Surjective (powMonoidHom (α := (Qpbar p)ˣ) p) := by
  intro x
  obtain ⟨y,e⟩ := IsAlgClosed.exists_pow_nat_eq x.val (NeZero.pos p)
  have h : y ≠ 0 := by rintro rfl; exact x.ne_zero (e.symm.trans (zero_pow (NeZero.ne p)))
  exact ⟨Units.mk0 y h,Units.ext e⟩

lemma index_R : b.inc.range.relIndex b.R = p ^ (b.deg + 2) := by
  obtain ⟨F,_,h,_⟩ := CFT.globalize (ι p) (H := b.σ.range) b.op.isOpen_range
    (A := Units ℤ) 1 (by simp)
  have e : b.K = localField F (ι p) := by rw [K,h,fixedField_localGal]
  let v := pPlace F (ι p)
  have deg : b.deg = v.val.deg := by
    rw [← b.finrank_K,e,finrank_localField]
    rfl
  let u := Units.mapEquiv ((completionEquiv F (ι p)).trans (equivOfEq e.symm)).toMulEquiv
  have t := index_calc (b.inc.comp u.toMonoidHom) (b.inj_inc.comp u.injective)
    p (p * p ^ v.val.deg) surj_pow (by
      have a := v.index_pow_range (NeZero.ne p)
      rw [padicValNat_self,pow_one] at a
      exact a)
  have hk : Nat.card (powMonoidHom (α := (Qpbar p)ˣ) p).ker = p :=
    ((isPrimitiveRoot_tateRoot p).map_of_injective (ι p).injective).card_rootsOfUnity
  rw [MonoidHom.range_comp,show u.toMonoidHom.range = ⊤ from MonoidHom.range_eq_top.mpr u.surjective,
    ← MonoidHom.range_eq_map,hk] at t
  rw [R,t,deg,pow_add]; ring

section Roots

variable (p)

/-- Compatible parametrization of roots of unity. -/
def root (n : ℕ) : AddChar (ZMod n) (Qpbar p)ˣ where
  toFun a := Units.mk0 (ι p (tateChar n a)) ((map_ne_zero _).mpr (tateChar_ne_zero a))
  map_zero_eq_one' := Units.ext (show ι p (tateChar n 0) = 1 by simp)
  map_add_eq_mul' a b := by
    apply Units.ext
    simp [AddChar.map_add_eq_mul]

lemma root_val (n) (a) : (root p n a).val = ι p (tateChar n a) := rfl

lemma inj_root (n) [NeZero n] : Injective (root p n) :=
  fun _ _ h => injective_tateChar n ((ι p).injective (congrArg Units.val h))

lemma root_pow (n) (a) : root p n a ^ n = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  simp

lemma exists_root (n) [NeZero n] {x} (h : x ^ n = 1) :
    ∃ a, root p n a = x := by
  obtain ⟨i,_,hi⟩ := ((isPrimitiveRoot_tateRoot n).map_of_injective (ι p).injective)
    |>.eq_pow_of_pow_eq_one (ξ := x.val) (congrArg Units.val h)
  exact ⟨i,Units.ext (by simpa [root_val,tateChar_natCast] using hi)⟩

open PadicInt

private def expn (n : ℕ) : AddChar ℤ_[p] (Qpbar p)ˣ where
  toFun x := root p (p^n) (toZModPow n x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [AddChar.map_add_eq_mul]

private lemma expn_eq (n) (x) : expn p n x = root p (p^n) (toZModPow n x) := rfl

private lemma continuous_expn (n) : Continuous (expn p n) :=
  (continuous_of_discreteTopology (f := root p (p^n))).comp (continuous_toZModPow _)

private lemma expn_one (x) : expn p 1 x = root p p (toZMod x) := by
  refine PadicInt.denseRange_natCast.induction_on x
    (isClosed_eq (continuous_expn p _) ((lc_toZMod p).comp _).continuous) fun i => ?_
  rw [expn_eq,map_natCast,map_natCast toZMod,pow_one]

private lemma expn_succ (n) (x) : expn p (n+1) x ^ p = expn p n x := by
  refine PadicInt.denseRange_natCast.induction_on x
    (isClosed_eq ((continuous_expn p _).pow p) (continuous_expn p _)) fun i => ?_
  apply Units.ext
  rw [expn_eq,map_natCast,Units.val_pow_eq_pow_val,root_val,← map_pow,expn_eq,map_natCast (toZModPow n),
    root_val]
  have h : p^n ∣ p^(n+1) := pow_dvd_pow p n.le_succ
  have e := tateChar_pow_div h i
  rw [ZMod.cast_natCast h, show p^(n+1) / p^n = p by rw [pow_succ]; exact Nat.mul_div_cancel_left _ (NeZero.pos _)] at e
  rw [e]

variable {p}

private lemma act_expn (n) (g) (x) :
    b.act g (expn p n x) = expn p n ((cyc p (b.σ g)).val * x) := by
  rw [expn_eq,expn_eq,map_mul]
  apply Units.ext
  rw [act_val, cyc_spec _ (show _ ^ p ^ n = 1 from congrArg Units.val (root_pow ..)),
    ← Units.val_pow_eq_pow_val, ← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_zmod_val]

lemma act_root (g) (x) :
    b.act g (root p p x) = root p p (b.T g x) := by
  have h := b.act_expn 1 g x.val
  rw [expn_one,map_natCast,ZMod.natCast_zmod_val,expn_one,map_mul,map_natCast toZMod,
    ZMod.natCast_zmod_val] at h
  exact h

private lemma expn_exists (x : ℕ → (Qpbar p)ˣ) (hx : x 0 = 1)
    (hs : ∀ n, x (n+1) ^ p = x n) :
    ∃ a, ∀ n, expn p n a = x n := by
  have h (n) : x n ^ p ^ n = 1 := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ',pow_mul,hs,ih]
  let S (n) := {a | expn p n a = x n}
  have c (n) : IsClosed (S n) := isClosed_eq (continuous_expn p n) continuous_const
  have e (n) : (S n).Nonempty := by
    obtain ⟨a,ha⟩ := exists_root p _ (h n)
    refine ⟨a.val,show expn p n _ = _ by rw [expn_eq,map_natCast,ZMod.natCast_zmod_val,ha]⟩
  obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun n a (ha : expn p (n+1) a = _) =>
      show expn p n a = _ by rw [← expn_succ,ha,hs]) e (c 0).isCompact c
  exact ⟨a,Set.mem_iInter.mp ha⟩

end Roots

/-- A Kummer witness for a twisted cocycle. -/
def Wit (z : Z b.T) (α : (Qpbar p)ˣ) : Prop :=
  ∀ g, root p p (z.val g) = b.act g α / α

lemma witness [IsTopologicalGroup G] (z : Z b.T) : ∃ α, b.Wit z α :=
  b.h90 (z.prop.1.comp (root p p)) (fun g h => by
    rw [z.prop.2,AddChar.map_add_eq_mul,← b.act_root])

variable {b} in
lemma Wit.mem {z α} (h : b.Wit z α) : α ∈ b.R :=
  (b.range_inc (x := α ^ p)).mpr fun g => by
    rw [← div_eq_one,map_pow,← div_pow,← h g,root_pow]

lemma exists_wit {α} (ha : α ∈ b.R) : ∃ z, b.Wit z α := by
  have e (g) : (b.act g α / α) ^ p = 1 := by
    rw [div_pow,← map_pow,div_eq_one]
    exact b.range_inc.mp ha g
  choose z hz using fun g => exists_root p _ (e g)
  refine ⟨⟨z, .desc _ _ ?_ (inj_root p p), fun g h => ?_⟩,hz⟩
  · simp_rw [Function.comp_def,hz]
    exact (b.lc_act α).comp (· / α)
  · apply inj_root p p
    rw [hz, AddChar.map_add_eq_mul, ← b.act_root,hz,hz,map_div,map_mul,
      MulAut.mul_apply,div_mul_div_cancel]

variable {b}

lemma Wit.unique {z y α} (h : b.Wit z α) (h' : b.Wit y α) :
    z = y :=
  Subtype.ext (funext fun g => inj_root p p ((h g).trans (h' g).symm))

lemma Wit.mul {z y α β} (h : b.Wit z α) (h' : b.Wit y β) :
    b.Wit (z+y) (α*β) := by
  intro g
  change root p p (_+_) = _
  rw [AddChar.map_add_eq_mul,h g,h' g,map_mul,div_mul_div_comm]

variable (b)

lemma zero_wit {α} : b.Wit 0 α ↔ α ∈ b.inc.range := by
  rw [Wit,b.range_inc]
  refine forall_congr' fun g => ?_
  rw [eq_comm]
  simp [div_eq_one]

open Multiplicative

def kum : b.R →* Multiplicative (Z b.T) where
  toFun x := ofAdd (b.exists_wit x.prop).choose
  map_one' := congrArg ofAdd <| (b.exists_wit (one_mem _)).choose_spec.unique
    (b.zero_wit.mpr (one_mem _))
  map_mul' x y :=
    congrArg ofAdd <| (b.exists_wit (x*y).prop).choose_spec.unique
      ((b.exists_wit x.prop).choose_spec.mul (b.exists_wit y.prop).choose_spec)

lemma kum_wit (x) : b.Wit (b.kum x).toAdd x :=
  (b.exists_wit x.prop).choose_spec

lemma ker_kum : b.kum.ker = b.inc.range.subgroupOf b.R := by
  ext x
  change (b.kum x).toAdd = 0 ↔ x.val ∈ b.inc.range
  rw [← b.zero_wit]
  exact ⟨fun h => h ▸ b.kum_wit x, (b.kum_wit x).unique⟩

variable [IsTopologicalGroup G]

lemma surj_kum : Surjective b.kum := by
  intro z
  obtain ⟨α,h⟩ := b.witness z.toAdd
  exact ⟨⟨α,h.mem⟩, toAdd.injective ((b.kum_wit _).unique h)⟩

lemma card_Z : Nat.card (Z b.T) = p ^ (b.deg + 2) := by
  have e := Subgroup.index_comap_of_surjective ⊥ b.surj_kum
  rw [MonoidHom.comap_bot,b.ker_kum,Subgroup.index_bot] at e
  exact e.symm.trans b.index_R

instance : Finite (Z b.T) :=
  (Nat.card_pos_iff.mp (by rw [b.card_Z]; exact pow_pos (NeZero.pos p) _)).2

lemma dim_Z : finrank (ZMod p) (Z b.T) = b.deg + 2 := by
  apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
  dsimp only
  rw [← b.card_Z, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]

open PadicInt

lemma lift (z : Z b.T) : ∃ u : G → ℤ_[p], Continuous u ∧
    (∀ g h, u (g*h) = (cyc p (b.σ g)).val * u h + u g) ∧
    ∀ g, toZMod (u g) = z.val g := by
  obtain ⟨α,h⟩ := b.witness z
  choose r hr using @surj_pow p _
  let v : ℕ → (Qpbar p)ˣ
    | 0 => α ^ p
    | n+1 => r^[n] α
  have hv : ∀ n, v (n+1) ^ p = v n
    | 0 => rfl
    | n+1 => by
      simp only [v,iterate_succ_apply']
      exact hr _
  have e (g) : ∃ x, ∀ n, expn p n x = b.act g (v n) / v n := by
    refine expn_exists (fun n => _) ?_ ?_
    · exact div_eq_one.mpr (b.range_inc.mp h.mem g)
    · intro n
      rw [div_pow,← map_pow,hv]
  choose u hu using e
  let f x n := expn p n x
  have cf : Continuous f := continuous_pi (continuous_expn p)
  have hf : Injective f := fun _ _ e =>
    PadicInt.ext_of_toZModPow.mp fun n => inj_root p _ (congrFun e n)
  refine ⟨u,(cf.isClosedEmbedding hf).isEmbedding.continuous_iff.mpr ?_,?_,?_⟩
  · simp only [f,Function.comp_def,hu]
    exact continuous_pi fun n => ((b.lc_act (v n)).comp (· / v n)).continuous
  · intro g j
    apply hf
    funext n
    dsimp only [f]
    rw [hu,AddChar.map_add_eq_mul,← act_expn,hu,hu,map_div,map_mul,
      MulAut.mul_apply,div_mul_div_cancel]
  · intro g
    apply inj_root p p
    rw [h g,← expn_one,hu]
    rfl

end Base

end OAI.NumberTheory.Transcendence.Arith.LocalCoh
