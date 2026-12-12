module

public import OAI.NumberTheory.Transcendence.Modularity.Def.SelmerScore
public import OAI.NumberTheory.Transcendence.Modularity.Def.SelmerCharacters
public import OAI.NumberTheory.Transcendence.Modularity.Def.SelmerConstraint
public import OAI.NumberTheory.Transcendence.Arith.FunctionCocycle
import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def.Selmer

open Arith Local Function
open Representation hiding Equiv
open Module (finrank)

variable {p : Nat.Primes} {G : Type} [Group G]

variable {X : Type} [MulAction G X]
  (S Q : Finset Nat.Primes) (α : GQ →* G)
  (E : IntermediateField ℚ ℂ)

/-- α names the common finite quotient of the Galois group. -/
structure Cover : Prop where
  surj : Surjective α
  lc : IsLocallyConstant α
  unram (q) : q ∉ S → ∀ g ∈ inertia q, α (loc q g) = 1

/-- X is pointed so the stabilizer cuts out E. -/
structure Atlas (b : X) : Prop where
  reach (x) : ∃ g, α g • b = x
  stabilizer (g) : α g • b = b ↔ g ∈ GK E

variable {S Q α E} {b : X}

namespace Atlas

variable (p) (A : Atlas α E b)
include A

lemma h0_orbit {H P : Type} [Group H] [Finite P] (i : H →* G) (l : GQ → P)
    (hl : Surjective l)
    (orbit : ∀ g h, l g = l h ↔ ∃ t, i t • α g • b = α h • b) :
    h0 i (perm (ZMod p) G X) = Nat.card P := by
  let := Fintype.ofFinite P
  choose s hs using hl
  choose r hr using A.reach
  let e : fixed i (perm (ZMod p) G X) →ₗ[ZMod p] (P → ZMod p) :=
    { toFun := fun f y => f.val (α (s y) • b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [Nat.card_eq_fintype_card, ← Module.finrank_fintype_fun_eq_card (ZMod p)]
  refine (LinearEquiv.ofBijective e ⟨(injective_iff_map_eq_zero e).mpr ?_, ?_⟩).finrank_eq
  · intro f hf
    refine Subtype.ext (funext fun x => ?_)
    obtain ⟨g, rfl⟩ := A.reach x
    obtain ⟨t, ht⟩ := (orbit _ _).mp (hs (l g))
    calc
      _ = f.val ((i t)⁻¹ • α g • b) := (congrFun (f.prop t) _).symm
      _ = 0 := by rw [← ht, inv_smul_smul]; exact congrFun hf (l g)
  · intro y
    refine ⟨⟨fun x => y (l (r x)), ?_⟩, funext fun z =>
      congrArg y (((orbit ..).mpr ⟨1, by rw [hr, map_one, one_smul]⟩).trans (hs z))⟩
    exact fun t => funext fun x => congrArg y
      ((orbit ..).mpr ⟨t, by rw [hr, hr, smul_inv_smul]⟩)

lemma h0_global :
    h0 (MonoidHom.id _) (perm (ZMod p) G X) = 1 := by
  refine (A.h0_orbit p _ (fun _ => ()) (fun _ => ⟨1, rfl⟩) ?_).trans Nat.card_unique
  exact fun g h => ⟨fun _ => ⟨α h * (α g)⁻¹, by simp [mul_smul]⟩, fun _ => rfl⟩

variable [NumberField E]

lemma eq_iff (g h : GQ) :
    α g • b = α h • b ↔ ∀ x, g (inclQbar E x) = h (inclQbar E x) := by
  rw [← inv_smul_eq_iff, ← mul_smul, ← map_inv, ← map_mul,
    A.stabilizer, mem_GK_iff_incl]
  exact forall_congr' fun x => h.symm_apply_eq

lemma h0_local (q : Nat.Primes) :
    h0 (α.comp (loc q)) (perm (ZMod p) G X) = Nat.card (PPlace E q) := by
  refine A.h0_orbit p _ (fun g => pPlace E ((embed q).comp g.toRingHom)) ?_ ?_
  · exact (pPlace_surjective E _).comp (exists_gq_comp (embed q))
  · intro g h
    rw [pPlace_eq_iff, samePlace_iff_orbit_emb]
    refine exists_congr fun t => ?_
    rw [MonoidHom.comp_apply, ← mul_smul, ← map_mul, A.eq_iff]
    refine forall_congr' fun x => ?_
    change t (embed q (g (inclQbar E x))) = _ ↔ _
    rw [← resQ_apply]
    exact (embed q).injective.eq_iff

open NumberField

lemma h0_arch :
    h0 (cycIncl (α conjQ)) (perm (ZMod p) G X) = Nat.card (InfinitePlace E) := by
  refine A.h0_orbit p _ (fun g => InfinitePlace.mk (archEmb E g)) ?_ ?_
  · exact (surjective_iff_hasRightInverse.mpr ⟨_, InfinitePlace.mk_embedding⟩).comp
      (archEmb_surjective E)
  · intro g h
    have e (g : GQ) : archEmb E g = archEmb E h ↔ α g • b = α h • b := by
      rw [RingHom.ext_iff, A.eq_iff]
      exact forall_congr' fun x => Subtype.ext_iff.symm
    rw [InfinitePlace.mk_eq_iff,
      show ComplexEmbedding.conjugate (archEmb E g) = archEmb E (conjQ * g) from
        RingHom.ext (fun _ => (coe_conjQ _).symm),
      e, e, map_mul, mul_smul]
    constructor
    · rintro (h|h)
      · exact ⟨1, by simpa⟩
      · exact ⟨⟨_, Subgroup.mem_zpowers _⟩, h⟩
    · rintro ⟨⟨_, n, rfl⟩, e⟩
      change α conjQ ^ n • α g • b = _ at e
      have his : α conjQ ^ (2 : ℤ) = 1 := by rw [zpow_two, ← map_mul, conjQ_mul_self, map_one]
      rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [← two_mul, zpow_mul, his, one_zpow, one_smul] at e
        exact .inl e
      · rw [zpow_add, zpow_mul, his, one_zpow, zpow_one, one_mul] at e
        exact .inr e

end Atlas

lemma frob_induction {q : Nat.Primes} {P : GQp q → Prop} (hc : IsClosed (Set.ofPred P))
    (hi : ∀ g ∈ inertia q, P g) (hf : P (Frob q)) (hm : ∀ g h, P g → P h → P (g * h))
    (x) : P x := by
  rw [← inv_inv x]
  exact closure_minimal (by
      rintro _ ⟨n, i, hi', rfl⟩
      change P (_ * _)⁻¹
      rw [mul_inv_rev, inv_pow, inv_inv]
      refine hm _ _ (hi _ (inv_mem hi')) ?_
      induction n with
      | zero => rw [pow_zero]; exact hi 1 (one_mem _)
      | succ n ih => rw [pow_succ]; exact hm _ _ ih hf)
    (hc.preimage continuous_inv) (unram_factor_dense (isGeoFrob_Frob q) x⁻¹)

lemma Cover.h0_frob (C : Cover S α) {q : Nat.Primes} (hq : q ∉ S)
    {U : Type} [AddCommGroup U] [Module (ZMod p) U] (μ : Representation (ZMod p) G U) :
    h0 (cycIncl (α (FrobQ q))) μ = h0 (α.comp (loc q)) μ := by
  unfold h0
  apply congrArg (fun M : Submodule (ZMod p) U => finrank (ZMod p) M)
  ext x
  rw [fixed_cyc]
  refine ⟨fun hf => frob_induction ?_ ?_ hf ?_, fun h => h _⟩
  · exact isOpen_compl_iff.mp ((C.lc {g | μ g x ≠ x}).preimage continuous_loc)
  · intro g hg
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, C.unram q hq g hg, map_one]; rfl
  · intro _ _ hg hh
    rw [map_mul, Module.End.mul_apply, hh, hg]

def Coc (α : GQ →* G) (z : GQ → X → ZMod p) : Prop :=
  letI := MulAction.compHom X α
  FunctionCocycle z

variable {z : GQ → X → ZMod p}

lemma Coc.mul (hz : Coc α z) (g h x) : z (g*h) x = z g x + z h (α g⁻¹ • x) :=
  hz g h x

lemma IsFramed.toCoc {w} (h : IsFramed S Q α (perm (ZMod p) G X) w) :
    Coc α w.1 := by
  intro g g' x
  change _ = _ + w.1 g' (α g⁻¹ • x)
  rw [h.coc, map_inv]; rfl

lemma Coc.shift (hz : Coc α z) (x : X) (σ g : GQ)
    (hg : α g • α σ • x = α σ • x) :
    z (σ⁻¹ * g * σ) x = z g (α σ • x) := by
  let := MulAction.compHom X α
  simpa only [inv_inv, inv_smul_smul] using!
    (show FunctionCocycle z from hz).eval_conj (σ • x) g σ⁻¹ hg

namespace Atlas

variable (A : Atlas α E b)
include A

lemma coc_mul (hz : Coc α z) (g : GK E) (h : GQ) :
    z (g.val * h) b = z g b + z h b := by
  rw [hz.mul, (A.stabilizer _).mpr (inv_mem g.prop)]

lemma pull_mem (σ g : GQ) :
    σ⁻¹ * g * σ ∈ GK E ↔ α g • α σ • b = α σ • b := by
  rw [← A.stabilizer, map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_eq_iff]

lemma local_stab (hz : Coc α z) (q : Nat.Primes) (g : GQp q) :
    (∀ ι : qbar →+* Qpbar q, resQ ι g ∈ GK E → z (resQ ι g) b = 0) ↔
    (∀ x, α (loc q g) • x = x → z (loc q g) x = 0) := by
  have hs : Surjective (fun σ : GQ => (embed q).comp σ.toRingHom) := exists_gq_comp _
  rw [hs.forall, (show Surjective (fun σ => α σ • b) from A.reach).forall]
  refine forall_congr' fun σ => ?_
  rw [resQ_pre, A.pull_mem]
  exact imp_congr_right (fun h => by rw [hz.shift b σ _ h]; rfl)

lemma eval_char {w} (h : IsFramed S Q α (perm (ZMod p) G X) w) :
    CharGoal p S Q E (fun g => w.1 g b) := by
  have hs (s : S) (g : GQp s.val) :
      ∀ ι : qbar →+* Qpbar s.val, resQ ι g ∈ GK E → w.1 (resQ ι g) b = 0 := by
    rw [A.local_stab h.toCoc]
    intro x hx
    rw [h.frame s g, Pi.sub_apply, perm_apply, inv_smul_eq_iff.mpr hx.symm, sub_self]
  refine ⟨(continuous_apply b).comp (h.lc.continuous.comp continuous_subtype_val),
    fun g g' => A.coc_mul h.toCoc g g', ?_, ?_⟩
  · rintro q hq ι _ ⟨g, rfl⟩
    exact hs ⟨q, hq⟩ g ι g.prop
  · rintro q hq ι _ ⟨g, hg, rfl⟩
    by_cases hq' : q ∈ S
    · exact hs ⟨q, hq'⟩ g ι g.prop
    · exact (A.local_stab h.toCoc q g).mpr (fun x _ => by rw [h.away q hq' hq g hg]; rfl)
        ι g.prop

variable (p S Q) in
def evaluation :
    F S Q α (perm (ZMod p) G X) →ₗ[ZMod p] Ch p S Q E where
  toFun w := ⟨_, A.eval_char (mem_F.mp w.prop)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma induce (χ : Ch p S Q E) :
    ∃ z, Coc α z ∧ ∀ g : GK E, z g b = χ.val g := by
  classical
  let := MulAction.compHom X α
  have ht (x : X) : ∃ t : GQ, t • x = b ∧ (x = b → t = 1) := by
    by_cases he : x = b
    · exact ⟨1, by simpa, fun _ => rfl⟩
    obtain ⟨g, rfl⟩ := A.reach x
    exact ⟨g⁻¹, inv_smul_smul g b, fun h => (he h).elim⟩
  choose t ht he using ht
  let f := Function.extend (GK E).subtype χ.val 0
  have fe (g : GK E) : f g.val = χ.val g :=
    (GK E).subtype_injective.extend_apply _ _ _
  obtain ⟨z, hz, hz'⟩ := FunctionCocycle.exists_induce
    (fun _ => b) (fun _ _ => rfl) t ht (fun _ => f) (fun _ g h hg hh => by
      let g' : GK E := ⟨g, (A.stabilizer g).mp hg⟩
      let h' : GK E := ⟨h, (A.stabilizer h).mp hh⟩
      change f (g' * h').val = f g'.val + f h'.val
      rw [fe, fe, fe, (mem_Ch.mp χ.prop).add])
  exact ⟨z, hz, fun g => by
    rw [hz' b g ((A.stabilizer _).mpr g.prop), he b rfl, one_mul, inv_one, mul_one, fe]⟩

lemma lc [NumberField E] [Finite X] (hz : Coc α z)
    (hc : Continuous (fun g : GK E => z g b)) : IsLocallyConstant z := by
  have hb : Continuous (fun g => z g b) := by
    rw [← IsLocallyConstant.iff_continuous, IsLocallyConstant.iff_exists_open]
    intro g
    let U := {a : GK E | z a b = 0}
    refine ⟨(· * g⁻¹) ⁻¹' (Subtype.val '' U),
      ((isOpen_GK E).isOpenMap_subtype_val U (hc.isOpen_preimage _ (isOpen_discrete {0}))).preimage
        (continuous_id'.mul continuous_const), ?_, ?_⟩
    · have : (1 : GK E) ∈ U := by
        change z 1 b = 0
        simpa using (A.coc_mul hz 1 1).symm
      exact ⟨1, this, (mul_inv_cancel g).symm⟩
    · rintro x ⟨a, ha, he⟩
      rw [← eq_mul_inv_iff_mul_eq.mp he, A.coc_mul hz, (show z a b = 0 from ha), zero_add]
  rw [IsLocallyConstant.iff_continuous, continuous_pi_iff]
  intro x
  obtain ⟨g, rfl⟩ := A.reach x
  exact ((hb.comp (continuous_const.mul continuous_id')).sub continuous_const).congr
    (fun h => show z (g⁻¹ * h) b - z g⁻¹ b = _ from by rw [hz.mul, inv_inv, add_sub_cancel_left])

lemma evaluation_surjective [Finite X] [NumberField E] (C : Cover S α) :
    Surjective (A.evaluation p S Q) := by
  intro χ
  obtain ⟨z, hz, he⟩ := A.induce χ
  have h : CharGoal p S Q E (fun g => z g b) :=
    funext he ▸ (mem_Ch.mp χ.prop)
  have hs (s : S) : ∃ y, ∀ g,
      z (loc s.val g) = perm (ZMod p) G X (α (loc s.val g)) y - y := by
    let := MulAction.compHom X (α.comp (loc s.val))
    have hc : FunctionCocycle (z ∘ loc s.val) := by
      intro g g' x
      rw [comp_apply, map_mul, hz.mul, ← map_inv]
      rfl
    obtain ⟨y, hy⟩ := hc.exists_coboundary (fun x g hx =>
      (A.local_stab hz s.val g).mp
        (fun ι hg => h.split _ s.prop ι _ ⟨⟨g, hg⟩, rfl⟩) x hx)
    exact ⟨y, fun g => funext fun x => by
      rw [Pi.sub_apply, perm_apply, ← map_inv, ← map_inv]
      exact hy g x⟩
  choose y hy using hs
  refine ⟨⟨(z, y), mem_F.mpr ⟨A.lc hz h.continuous, ?_, ?_, hy⟩⟩, Subtype.ext (funext he)⟩
  · intro g g'
    funext x
    dsimp only
    rw [hz.mul, map_inv]; rfl
  · intro q hq hq' g hg
    exact funext fun x => (A.local_stab hz q g).mp
      (fun ι h' => h.unram q hq' ι _ ⟨⟨g, h'⟩, hg, rfl⟩) x
      (by rw [C.unram q hq g hg, one_smul])

lemma is_inner (hz : Coc α z) (he : ∀ g : GK E, z g b = 0) :
    ∃ y, ∀ g, z g = perm (ZMod p) G X (α g) y - y := by
  let := MulAction.compHom X α
  obtain ⟨y, hy⟩ := (show FunctionCocycle z from hz).exists_coboundary (by
    intro x g hx
    obtain ⟨σ, rfl⟩ := A.reach x
    rw [← hz.shift b σ g hx]
    exact he ⟨_, (A.pull_mem _ _).mpr hx⟩)
  exact ⟨y, fun g => funext fun x => by
    rw [Pi.sub_apply, perm_apply, ← map_inv]; exact hy g x⟩

end Atlas

section Gauge
variable {U : Type} [AddCommGroup U] [Module (ZMod p) U]
  (S Q α) (μ : Representation (ZMod p) G U)

abbrev Source := U × (∀ s : S, fixed (α.comp (loc s.val)) μ)

def constant : fixed (MonoidHom.id _) μ →ₗ[ZMod p] Source S α μ where
  toFun x := (x.val, fun _ => ⟨x.val, fun _ => x.prop _⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {S α} (C : Cover S α)
include C

def gauge : Source S α μ →ₗ[ZMod p] F S Q α μ where
  toFun y := ⟨(fun g => μ (α g) y.1 - y.1, fun s => y.1 - (y.2 s).val), mem_F.mpr (by
    refine ⟨C.lc.comp (fun g => μ g y.1 - y.1), ?_, ?_, ?_⟩
    · intro g h; simp
    · intro q hq _ g hg; simp [C.unram q hq g hg]
    · intro s g
      have hy : μ (α (loc s.val g)) (y.2 s).val = (y.2 s).val := (y.2 s).prop g
      dsimp only
      rw [map_sub, hy, sub_sub_sub_cancel_right])⟩
  map_add' _ _ := Subtype.ext (Prod.ext
    (funext fun _ => by simp [add_sub_add_comm])
    (funext fun _ => add_sub_add_comm ..))
  map_smul' _ _ := Subtype.ext (Prod.ext
    (funext fun _ => by simp [smul_sub])
    (funext fun _ => (smul_sub ..).symm))

lemma constant_exact : Exact (constant S α μ) (gauge Q μ C) := by
  intro y
  constructor
  · intro h
    refine ⟨⟨y.1, ?_⟩, Prod.ext rfl (funext fun s => Subtype.ext
      (sub_eq_zero.mp (congrArg (fun z => z.val.2 s) h)))⟩
    intro g
    obtain ⟨g, rfl⟩ := C.surj g
    exact sub_eq_zero.mp (congrArg (fun z => z.val.1 g) h)
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (Prod.ext (funext fun g => sub_eq_zero.mpr (x.prop (α g)))
      (funext fun _ => sub_self _))

variable {μ Q} in
lemma mem_gauge (w : F S Q α μ) :
    w ∈ Set.range (gauge Q μ C) ↔ ∃ y, ∀ g, w.val.1 g = μ (α g) y - y := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.1, fun _ => rfl⟩
  · rintro ⟨y, hy⟩
    refine ⟨(y, fun s => ⟨y - w.val.2 s, ?_⟩), Subtype.ext
      (Prod.ext (funext hy).symm (funext fun s => sub_sub_cancel ..))⟩
    intro g
    rw [map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp
      ((hy _).symm.trans ((mem_F.mp w.prop).frame s g))

end Gauge

lemma gauge_exact (C : Cover S α) (A : Atlas α E b) :
    Exact (gauge Q (perm (ZMod p) G X) C) (A.evaluation p S Q) := by
  intro w
  rw [mem_gauge]
  constructor
  · intro h
    exact A.is_inner (mem_F.mp w.prop).toCoc (congrFun (congrArg Subtype.val h))
  · rintro ⟨y, hy⟩
    refine Subtype.ext (funext fun g => show w.val.1 g b = 0 from ?_)
    rw [hy, Pi.sub_apply, perm_apply, inv_smul_eq_iff.mpr ((A.stabilizer _).mpr g.prop).symm, sub_self]

variable [NumberField E] [Finite X]

lemma finite_F_perm (C : Cover S α) (A : Atlas α E b)
    [Finite (Ch p S Q E)] :
    Finite (F S Q α (perm (ZMod p) G X)) := by
  have := Module.Finite.of_exact (gauge_exact (p := p) (Q := Q) C A) (A.evaluation_surjective C)
  exact Module.finite_of_finite (ZMod p)

lemma dimF_perm (C : Cover S α) (A : Atlas α E b) [Finite (Ch p S Q E)] :
    dimF S Q α (perm (ZMod p) G X) + 1 =
      finrank (ZMod p) (X → ZMod p) + nP E S + finrank (ZMod p) (Ch p S Q E) := by
  have := finite_F_perm (p := p) (Q := Q) C A
  have eq := range_add_range _ _ (constant_exact Q (perm (ZMod p) G X) C)
  rw [LinearMap.finrank_range_of_inj (by
    intro x y h; exact Subtype.ext (congrArg Prod.fst h))] at eq
  simp_rw [Source, Module.finrank_prod, Module.finrank_pi_fintype, ← h0.eq_def,
    A.h0_global, A.h0_local] at eq
  rw [dimF, range_add_range _ _ (gauge_exact C A),
    LinearMap.range_eq_top.mpr (A.evaluation_surjective C), finrank_top,
    nP, ← Finset.sum_attach, Finset.attach_eq_univ, eq]
  omega

open CFT

lemma Window.permutation [Reciprocity] [Existence]
    (W : Window p E) (h : W.Optimal) (C : Cover W.S α) (A : Atlas α E b) :
    Finite (F W.S W.Q α (perm (ZMod p) G X)) ∧
    score p W.S W.Q α (perm (ZMod p) G X) = 0 := by
  have := W.finite_ch
  refine ⟨finite_F_perm C A, ?_⟩
  have sum :
      (∑ q ∈ W.Q, (h0 (cycIncl (α (FrobQ q))) (perm (ZMod p) G X) : ℤ)) =
        (nP E W.Q : ℤ) := by
    rw [nP, Nat.cast_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [C.h0_frob (fun hs => W.notT hq (W.sub hs)), A.h0_local]
  simp only [score, sum, A.h0_arch, A.h0_global]
  have hd := dimF_perm (p := p) (Q := W.Q) C A
  have hb := h.balance (finrank (ZMod p) (Ch p W.S W.Q E)) (by
    rw [← W.card_ch, Module.natCard_eq_pow_finrank (K := ZMod p),
      Nat.card_eq_fintype_card, ZMod.card])
  unfold delta at hb
  split <;> (split at hb <;> omega)

end OAI.NumberTheory.Transcendence.Modularity.Def.Selmer
