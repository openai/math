module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.Inflation
public import OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate.Shapiro

/-!
# Finite and discrete G-modules
-/

@[expose] public noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate

open Topology

-- API in topological groups; we routinely include these hypotheses.

section Torsion

def Killed (n : ℕ) (M : Type*) [AddCommGroup M] : Prop := ∀ x : M, n • x = 0

def Primary (p : ℕ) (M : Type*) [AddCommGroup M] : Prop := ∃ k : ℕ, Killed (p^k) M

variable {n p : ℕ} {M N : Type*} [AddCommGroup M] [AddCommGroup N]

namespace Killed
variable (h : Killed n M)
include h

lemma mono {m : ℕ} (d : n ∣ m) : Killed m M := by
  obtain ⟨k,rfl⟩ := d
  intro x; rw [mul_smul, h]

lemma sub (S : AddSubgroup M) : Killed n S := fun _ => Subtype.ext (h _)

lemma image {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    {f : F} (hf : Surjective f) : Killed n N := by
  rintro x; obtain ⟨y,rfl⟩ := hf x; rw [← map_nsmul, h, map_zero]

lemma quotient (S : AddSubgroup M) : Killed n (M ⧸ S) :=
  h.image (QuotientAddGroup.mk'_surjective _)

lemma power (X : Type*) : Killed n (X → M) := fun _ => funext fun _ => h _

lemma primary : Primary n M := ⟨1, by simpa⟩

lemma invert {m : ℕ} (d : n.Coprime m) :
    ∃ i : ℤ, ∀ x : M, i • m • x = x := by
  refine ⟨n.gcdB m, fun x => ?_⟩
  have e := congrArg (fun i : ℤ => i • x) (Nat.gcd_eq_gcd_ab n m)
  rwa [d.gcd_eq_one, Int.ofNat_one, one_smul, add_smul, mul_comm, mul_smul, natCast_zsmul,
    h, smul_zero, zero_add, mul_comm, mul_smul, natCast_zsmul, eq_comm] at e

omit h in
lemma zmod (n : ℕ) : Killed n (ZMod n) := fun x => by simp [nsmul_eq_mul]

end Killed

namespace Primary
variable (h : Primary p M)
include h

lemma sub (S : AddSubgroup M) : Primary p S :=
  h.imp fun _ h => h.sub _

lemma quotient (S : AddSubgroup M) : Primary p (M ⧸ S) :=
  h.imp fun _ h => h.quotient _

lemma power (X : Type*) : Primary p (X → M) := h.imp fun _ h => h.power _

lemma invert {m : ℕ} (d : p.Coprime m) :
    ∃ i : ℤ, ∀ x : M, i • m • x = x := h.choose_spec.invert (d.pow_left _)

end Primary
end Torsion

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H]
    {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] [IsTopologicalAddGroup P]
    {ρ : Action G M} {σ : Action G N} {τ : Action G P}
    {n p : ℕ} {X Y : Type}

scoped instance [DiscreteTopology M] (S : AddSubgroup M) : DiscreteTopology (M ⧸ S) :=
  QuotientAddGroup.discreteTopology (isOpen_discrete _)

namespace Action
variable (ρ) {S : AddSubgroup M}

def quotient (h : ρ.Stable S) : Action G (M ⧸ S) where
  act g := QuotientAddGroup.map _ _ (ρ g) (h g)
  one x := QuotientAddGroup.induction_on x fun y => congrArg _ (ρ.one y)
  mul g g' x := QuotientAddGroup.induction_on x fun y => congrArg _ (ρ.mul g g' y)
  cont := by
    apply (IsOpenQuotientMap.id.prodMap
      QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap.continuous_iff.mpr
    exact (QuotientAddGroup.continuous_mk (N := S)).comp ρ.cont

def proj (h : ρ.Stable S) : Arrow ρ (ρ.quotient h) :=
  ⟨QuotientAddGroup.mk' S, QuotientAddGroup.continuous_mk, fun _ _ => rfl⟩

omit [IsTopologicalGroup G] in
lemma sub_short [DiscreteTopology M] (h : ρ.Stable S) :
    Short (ρ.subtype h) (ρ.proj h) :=
  .mk_discrete Subtype.val_injective
    (fun x => (QuotientAddGroup.eq_zero_iff x).trans
      ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.2⟩)
    (QuotientAddGroup.mk'_surjective _)

instance [Module (ZMod n) M] : ρ.Linear (ZMod n) :=
  ⟨fun _ => ZMod.map_smul _⟩

end Action

namespace Arrow
variable (f : Arrow ρ σ)

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
lemma stable_ker : ρ.Stable f.ker := by
  rintro g x (h : f x = 0)
  change f (ρ g x) = 0
  rw [f.act, h, map_zero]

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
lemma stable_range : σ.Stable f.range := by
  rintro g _ ⟨x,rfl⟩
  exact ⟨_, f.act ..⟩

abbrev image := σ.sub f.stable_range

def onto : Arrow ρ f.image :=
  ⟨f.toAddMonoidHom.rangeRestrict, f.continuous.subtype_mk _, fun _ _ => Subtype.ext (f.act ..)⟩

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
lemma onto_surj : Surjective f.onto := by
  rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
lemma ker_short [DiscreteTopology M] [DiscreteTopology N] (hf : Surjective f) :
    Short (ρ.subtype f.stable_ker) f :=
  .mk_discrete Subtype.val_injective
    (fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨x,rfl⟩; exact x.2⟩) hf

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
lemma range_short [DiscreteTopology M] [DiscreteTopology N] (hf : Injective f) :
    Short f (σ.proj f.stable_range) :=
  .mk_discrete hf (fun _ => QuotientAddGroup.eq_zero_iff _)
    (QuotientAddGroup.mk'_surjective _)

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
lemma ker_le_inj (hf : Injective f) : σ.ker ≤ ρ.ker :=
  fun g h => (ρ.mem_ker _).mpr fun x => hf ((f.act g x).trans ((σ.mem_ker _).mp h _))

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
lemma ker_le_surj (hf : Surjective f) : ρ.ker ≤ σ.ker := by
  intro g h
  apply (σ.mem_ker _).mpr
  rintro y; obtain ⟨x,rfl⟩ := hf y
  rw [← f.act, (ρ.mem_ker _).mp h]

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
lemma quotient_card_lt [Nontrivial M] [Finite N] (hf : Injective f) :
    Nat.card (N ⧸ f.range) < Nat.card N := by
  by_contra! h
  have hs := QuotientAddGroup.mk'_surjective f.range
  have hi := ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨hs, h.antisymm (Nat.card_le_card_of_surjective _ hs)⟩).injective
  obtain ⟨x,hx⟩ := exists_ne (0 : M)
  exact hx (hf (hi (by rw [map_zero,map_zero]; exact
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩)))

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
lemma image_nontrivial {x : M} (hx : f x ≠ 0) : Nontrivial f.range :=
  ⟨f.onto x,0, fun h => hx (congrArg Subtype.val h)⟩

end Arrow

omit [IsTopologicalGroup G] in
@[elab_as_elim] lemma finite_induction
    {P : ∀ {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [Finite M],
      Action G M → Prop}
    {M : Type} [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [Finite M] (ρ : Action G M)
    (step : ∀ {M} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [Finite M]
      (σ : Action G M),
      (∀ {N} [AddCommGroup N] [TopologicalSpace N] [DiscreteTopology N] [Finite N]
        (τ : Action G N), Nat.card N < Nat.card M → P τ) → P σ) :
    P ρ := by
  apply step
  intros; exact finite_induction _ step
termination_by Nat.card M

namespace GSet
variable (s : GSet G X)

def map (f : Arrow ρ σ) : Arrow (s.perm ρ) (s.perm σ) where
  toFun x i := f (x i)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp
  cont := continuous_pi fun _ => f.continuous.comp (continuous_apply _)
  comm := by intros; ext; simp [f.act]

omit [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
@[simp] lemma map_apply (f : Arrow ρ σ) (x : X → M) (i : X) :
    s.map f x i = f (x i) := rfl

omit [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] [IsTopologicalAddGroup P] in
lemma short [Finite X] [DiscreteTopology M] [DiscreteTopology N] [DiscreteTopology P]
    {f : Arrow ρ σ} {g : Arrow σ τ} (h : Short f g) :
    Short (s.map f) (s.map g) := by
  apply Short.mk_discrete
  · intro x y e
    ext i
    exact h.inj (congrFun e i)
  · intro y
    constructor
    · intro e
      choose x hx using fun i => (h.ex _).mp (show g (y i) = 0 from congrFun e i)
      exact ⟨x,funext hx⟩
    · rintro ⟨x,rfl⟩; exact funext fun i => (h.ex _).mpr ⟨x i, rfl⟩
  · intro y; choose x hx using fun i => h.surj (y i)
    exact ⟨x,funext hx⟩

lemma total_map [Fintype X] (f : Arrow ρ σ) :
    (s.total σ).comp (s.map f) = f.comp (s.total ρ) := by
  ext x; exact (map_sum f x _).symm

lemma total_split [Fintype X] (h : Primary p M) (cop : p.Coprime (Nat.card X)) :
    ∃ t : Arrow ρ (s.perm ρ), (s.total ρ).comp t = Arrow.id ρ := by
  obtain ⟨i,hi⟩ := h.invert cop
  refine ⟨i • s.diag ρ, ?_⟩
  apply DFunLike.ext; intro x
  rw [Arrow.comp_apply, Arrow.zsmul_apply, map_zsmul]
  change i • (∑ _ : X, x) = x
  simpa [Nat.card_eq_fintype_card] using hi x

def triv (G X : Type) [Group G] [TopologicalSpace G] : GSet G X where
  act := 1
  stable _ _ := .of_forall fun _ => rfl

omit [IsTopologicalGroup G] in
@[simp] lemma triv_apply (g : G) (x : X) : triv G X g x = x := rfl

end GSet

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
lemma Arrow.sum_apply (f : X → Arrow ρ σ) (s : Finset X) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on <;> simp_all

namespace Action
variable (ρ)

abbrev power (X : Type) := (GSet.triv G X).perm ρ

def eval (i : X) : Arrow (ρ.power X) ρ where
  toFun x := x i
  map_zero' := rfl
  map_add' _ _ := rfl
  cont := continuous_apply _
  comm _ _ := rfl

omit [IsTopologicalAddGroup M] in
@[simp] lemma eval_apply (i : X) (x : X → M) : ρ.eval i x = x i := rfl

section
variable [DecidableEq X]

def single (i : X) : Arrow ρ (ρ.power X) where
  toFun x j := if j = i then x else 0
  map_zero' := by ext; simp
  map_add' := by intros; ext; split <;> simp_all
  cont := continuous_pi fun j => by cases eq_or_ne j i <;> simp [*] <;> fun_prop
  comm := by intros; ext; simp [power]; split <;> simp_all

omit [IsTopologicalAddGroup M] in
@[simp] lemma single_apply (i : X) (x : M) (j : X) :
    ρ.single i x j = if j = i then x else 0 := rfl

omit [IsTopologicalAddGroup M] in
lemma eval_single (i j : X) :
    (ρ.eval i).comp (ρ.single j) = if i = j then Arrow.id ρ else 0 := by
  split <;> apply DFunLike.ext <;> simp [*]

lemma sum_eval [Fintype X] :
    (∑ i : X, (ρ.single i).comp (ρ.eval i)) = Arrow.id _ := by
  apply DFunLike.ext
  intro x; ext
  simp [Arrow.sum_apply, Finset.sum_apply]

end

variable {ρ}

omit [IsTopologicalAddGroup M] in
lemma generated [Finite N]
    (gen : ∀ y : N, ∃ f : Arrow ρ σ, y ∈ Set.range f) :
    ∃ f : Arrow (ρ.power N) σ, Surjective f := by
  classical
  let := Fintype.ofFinite N
  choose f x hx using gen
  refine ⟨∑ y, (f y).comp (ρ.eval y), fun y => ⟨ρ.single y (x y), ?_⟩⟩
  simp [Arrow.sum_apply, apply_ite, hx]

end Action

/-- A (typically finite) discrete quotient of G. -/
structure Factor (G Δ : Type) [Group G] [TopologicalSpace G] [Group Δ] where
  π : G →* Δ
  surj : Surjective π
  stable : ∀ g, ∀ᶠ h in 𝓝 g, π h = π g

variable {Δ : Type} [Group Δ]

namespace Factor
variable (q : Factor G Δ)

def mkQuot (U : Subgroup G) [U.Normal] (h : IsOpen (U : Set G)) :
    Factor G (G ⧸ U) where
  π := QuotientGroup.mk' U
  surj := QuotientGroup.mk'_surjective _
  stable g := by
    have := QuotientGroup.discreteTopology h
    exact (QuotientGroup.continuous_mk (N := U)).continuousAt.eventually
      (show ∀ᶠ y in 𝓝 (g : G ⧸ U), y = ↑g from (isOpen_discrete {_}).mem_nhds rfl)

abbrev Has (ρ : Action G M) := q.π.ker ≤ ρ.ker

def lift (d : Δ) := invFun q.π d

omit [IsTopologicalGroup G] in
@[simp] lemma π_lift (d : Δ) : q.π (q.lift d) = d := invFun_eq (q.surj d)

def reg : GSet G Δ where
  act := MulAction.toPermHom Δ Δ |>.comp q.π
  stable g x := (q.stable g).mono fun _ e => congrArg (· * x) e

omit [IsTopologicalGroup G] in
@[simp] lemma reg_apply (g : G) (d : Δ) : q.reg g d = q.π g * d := rfl

omit [IsTopologicalGroup G] in
lemma reg_trans : Surjective (fun g => q.reg g 1) := by simpa using q.surj

def coset (U : Subgroup Δ) : GSet G (Δ ⧸ U) where
  act := (MulAction.toPermHom Δ _).comp q.π
  stable g x := (q.stable g).mono fun _ e => congrArg (· • x) e

omit [IsTopologicalGroup G] in
@[simp] lemma coset_apply (U : Subgroup Δ) (g : G) (x : Δ ⧸ U) :
    q.coset U g x = q.π g • x := rfl

omit [IsTopologicalGroup G] in
lemma coset_trans (U : Subgroup Δ) :
    Surjective (fun g => q.coset U g (↑(1 : Δ))) := by
  rintro ⟨x⟩
  exact ⟨q.lift x, by simp; rfl⟩

omit [IsTopologicalGroup G] in
lemma coset_fix (U : Subgroup Δ) (g : G) :
    q.coset U g ↑(1 : Δ) = ↑(1 : Δ) ↔ q.π g ∈ U := by
  simp [QuotientGroup.eq]

def quotient (U : Subgroup Δ) [U.Normal] : Factor G (Δ ⧸ U) where
  π := (QuotientGroup.mk' U).comp q.π
  surj := (QuotientGroup.mk'_surjective U).comp q.surj
  stable g := (q.stable g).mono fun _ e => congrArg (QuotientGroup.mk' U) e

namespace Has
variable {q}

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
lemma sub (h : q.Has ρ) {S : AddSubgroup M} (hs : ρ.Stable S) :
    q.Has (ρ.sub hs) := h.trans ((ρ.subtype hs).ker_le_inj Subtype.val_injective)

omit [IsTopologicalGroup G] in
lemma quotient (h : q.Has ρ) {S : AddSubgroup M} (hs : ρ.Stable S) :
    q.Has (ρ.quotient hs) :=
  h.trans ((ρ.proj hs).ker_le_surj (QuotientAddGroup.mk'_surjective _))

omit [IsTopologicalAddGroup M] in
lemma perm (h : q.Has ρ) (s : GSet G X)
    (hs : ∀ g, q.π g = 1 → ∀ x, s g x = x) : q.Has (s.perm ρ) := by
  intro g hg
  apply (Action.mem_ker ..).mpr
  intro y
  ext x
  rw [s.perm_apply, hs g⁻¹ (q.π.ker.inv_mem hg)]
  exact (ρ.mem_ker _).mp (h hg) _

omit [IsTopologicalAddGroup M] in
lemma power (h : q.Has ρ) (X : Type) : q.Has (ρ.power X) :=
  h.perm _ fun _ _ _ => rfl

omit [IsTopologicalAddGroup M] in
lemma reg (h : q.Has ρ) : q.Has (q.reg.perm ρ) :=
  h.perm _ (by intros; simp_all)

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
lemma eq (h : q.Has ρ) {a b : G} (e : q.π a = q.π b) (x : M) :
    ρ a x = ρ b x := by
  have : b⁻¹ * a ∈ q.π.ker := by simp [e]
  have e' := (ρ.mem_ker _).mp (h this) x
  rw [ρ.mul] at e'
  rw [← ρ.apply_inv b (ρ a x), e']

variable (h : q.Has ρ) (k : q.Has σ)
    [DiscreteTopology M] [Fintype Δ]

include h k in
def generate (f : M →+ N) : Arrow (q.reg.perm ρ) σ where
  toFun x := ∑ d, σ (q.lift d) (f (ρ (q.lift d)⁻¹ (x d)))
  map_zero' := by simp
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  cont := continuous_of_discreteTopology
  comm g x := by
    rw [map_sum]
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft (q.π g))
    intro d
    simp only [Equiv.coe_mulLeft, GSet.perm_apply, reg_apply, map_inv, inv_mul_cancel_left]
    have e : q.π (g * q.lift d) = q.π (q.lift (q.π g * d)) := by simp
    have e' : q.π ((q.lift (q.π g * d))⁻¹ * g) = q.π (q.lift d)⁻¹ := by simp
    rw [← σ.mul, k.eq e, ← ρ.mul, h.eq e']

omit [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] in
lemma generate_mem (f : M →+ N) (x : M) : f x ∈ Set.range (h.generate k f) := by
  classical
  refine ⟨fun d => if d = 1 then x else 0, ?_⟩
  change (∑ d : Δ, σ (q.lift d) (f (ρ (q.lift d)⁻¹ (if d = 1 then x else 0)))) = _
  rw [Finset.sum_eq_single 1 (by intros; simp_all) (by simp)]
  rw [h.eq (b := 1) (by simp), k.eq (b := 1) (by simp)]
  simp

end Has

variable {q}

omit [TopologicalSpace M] [TopologicalSpace N] [IsTopologicalAddGroup M]
  [IsTopologicalAddGroup N] in
lemma split_linear (p : ℕ) [Fact p.Prime] [Module (ZMod p) M] [Module (ZMod p) N]
    (f : M →+ N) (hf : Surjective f) : ∃ l : N →+ M, ∀ x : N, f (l x) = x := by
  obtain ⟨l,hl⟩ := (f.toZModLinearMap p).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hf)
  exact ⟨l.toAddMonoidHom, DFunLike.congr_fun hl⟩

omit [IsTopologicalAddGroup N] in
lemma split [Fact p.Prime] [Finite Δ] [DiscreteTopology N]
    (cop : p.Coprime (Nat.card Δ)) (km : Killed p M) (h : q.Has ρ)
    (f : Arrow ρ σ) (hf : Surjective f) :
    ∃ g : Arrow σ ρ, f.comp g = Arrow.id _ := by
  let dm := Fintype.ofFinite Δ
  let mm := AddCommGroup.zmodModule km
  let mn := AddCommGroup.zmodModule (km.image hf)
  have k : q.Has σ := h.trans (f.ker_le_surj hf)
  obtain ⟨l,h'⟩ := split_linear p f.toAddMonoidHom hf
  change ∀ x : N, f (l x) = x at h'
  obtain ⟨i,hi⟩ := (km.image hf).invert cop
  refine ⟨i • (k.generate h l).comp (q.reg.diag σ), ?_⟩
  apply DFunLike.ext
  intro x
  rw [Arrow.comp_apply, Arrow.zsmul_apply, map_zsmul]
  change i • f (∑ d, ρ (q.lift d) (l (σ (q.lift d)⁻¹ x))) = x
  simpa [map_sum, f.act, h', Nat.card_eq_fintype_card] using hi x

omit [IsTopologicalAddGroup M] in
lemma from_regular [NeZero n] [Finite Δ] {μ : Action G (ZMod n)}
    (k : q.Has μ) (h : q.Has ρ) (km : Killed n M) (x : M) :
    ∃ f : Arrow (q.reg.perm μ) ρ, x ∈ Set.range f := by
  let := Fintype.ofFinite Δ
  let := AddCommGroup.zmodModule km
  let f : ZMod n →+ M := ⟨⟨fun i => i • x, zero_smul _ _⟩, fun _ _ => add_smul ..⟩
  refine ⟨k.generate h f, ?_⟩
  exact (show f 1 = x from one_smul ..) ▸ k.generate_mem h f 1

end Factor

section Fixed

variable [Fact p.Prime]

omit [TopologicalSpace M] [IsTopologicalAddGroup M] in
lemma Primary.dvd_card [Nontrivial M] [Finite M] (h : Primary p M) :
    p ∣ Nat.card M := by
  by_contra hn
  obtain ⟨_,hi⟩ := h.invert ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn)
  obtain ⟨x,hx⟩ := exists_ne (0 : M)
  exact hx (by rw [← hi x, card_nsmul_eq_zero', smul_zero])

omit [TopologicalSpace M] [IsTopologicalAddGroup M] in
lemma Primary.element [Nontrivial M] [Finite M] (h : Primary p M) :
    ∃ f : ZMod p →+ M, Injective f := by
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card' p h.dvd_card
  let S := AddSubgroup.zmultiples x
  have hc : Nat.card S = p := (Nat.card_zmultiples x).trans hx
  let e : ZMod p ≃+ S := hc ▸ zmodAddCyclicAddEquiv inferInstance
  exact ⟨S.subtype.comp e.toAddMonoidHom, Subtype.val_injective.comp e.injective⟩

namespace Factor.Has
variable {q : Factor G Δ}

omit [IsTopologicalGroup G] [IsTopologicalAddGroup M] in
lemma fixed_sub [Nontrivial M] [Finite M]
    (h : q.Has ρ) (k : Primary p M) (U : Subgroup Δ) (pg : IsPGroup p U) :
    ∃ x : M, x ≠ 0 ∧ ∀ g, q.π g ∈ U → ρ g x = x := by
  let : MulAction U M :=
    { smul := fun d => ρ (q.lift d)
      one_smul := by intro x; dsimp [HSMul.hSMul, SMul.smul]; rw [h.eq (b := 1) (by simp), ρ.one]
      mul_smul := by intros; dsimp [HSMul.hSMul, SMul.smul]; rw [← ρ.mul]; apply h.eq; simp }
  obtain ⟨x,hx,h0⟩ := pg.exists_fixed_point_of_prime_dvd_card_of_fixed_point
    M k.dvd_card (a := 0) (fun _ => map_zero _)
  exact ⟨x,h0.symm,fun g hg => (h.eq (q.π_lift _).symm _).trans (hx ⟨_,hg⟩)⟩

omit [IsTopologicalGroup G] in
lemma fixed_base {μ : Action G (ZMod p)} (h : q.Has μ)
    (U : Subgroup Δ) (pg : IsPGroup p U) (g : G) (hg : q.π g ∈ U) (x : ZMod p) :
    μ g x = x := by
  obtain ⟨a,ha,t⟩ := h.fixed_sub (Killed.zmod p).primary U pg
  rw [← div_mul_cancel₀ x ha, ← smul_eq_mul, μ.map_smul, t g hg]

omit [IsTopologicalGroup G] in
lemma inject [Nontrivial M] [Finite M]
    (h : q.Has ρ) (k : Primary p M) (pg : IsPGroup p Δ)
    {μ : Action G (ZMod p)} (b : q.Has μ) :
    ∃ f : Arrow μ ρ, Injective f := by
  obtain ⟨x,hx,hf⟩ := h.fixed_sub k ⊤ (pg.to_subgroup _)
  have : Nontrivial ρ.invs :=
    ⟨⟨x,(ρ.mem_invs x).mpr fun g => hf g trivial⟩,0, fun e => hx (congrArg Subtype.val e)⟩
  obtain ⟨f,hi⟩ := (k.sub ρ.invs).element
  refine ⟨⟨ρ.invs.subtype.comp f,continuous_of_discreteTopology,?_⟩,Subtype.val_injective.comp hi⟩
  intro g i
  rw [b.fixed_base ⊤ (pg.to_subgroup _) g trivial]
  exact ((ρ.mem_invs _).mp (f i).2 g).symm

/-- Cyclic case: generate a nonzero piece even after killing the normal
p-Sylow in the acting group. -/
lemma generate_piece [Nontrivial M] [Finite M] [Finite Δ]
    (h : q.Has ρ) (k : Killed p M) (U : Subgroup Δ) [U.Normal] (pg : IsPGroup p U)
    {μ : Action G (ZMod p)} (b : q.Has μ) :
    (q.quotient U).Has μ ∧ ∃ f : Arrow ((q.quotient U).reg.perm μ) ρ, Nontrivial f.range := by
  let T := U.comap q.π
  have eq : (q.quotient U).π.ker = T :=
    Subgroup.ext fun _ => QuotientGroup.eq_one_iff _
  have hb : (q.quotient U).Has μ :=
    fun g hg => (μ.mem_ker _).mpr (b.fixed_base U pg g (eq ▸ hg : g ∈ T))

  obtain ⟨x,hx,hf⟩ := h.fixed_sub k.primary U pg
  let y : (ρ.res T).invs := ⟨x, (Action.mem_invs ..).mpr fun g => hf g g.2⟩
  have ht : (q.quotient U).Has (ρ.sub (ρ.invs_stable T)) := eq.le.trans <| ρ.invs_ker T
  obtain ⟨f,z,e⟩ := from_regular hb ht (k.sub _) y
  exact ⟨hb,(ρ.subtype _).comp f,Arrow.image_nontrivial _ (x := z) (by
    rw [Arrow.comp_apply,e]; exact hx)⟩

end Factor.Has
end Fixed

namespace Factor
variable (q : Factor G Δ)

def shift (ρ : Action G M) (d : Δ) : Arrow (q.reg.perm ρ) (q.reg.perm ρ) where
  toFun x a := x (a * d)
  map_zero' := rfl
  map_add' _ _ := rfl
  cont := continuous_pi fun _ => continuous_apply _
  comm := by intros; ext; simp [mul_assoc]

omit [IsTopologicalAddGroup M] in
@[simp] lemma shift_apply (d : Δ) (x : Δ → M) (a : Δ) :
    q.shift ρ d x a = x (a * d) := rfl

lemma convolution [Fintype Δ] [NeZero n] (μ : Action G (ZMod n))
    (f : Arrow (q.reg.perm μ) (q.reg.perm μ)) :
    ∃ w : Δ → ℕ, f = ∑ d, w d • q.shift μ d := by
  classical
  let e (d : Δ) : Δ → ZMod n := fun a => if a = d then 1 else 0
  let w d := (f (e d) 1).val
  let g := ∑ d, w d • q.shift μ d
  have h (x : Δ → ZMod n) : f x 1 = g x 1 := by
    have ex : x = ∑ d, x d • e d := by ext; simp [e,Finset.sum_apply]
    conv_lhs => rw [ex]
    simp [g, ZMod.map_smul, Arrow.sum_apply, Finset.sum_apply]
    simp [w, mul_comm]
  refine ⟨w, DFunLike.ext _ _ fun x => funext fun a => ?_⟩
  apply (μ.bij (q.lift a)⁻¹).injective
  simpa [f.act, g.act] using h ((q.reg.perm μ) (q.lift a)⁻¹ x)

lemma exists_under [CompactSpace G] (U : Subgroup G) [U.Normal] (h : IsOpen (U : Set G)) :
    ∃ (D : Type) (_ : Group D) (_ : Finite D) (r : Factor G D), r.π.ker ≤ U := by
  have := QuotientGroup.discreteTopology h
  exact ⟨G ⧸ U, inferInstance, finite_of_compact_of_discrete, mkQuot U h,
    (QuotientGroup.ker_mk' _).le⟩

omit [IsTopologicalAddGroup M] [IsTopologicalAddGroup N] [IsTopologicalAddGroup P] in
lemma exists_three [CompactSpace G] [DiscreteTopology M] [Finite M]
    [DiscreteTopology N] [Finite N] [DiscreteTopology P] [Finite P]
    (ρ : Action G M) (σ : Action G N) (τ : Action G P) :
    ∃ (D : Type) (_ : Group D) (_ : Finite D) (r : Factor G D),
      r.Has ρ ∧ r.Has σ ∧ r.Has τ := by
  obtain ⟨_,_,fi,r,h⟩ := exists_under (ρ.ker ⊓ (σ.ker ⊓ τ.ker))
    (ρ.ker_open.inter (σ.ker_open.inter τ.ker_open))
  rw [le_inf_iff, le_inf_iff] at h
  exact ⟨_,_,fi,r,h⟩

end Factor

end OAI.NumberTheory.Transcendence.PeriodRelations.PoitouTate
