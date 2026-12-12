module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.TraceEstimates.JetRankTests
public import OAI.RingTheory.JetSpan
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Spans of jet responses

The responses lie in a sum of coordinate and parameter jet spaces. At a
regular point, the basic monomial responses span these spaces. A corank bound
on linearized equations instead bounds the dimension of the quotient, and the
arc graph test kills the responses after restriction. These rank calculations
use the fact that generators of the cotangent space generate the whole
truncated jet algebra.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence

open OAI.RingTheory

/-!
## Jet response spans
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTestSystem.JetRankData

open Module PolyAction

variable {F : Type*} [Field F] {i : ℕ}

private theorem rename_inj {σ κ : Type*} {f : σ → κ} (h : Function.Injective f) :
    Function.Injective (Jet.rename (R := F) (r := i) f) := by
  intro z w e
  obtain ⟨p,rfl⟩ := Jet.mk_surjective _ z
  obtain ⟨q,rfl⟩ := Jet.mk_surjective _ w
  ext d hd
  have hd' : (Finsupp.mapDomain f d).degree ≤ i := by simpa using hd
  simpa only [Jet.rename_mk, Jet.coeff_mk hd', MvPolynomial.coeff_rename_mapDomain _ h,
    Jet.coeff_mk hd] using congrArg (Jet.coeff (Finsupp.mapDomain f d)) e

/-! ### Ambient space -/

variable (r : FilteredTestSystem)

local notation "𝔻" => (Fin r.n ⊕ Fin r.n)
local notation "𝓧" => Jet 𝔻 i F
local notation "𝓣" => Jet Unit i F
local notation "𝓐" => Jet (ThetaLimit r.n) i F
local notation "𝓨" => (Bool → 𝓐)

def faceX : 𝓧 →ₗ[F] 𝓨 :=
  LinearMap.pi fun o => cond o 0 (Jet.rename ThetaLimit.x).toLinearMap

def faceT : 𝓣 →ₗ[F] 𝓨 :=
  LinearMap.pi fun o => cond o 0 (Jet.rename (fun _ => ThetaLimit.t)).toLinearMap

def faceV : 𝓣 →ₗ[F] 𝓨 :=
  LinearMap.pi fun o => cond o (Jet.rename (fun _ => ThetaLimit.t)).toLinearMap 0

@[simp] theorem faceX_false (z : 𝓧) : faceX r z false = Jet.rename ThetaLimit.x z := rfl
@[simp] theorem faceX_true (z : 𝓧) : faceX r z true = 0 := rfl
@[simp] theorem faceT_false (z : 𝓣) : faceT r z false = Jet.rename (fun _ => ThetaLimit.t) z := rfl
@[simp] theorem faceT_true (z : 𝓣) : faceT r z true = 0 := rfl
@[simp] theorem faceV_false (z : 𝓣) : faceV r z false = 0 := rfl
@[simp] theorem faceV_true (z : 𝓣) : faceV r z true = Jet.rename (fun _ => ThetaLimit.t) z := rfl

theorem faceX_one : faceX r (1 : 𝓧) = faceT r 1 := by
  funext o; cases o <;> simp

theorem injX : Function.Injective (faceX (F := F) (i := i) r) := by
  intro z w h
  have := congrFun h false
  rw [faceX_false, faceX_false] at this
  exact rename_inj (fun _ _ e => ThetaLimit.x.inj e) this

theorem injT : Function.Injective (faceT (F := F) (i := i) r) := by
  intro z w h
  have := congrFun h false
  rw [faceT_false, faceT_false] at this
  exact rename_inj (fun _ _ _ => Subsingleton.elim ..) this

theorem injV : Function.Injective (faceV (F := F) (i := i) r) := by
  intro z w h
  have := congrFun h true
  rw [faceV_true, faceV_true] at this
  exact rename_inj (fun _ _ _ => Subsingleton.elim ..) this

/-- Evaluate along the arc in x variables (and along identity in t).
Other variables along the center. -/
def down (W : 𝔻 → 𝓣) (h : ∀ c, Jet.constant (W c) = 0) : 𝓐 →ₐ[F] 𝓣 :=
  Jet.subst
    (fun
      | .x c => W c
      | .t => Jet.X i ()
      | .u | .b | .j | .c | .v | .w => 0)
    (by rintro (_|_|_|_|_|_|_|_) <;> simp [h])

/-- Contraction `z(false) + m z(true)`, in terms of the arc evaluations. -/
def contract (W : 𝔻 → 𝓣) (h : ∀ c, Jet.constant (W c) = 0) (m : 𝓣) :
    𝓨 →ₗ[F] 𝓣 where
  toFun z := down r W h (z false) + m * down r W h (z true)
  map_add' := by intros; simp only [Pi.add_apply, map_add]; ring
  map_smul' := by intros; simp [smul_add]

section
variable (W : (Fin r.n ⊕ Fin r.n) → Jet Unit i F) (h : ∀ c, Jet.constant (W c) = 0)
  (m : Jet Unit i F)

theorem contract_apply (z : 𝓨) : contract r W h m z =
    down r W h (z false) + m * down r W h (z true) := rfl

theorem contractX (z : 𝓧) : contract r W h m (faceX r z) = Jet.subst W h z := by
  have : (down r W h).comp (Jet.rename ThetaLimit.x) = Jet.subst W h := by
    ext; simp [down]
  simp only [contract_apply, faceX_false, faceX_true, map_zero, mul_zero, add_zero]
  exact DFunLike.congr_fun this z

theorem downT (z : 𝓣) : down r W h (Jet.rename (fun _ => ThetaLimit.t) z) = z := by
  have : (down r W h).comp (Jet.rename (fun _ => ThetaLimit.t)) = AlgHom.id F 𝓣 := by
    ext; simp [down]
  exact DFunLike.congr_fun this z

theorem contractT (z : 𝓣) : contract r W h m (faceT r z) = z := by
  simp [contract_apply, downT]

theorem contractV (z : 𝓣) : contract r W h m (faceV r z) = m * z := by
  simp [contract_apply, downT]

end

def ambient : Submodule F 𝓨 :=
  (faceX r).range ⊔ (faceT r).range ⊔ (faceV r).range

theorem ambientX (z : 𝓧) : faceX r z ∈ ambient r :=
  Submodule.mem_sup_left (Submodule.mem_sup_left ⟨z,rfl⟩)

theorem ambientT (z : 𝓣) : faceT r z ∈ ambient r :=
  Submodule.mem_sup_left (Submodule.mem_sup_right ⟨z,rfl⟩)

theorem ambientV (z : 𝓣) : faceV r z ∈ ambient r :=
  Submodule.mem_sup_right ⟨z,rfl⟩

theorem infXT :
    (faceX r).range ⊓ (faceT r).range = F ∙ faceT r (1 : 𝓣) := by
  apply le_antisymm
  · rintro a ⟨⟨x,rfl⟩,⟨t,e⟩⟩
    have h (_c : 𝔻) : Jet.constant (0 : 𝓣) = 0 := map_zero _
    have down := congrArg (contract r (fun _ => 0) h 0) e
    rw [contractT, contractX] at down
    have zero : Jet.subst (fun _ => 0) h =
        (Algebra.ofId F 𝓣).comp Jet.constant := by ext; simp
    rw [zero, AlgHom.comp_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one] at down
    exact Submodule.mem_span_singleton.mpr ⟨Jet.constant x, by rw [←e, down, map_smul]⟩
  · exact Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr ⟨⟨1,faceX_one r⟩,⟨1,rfl⟩⟩

theorem infV :
    ((faceX r).range ⊔ (faceT r).range) ⊓
      (faceV (F := F) (i := i) r).range = ⊥ := by
  apply bot_unique
  rintro y ⟨hxt,⟨v,hv⟩⟩
  obtain ⟨_,⟨x,rfl⟩,_,⟨t,rfl⟩,e⟩ := Submodule.mem_sup.mp hxt
  change y = 0
  funext o
  cases o
  · simp [← hv]
  · simp [← e]

theorem finrank_ambient :
    finrank F (ambient (F := F) (i := i) r) + 1 =
      Fintype.card (Mon 𝔻 i) + 2 * (i+1) := by
  let X := faceX (F := F) (i := i) r
  have xt := Submodule.finrank_sup_add_finrank_inf_eq X.range (faceT r).range
  have whole := Submodule.finrank_sup_add_finrank_inf_eq
    (X.range ⊔ (faceT r).range) (faceV r).range
  dsimp only [X] at xt whole
  have one : faceT r (1 : 𝓣) ≠ 0 := (map_ne_zero_iff _ (injT r)).mpr one_ne_zero
  rw [infXT, finrank_span_singleton one, LinearMap.finrank_range_of_inj (injX r),
    LinearMap.finrank_range_of_inj (injT r), Jet.finrank_unit, Jet.finrank_eq] at xt
  rw [infV, finrank_bot, LinearMap.finrank_range_of_inj (injV r),
    Jet.finrank_unit] at whole
  unfold ambient
  omega

/-! ### Responses -/

/-- Directions seen by the `B` slot. -/
def faceB (m : 𝓣) : 𝓣 →ₗ[F] 𝓨 where
  toFun z := faceT r (m*z) - faceV r z
  map_add' := by intros; simp only [mul_add,map_add]; abel
  map_smul' := by intros; simp [smul_sub]

theorem faceB_apply (m z : 𝓣) : faceB r m z = faceT r (m*z) - faceV r z := rfl

theorem injB (m : 𝓣) : Function.Injective (faceB r m) := by
  intro z z' e
  have h := congrFun e true
  simp [faceB_apply] at h
  exact rename_inj (fun _ _ _ => Subsingleton.elim ..) h

variable {r}

section
variable (s : r.JetRankData F i) (τ : F) (ℓ : ThetaLimit r.n → F)

/-- Coordinates to be substituted in polynomial inputs. -/
def pins (j : Fin r.h) : 𝓧 :=
  Jet.X i (.inl (r.sel j)) + algebraMap F _ (ℓ (.x (.inl (r.sel j)))) -
    τ⁻¹ • (s.X (.inr (r.sel j)) - 1)

/-- Predicted high output part of the inverse model frame
on input columns, up to a common multiplier.
Set to zero for non-input columns where we make no prediction. -/
def response : r.Wire → 𝓨
  | .inl _ => 0
  | .inr (.inl (.x β)) => faceX r (monoEval β.val s.X)
  | .inr (.inl (.i p)) => faceX r (s.G p.1 * monoEval p.2.val s.X)
  | .inr (.inl (.t j)) => faceT r (s.T ^ j.val)
  | .inr (.inl (.v j)) => faceV r (s.T ^ j.val)
  | .inr (.inl (.b j)) => faceB r s.m (s.T ^ j.val)
  | .inr (.inl (.g β)) => faceT r (s.N β)
  | .inr (.inl (.q p)) => faceV r (s.q p)
  | .inr (.inr d) => faceX r (τ ^ r.d • monoEval d.val (s.pins τ ℓ))

theorem response_plan (k : r.Tag) (o) :
    s.response τ ℓ (r.tag k) o = s.plan o (.inl k) := by
  cases k <;> cases o <;> simp [plan, response, faceB_apply]

theorem response_pin (d) :
    s.response τ ℓ (r.pin d) = faceX r (τ ^ r.d • monoEval d.val (s.pins τ ℓ)) :=
  rfl

theorem response_zero_pin :
    s.response τ ℓ (r.pin 0) = τ ^ r.d • faceT r 1 := by
  rw [response_pin]
  simp [faceX_one]

end

section
variable (s : r.JetRankData F i) (τ : F) (ℓ : ThetaLimit r.n → F) (p : Test)

def column (k : r.Keys p) : 𝓨 :=
  ∑ w, r.mat p F w k • s.response τ ℓ w

/-- The tested response space. -/
def screen : Submodule F 𝓨 :=
  Submodule.span F (Set.range (s.column τ ℓ p))

theorem screen_le (W : Submodule F 𝓨)
    (h : ∀ k, s.column τ ℓ p k ∈ W) :
    s.screen τ ℓ p ≤ W :=
  Submodule.span_le.mpr (Set.range_subset_iff.mpr h)

theorem screen_ambient : s.screen τ ℓ p ≤ ambient r := by
  have hall (w) : s.response τ ℓ w ∈ ambient r := by
    rcases w with _ | ((_|_|_|_|_|_|_)|_) <;>
      simp only [response, zero_mem, ambientX, ambientT, ambientV]
    exact sub_mem (ambientT r _) (ambientV r _)
  refine s.screen_le τ ℓ p _ fun k => ?_
  exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (hall _)

theorem column_eq (hp : p ≠ .G) (k) :
    s.column τ ℓ p k = s.response τ ℓ k.val := by
  simp [column, mat, Test.links, hp, ite_smul]

theorem screen_le_of (hp : p ≠ .G) (W : Submodule F 𝓨)
    (h : ∀ w, r.allowed p w → s.response τ ℓ w ∈ W) :
    s.screen τ ℓ p ≤ W := by
  refine s.screen_le τ ℓ p _ fun k => ?_
  rw [column_eq _ _ _ _ hp]
  exact h _ k.property

theorem response_mem (hp : p ≠ .G) (w) (hw : r.allowed p w) :
    s.response τ ℓ w ∈ s.screen τ ℓ p :=
  Submodule.subset_span ⟨⟨w,hw⟩,s.column_eq τ ℓ p hp ⟨w,hw⟩⟩

end

/-! ### Simple upper estimates -/

section
variable (s : r.JetRankData F i) (τ : F) (ℓ : ThetaLimit r.n → F)

theorem bound_PI :
    finrank F (s.screen τ ℓ .PI) ≤ Fintype.card (Mon 𝔻 i) := by
  have le : s.screen τ ℓ .PI ≤ (faceX r).range := by
    apply s.screen_le_of τ ℓ .PI (by decide)
    rintro (_|((_|_|_|_|_|_|_)|d)) h <;> try contradiction
    · rw [response]
      exact LinearMap.mem_range_self _ _
    · rw [response]
      exact LinearMap.mem_range_self _ _
  simpa only [LinearMap.finrank_range_of_inj (injX r), Jet.finrank_eq] using
    Submodule.finrank_mono le

theorem bound_VB (hm : s.m = 0) :
    finrank F (s.screen τ ℓ .VB) ≤ i + 1 := by
  have le : s.screen τ ℓ .VB ≤ (faceV r).range := by
    apply s.screen_le_of τ ℓ .VB (by decide)
    rintro (_|((_|_|_|_|_|_|_)|d)) h <;> try contradiction
    · rw [response]
      exact LinearMap.mem_range_self _ _
    · rw [response,faceB_apply,hm,zero_mul,map_zero,zero_sub]
      exact neg_mem (LinearMap.mem_range_self _ _)
    · rw [allowed,shade_pin] at h
      split at h <;> contradiction
  simpa only [LinearMap.finrank_range_of_inj (injV r), Jet.finrank_unit] using
    Submodule.finrank_mono le

theorem bound_VQ :
    finrank F (s.screen τ ℓ .VQ) ≤ i + 1 := by
  have le : s.screen τ ℓ .VQ ≤ (faceV r).range := by
    apply s.screen_le_of τ ℓ .VQ (by decide)
    rintro (_|((_|_|_|_|_|_|_)|d)) h <;> try contradiction
    · rw [response]; exact LinearMap.mem_range_self _ _
    · rw [response]; exact LinearMap.mem_range_self _ _
    · rw [allowed,shade_pin] at h
      split at h <;> contradiction
  simpa only [LinearMap.finrank_range_of_inj (injV r), Jet.finrank_unit] using
    Submodule.finrank_mono le

theorem bound_PcTN :
    finrank F (s.screen τ ℓ .PcTN) ≤ i + 1 := by
  have le : s.screen τ ℓ .PcTN ≤ (faceT r).range := by
    apply s.screen_le_of τ ℓ .PcTN (by decide)
    rintro (_|((_|_|_|_|_|_|_)|d)) h <;> try contradiction
    · rw [response]; exact LinearMap.mem_range_self _ _
    · rw [response]; exact LinearMap.mem_range_self _ _
    · rw [allowed,shade_pin] at h
      split at h
      · subst d
        rw [response_zero_pin]
        exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
      · contradiction
  simpa only [LinearMap.finrank_range_of_inj (injT r), Jet.finrank_unit] using
    Submodule.finrank_mono le

end

/-! ### Window estimates -/

theorem bound_Pc (s : r.JetRankData F i) {τ : F} (hτ : τ ≠ 0) (ℓ) :
    1 ≤ finrank F (s.screen τ ℓ .Pc) := by
  have h := s.response_mem τ ℓ .Pc (by decide) (r.pin 0) (by
    rw [allowed,shade_pin,ite_eq_left rfl]; rfl)
  by_contra! he
  rw [Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp he),response_zero_pin] at h
  have nz : faceT r (1 : 𝓣) ≠ 0 := (map_ne_zero_iff _ (injT r)).mpr one_ne_zero
  exact smul_ne_zero (pow_ne_zero _ hτ) nz h

namespace Regular

variable [Algebra ℚ F] {s : r.JetRankData F i} {τ : F}
  {x : (Fin r.n ⊕ Fin r.n) → F} {t : F}
  (h : s.Regular τ x t) (hτ : τ ≠ 0) (hi : i < r.R) (ℓ : ThetaLimit r.n → F)

include h hτ hi

theorem coversX (W : Submodule F 𝓨) (f : 𝓧 →ₗ[F] 𝓨)
    (hW : ∀ β : r.Mons, f (monoEval β.val s.X) ∈ W) :
    f.range ≤ W := by
  rw [LinearMap.range_le_iff_comap]
  apply top_unique
  apply Jet.top_le_of_expCoordinate_monomials_mem hτ h.x_ne
  intro d
  rw [← funext h.X]
  exact hW ⟨d.val,d.le.trans (by omega)⟩

theorem coversT (W : Submodule F 𝓨) (f : 𝓣 →ₗ[F] 𝓨)
    (hW : ∀ j : Fin r.R, f (s.T ^ j.val) ∈ W) :
    f.range ≤ W := by
  rw [LinearMap.range_le_iff_comap]
  apply top_unique
  apply Jet.top_le_of_expCoordinate_pows_mem hτ h.t_ne
  intro j hj
  rw [← h.T]
  exact hW ⟨j,lt_of_le_of_lt hj hi⟩

theorem bound_V :
    i + 1 ≤ finrank F (s.screen τ ℓ .V) := by
  have le := h.coversT hτ hi (s.screen τ ℓ .V) (faceV r) (fun j =>
    s.response_mem τ ℓ .V (by decide) (r.tag (.v j)) rfl)
  simpa only [LinearMap.finrank_range_of_inj (injV r), Jet.finrank_unit] using
    Submodule.finrank_mono le

theorem bound_B :
    i + 1 ≤ finrank F (s.screen τ ℓ .B) := by
  have le := h.coversT hτ hi (s.screen τ ℓ .B) (faceB r s.m) (fun j =>
    s.response_mem τ ℓ .B (by decide) (r.tag (.b j)) rfl)
  simpa only [LinearMap.finrank_range_of_inj (injB r _), Jet.finrank_unit] using
    Submodule.finrank_mono le

theorem bound_XTV :
    Fintype.card (Mon 𝔻 i) + 2 * (i+1) - 1 ≤ finrank F (s.screen τ ℓ .XTV) := by
  have le : ambient r ≤ s.screen τ ℓ .XTV := by
    have mem := s.response_mem τ ℓ .XTV (by decide)
    exact sup_le (sup_le
      (h.coversX hτ hi _ _ fun b => mem (r.tag (.x b)) rfl)
      (h.coversT hτ hi _ _ fun j => mem (r.tag (.t j)) rfl))
      (h.coversT hτ hi _ _ fun j => mem (r.tag (.v j)) rfl)
  rw [← finrank_ambient (F := F), Nat.add_sub_cancel]
  exact Submodule.finrank_mono le

theorem bound_I :
    Fintype.card (Mon 𝔻 i) - Fintype.card (Mon (Fin (r.h-1)) i) ≤
      finrank F (s.screen τ ℓ .I) := by
  let W := (s.screen τ ℓ .I).comap (faceX r)
  rw [Nat.sub_le_iff_le_add, ← Jet.finrank_eq (K := F)]
  have mem (j z) : s.G j * z ∈ W := by
    let f := (faceX r).comp (LinearMap.mulLeft F (s.G j))
    exact h.coversX hτ hi (s.screen τ ℓ .I) f
      (fun b => s.response_mem τ ℓ .I (by decide) (r.tag (.i (j,b))) rfl) ⟨z,rfl⟩
  refine (h.narrow.finrank_le W mem).trans (Nat.add_le_add_right ?_ _)
  rw [← LinearMap.finrank_map_add_finrank_inf_ker (faceX r),
    LinearMap.ker_eq_bot.mpr (injX r), inf_bot_eq, finrank_bot, Nat.add_zero]
  exact Submodule.finrank_mono (Submodule.map_comap_le _ _)

end Regular

/-! ### Graph estimate -/

def peer : r.Wire → Option (r.Wire)
  | .inr (.inl (.x b)) => some (r.tag (.g b))
  | .inr (.inl (.i p)) => some (r.tag (.q p))
  | .inl _ | .inr (.inl (.t _)) | .inr (.inl (.v _)) | .inr (.inl (.b _))
  | .inr (.inl (.g _)) | .inr (.inl (.q _)) | .inr (.inr _) => none

theorem peer_spec (k w : r.Wire) : peer k = some w ↔
    Test.G.links (r.shade w) ∧ r.parent w = k := by
  constructor
  · rcases k with _|((_|_|_|_|_|_|_)|_) <;> rw [peer]
    all_goals
      intro h; cases h
    all_goals exact ⟨rfl,rfl⟩
  · rintro ⟨h,rfl⟩
    rcases w with _|((_|_|_|_|_|_|_)|_) <;> try contradiction
    · rfl
    · rfl
    · rw [shade_pin] at h
      split at h <;> contradiction

theorem mat_G (w : r.Wire) (k : r.Keys .G) :
    r.mat .G F w k = (if w = k.val then 1 else 0) -
      if peer k.val = some w then 1 else 0 := by
  simp only [mat, Matrix.of_apply, peer_spec]
  split
  · rename_i h
    have ne : w ≠ k.val := by
      rintro rfl
      rw [r.no_link k.property] at h
      contradiction
    simp [ne,h]
    split <;> simp
  · rename_i h
    simp [h]

theorem column_G (s : r.JetRankData F i) (τ ℓ) (k : r.Keys .G) :
    s.column τ ℓ .G k = s.response τ ℓ k.val -
      (peer k.val).elim 0 (s.response τ ℓ) := by
  simp only [column, mat_G, sub_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib]
  cases peer k.val <;> simp

namespace Graph

variable {s : r.JetRankData F i} {τ : F} {ℓ : ThetaLimit r.n → F}
  {W : (Fin r.n ⊕ Fin r.n) → Jet Unit i F}
  (h : s.Graph τ ℓ W) (hτ : τ ≠ 0)

include h hτ

theorem subst_pins (j) : Jet.subst W h.vanish (s.pins τ ℓ j) = 0 := by
  rw [pins,map_sub,map_add,map_smul,← h.arc, Jet.subst_X, AlgHom.commutes,
    inv_smul_smul₀ hτ, sub_self]

theorem contract_pin {d} (hd : d ≠ 0) :
    contract r W h.vanish s.m (s.response τ ℓ (r.pin d)) = 0 := by
  rw [response_pin, contractX, map_smul, map_monoEval, monoEval_prod]
  obtain ⟨j,hj⟩ : ∃ j, d.val j ≠ 0 := by
    by_contra! ne
    exact hd (Mon.val_injective (Finsupp.ext ne))
  rw [Finset.prod_eq_zero (Finset.mem_univ j), smul_zero]
  rw [h.subst_pins hτ, zero_pow hj]

theorem screen_ker :
    s.screen τ ℓ .G ≤ (contract r W h.vanish s.m).ker := by
  refine s.screen_le τ ℓ .G _ ?_
  rintro ⟨w,hw⟩
  rw [LinearMap.mem_ker,column_G]
  dsimp only
  rcases w with _ | ((_|_|_|_|_|_|_)|d) <;> try contradiction
  · simp [peer,response,tag,contractX,contractT,h.restrict]
  · simp [peer,response,tag,contractX,contractV,h.div]
  · simp [peer,response,faceB_apply,contractT,contractV]
  · simp only [peer, Option.elim_none, sub_zero]
    refine h.contract_pin hτ ?_
    rintro rfl
    rw [allowed,shade_pin,ite_eq_left rfl] at hw
    contradiction

theorem bound_G :
    finrank F (s.screen τ ℓ .G) ≤ Fintype.card (Mon 𝔻 i) + (i+1) - 1 := by
  let f := contract r W h.vanish s.m
  have top : (ambient r).map f = ⊤ :=
    top_unique fun z _ => ⟨_,ambientT r z,contractT ..⟩
  have le : s.screen τ ℓ .G ≤ ambient r ⊓ f.ker :=
    le_inf (s.screen_ambient ..) (h.screen_ker hτ)
  apply (Submodule.finrank_mono le).trans
  have eq := finrank_ambient (F := F) (i := i) r
  rw [← f.finrank_map_add_finrank_inf_ker,top,finrank_top,Jet.finrank_unit] at eq
  omega

end Graph

end OAI.NumberTheory.Transcendence.PadicSchanuel.FilteredTestSystem.JetRankData
