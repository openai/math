module

public import OAI.NumberTheory.Langlands.MGL.TW.Boost
public import OAI.NumberTheory.Langlands.MGL.TW.Summability
public import OAI.NumberTheory.Langlands.MGL.Arch
import OAI.NumberTheory.Langlands.MGL.Congruence
import OAI.NumberTheory.Langlands.ParabolicLemmas

/-!
# Absorption of ratio powers

The simple-root subgroup acts on Whittaker values by a character.
At finite places, use compact-open level to get bounded ratio weights on the
support; at infinity, differentiate. We use only the ability of the
representation to differentiate fixed one-parameter subgroups.
-/

@[expose] public section

noncomputable section

open NumberField Filter Topology

namespace OAI.NumberTheory.Langlands.MGL.TW

open Langlands

variable {F : Type} [Field F] [NumberField F]
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {ι : Type}

local notation "G" => MGL n (Adele F)
local notation "A" => ArchGL n F

structure Flow (ρ : A → V → V) : Prop where
  cont : Continuous (Function.uncurry ρ)
  slope (u : Multiplicative ℝ →ₜ* A) :
    ∃ D : V → V, Continuous D ∧ ∀ v,
      Tendsto (fun t : ℝ => t⁻¹ • (ρ (u (Multiplicative.ofAdd t)) v - v))
        (𝓝[≠] 0) (𝓝 (D v))

structure RapidData (ψ : AddCharacter (Adele F))
    (ρ : A → V → V) (L : ι → G → V →L[ℝ] ℂ) : Prop extends Flow ρ where
  whittaker (i v) : ψ.IsWhittaker (fun g => L i g v)
  arch (i g u v) : L i g (ρ u v) = L i (g * ofArch u) v
  level : ∃ d, 0 < d ∧ ∀ i g v, ∀ k ∈ levelK n F d, L i (g*k) v = L i g v
  growth : ∃ d : ℕ, ∀ S : Set V, IsCompact S →
    ∃ C, 0 < C ∧ ∀ i g, ∀ v ∈ S, ‖L i g v‖ ≤ C * height g ^ d

def ordLevel (w : FinPlace F) (d : ℕ) : ℕ := (ordInt (d : w.Comp)).toNat

/-- Local character inputs. -/
structure Cond (ψ : AddCharacter (Adele F)) : Prop where
  arch (w : InfinitePlace F) : ψ.loc w.toPlace ≠ 1
  finite (d : ℕ) (hd : 0 < d) :
    ∃ b : FinPlace F → ℝ, (∀ w, 1 ≤ b w) ∧ (∀ᶠ w in cofinite, b w = 1) ∧
      ∀ (w : FinPlace F) (r : w.Compˣ),
      (∀ x, (ordLevel w d : WithTop ℤ) ≤ ord w.Comp x →
        ψ.loc w.toPlace (r.val * x) = 1) → uvol r ≤ b w

section
variable (ι n F)

/-- Evaluation points on diagonal times finite compact. -/
structure Point where
  i : ι
  a : Fin n → Idele F
  k : adelK n F
  hk : k.val ∈ FinGL n F

abbrev Adj := {p : Fin n × Fin n // p.1.val + 1 = p.2.val}

end

lemma Adj.lt (b : Adj n) : b.val.1 < b.val.2 :=
  Fin.mk_lt_mk.mpr (Nat.succ_le_iff.mp b.property.le)

namespace RapidData

def atPoint (L : ι → G → V →L[ℝ] ℂ) (p : Point F n ι) : V → ℂ :=
  L p.i (diag p.a * p.k.val)

def r (w : Place F) (b : Adj n) (p : Point F n ι) : w.Compˣ :=
  p.a b.val.1 w / p.a b.val.2 w

def weight (w : Place F) (p : Point F n ι) : ℝ :=
  ratios (fun i => p.a i w)

lemma homogeneous (L : ι → G → V →L[ℝ] ℂ) (p : Point F n ι) (c : ℝ) (v : V) :
    atPoint L p (c • v) = c • atPoint L p v :=
  map_smul (L _ _) _ _

variable {ψ : AddCharacter (Adele F)}
variable {ρ : ArchGL n F → V → V}
variable {L : ι → MGL n (Adele F) → V →L[ℝ] ℂ}

lemma scalar (h : RapidData ψ ρ L) (p : Point F n ι) (v : V)
    (w : Place F) (b : Adj n) (x : w.Comp) :
    L p.i (diag p.a * single w (root b.lt.ne x) * p.k.val) v =
      (ψ.loc w ((r w b p).val * x) : ℂ) * atPoint L p v := by
  rw [single_root, diag_mul_root, mul_assoc]
  refine ((h.whittaker p.i v).eq (root_mem_unip b.lt _) _).trans ?_
  rw [simpleSum_root, ite_eq_left b.property]
  let t := p.a b.val.1 / p.a b.val.2
  change ((ψ.scale t.val).loc w x : ℂ) * _ = _
  rw [AddCharacter.scale_loc, AddCharacter.scale_apply]
  have e : t.val w = (r w b p).val := congrArg Units.val (map_div (Idele.eval w) _ _)
  rw [e]
  rfl

section Arch

variable (w : InfinitePlace F)

def line (b : Adj n) (y : w.Comp) : Multiplicative ℝ →ₜ* A where
  toFun t := MGL.arch (single w.toPlace (root b.lt.ne (show w.Comp from t.toAdd • y)))
  map_one' := by simp
  map_mul' := by
    intro t t'
    simp [add_smul, root_add]
  continuous_toFun := continuous_arch.comp ((continuous_single _).comp
    ((continuous_root _).comp (show Continuous (fun t : Multiplicative ℝ => t.toAdd • y)
      from (continuous_id' (X := ℝ)).smul continuous_const)))

lemma single_ofArch (z : MGL n w.Comp) :
    ofArch (MGL.arch (single w.toPlace z)) = single w.toPlace z := by
  apply ext_eval
  rintro (v|v)
  · change eval v.toPlace _ = eval v.toPlace _
    rw [eval_ofArch_finite, eval_single_of_ne (by simp)]
  · change eval v.toPlace _ = eval v.toPlace _
    rw [eval_ofArch_infinite, arch_apply]

lemma line_ofArch (b : Adj n) (y : w.Comp) (t : ℝ) :
    ofArch (line w b y (Multiplicative.ofAdd t)) =
      single w.toPlace (root b.lt.ne (t • y : w.Comp)) :=
  single_ofArch w _

lemma eigen (h : RapidData ψ ρ L) (p : Point F n ι) (v : V)
    (b : Adj n) (y : w.Comp) (t : ℝ) :
    atPoint L p (ρ (line w b y (Multiplicative.ofAdd t)) v) =
      (ψ.loc w.toPlace ((r w.toPlace b p).val * (t • y : w.Comp)) : ℂ) *
        atPoint L p v := by
  rw [atPoint, h.arch, mul_assoc, ← (commute_ofArch _ p.hk).eq,
    ← mul_assoc, line_ofArch]
  exact h.scalar ..

variable [ContinuousConstSMul ℝ V]

lemma arch_boost_one (h : RapidData ψ ρ L) (hc : Cond ψ) (b : Adj n) :
    Boost (atPoint L) (fun p => uvol (r w.toPlace b p)) := by
  let z (p : Point F n ι) : w.Comp := (r w.toPlace b p).val
  have ha : Boost (atPoint L) (fun p => ‖z p‖) := by
    refine Boost.of_slope (K := w.Comp) _ (hc.arch w) (homogeneous L)
      (r := z) (fun _ => Units.ne_zero _) (fun y => ?_)
    obtain ⟨D, hd, he⟩ := h.slope (line w b y)
    refine ⟨D, hd, fun p v => ?_⟩
    refine (((L p.i (diag p.a * p.k.val)).continuous.tendsto _).comp (he v)).congr
      (fun t => ?_)
    rw [Function.comp_apply, map_smul, map_sub, sub_one_mul]
    rw [show ⇑(L p.i (diag p.a * p.k.val)) = atPoint L p from rfl, eigen w h]
  simp only [uvol_eq_modulus, modulus_apply, NNReal.coe_pow, coe_nnnorm]
  exact ha.pow (fun _ => norm_nonneg _) _

lemma arch_boost (h : RapidData ψ ρ L) (hc : Cond ψ) :
    Boost (atPoint L) (weight w.toPlace) := by
  refine Boost.piece _ (arch_boost_one w h hc) fun p => ?_
  rcases ratios_cases (fun i => p.a i w.toPlace) with h' | ⟨i, j, hij, e⟩
  · exact .inl h'.le
  · exact .inr ⟨⟨(i, j), hij⟩, e.ge⟩

end Arch

lemma small_step (k : adelK n F) (w : FinPlace F) {d : ℕ} (hd : 0 < d)
    (b : Adj n) (x : w.Comp) (hx : (ordLevel w d : WithTop ℤ) ≤ ord w.Comp x) :
    k.val⁻¹ * single w.toPlace (root b.lt.ne x) * k.val ∈ levelK n F d := by
  rw [mem_levelK]
  intro w'
  rw [map_mul, map_mul, map_inv]
  by_cases he : w' = w.toPlace
  · subst w'
    have el : levelAt n d w.toPlace = congrK n w.Comp (ordLevel w d) := ite_eq_right hd.ne'
    rw [el, eval_single]
    have hk := (maxK _ _).inv_mem (mem_adelK.mp k.property w.toPlace)
    have := conj_mem_congrK hk ((root_mem_congrK b.lt.ne x).mpr hx)
    rwa [inv_inv] at this
  · rw [eval_single_of_ne he, mul_one, inv_mul_cancel]
    exact Subgroup.one_mem _

lemma finite_control (h : RapidData ψ ρ L) (hc : Cond ψ) :
    ∃ cost : FinPlace F → ℝ, (∀ᶠ w in cofinite, cost w = 1) ∧
      ∀ w p v, atPoint L p v ≠ 0 → weight w.toPlace p ≤ cost w := by
  obtain ⟨d, hd, hl⟩ := h.level
  obtain ⟨cost, hc₁, hc₂, he⟩ := hc.finite d hd
  refine ⟨cost, hc₂, fun w p v hv =>
    (ratios_le_iff ..).mpr ⟨hc₁ w, fun i j hij => ?_⟩⟩
  let b : Adj n := ⟨(i, j), hij⟩
  refine he w (r w.toPlace b p) fun x hx => ?_
  have hl' := hl p.i (diag p.a * p.k.val) v _ (small_step p.k w hd b x hx)
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel_right, h.scalar] at hl'
  refine Subtype.ext (mul_right_cancel₀ hv ?_)
  exact hl'.trans (one_mul _).symm

variable [ContinuousConstSMul ℝ V]

lemma boost (h : RapidData ψ ρ L) (hc : Cond ψ) :
    Boost (atPoint L) (fun p => ratiosGlobal p.a) := by
  obtain ⟨cost, hfin, he⟩ := h.finite_control hc
  refine Boost.finprod (f := weight) ?_ (fun _ _ => (ratios_pos _).le)
    (Place.eventually_iff_finite.mpr ?_)
  · rintro (w|w)
    · exact (Boost.const (homogeneous L) (cost w)).mono (he w)
    · exact arch_boost w h hc
  · filter_upwards [hfin] with w hw
    exact fun p v hv => le_antisymm ((he w p v hv).trans_eq hw) (one_le_ratios _)

lemma finite_adelK (k : adelK n F) :
    (finite k.val).val ∈ adelK n F := by
  rw [mem_adelK]
  rintro (w|w)
  · change eval w.toPlace _ ∈ _
    rw [eval_finite]
    exact mem_adelK.mp k.property _
  · change eval w.toPlace _ ∈ _
    rw [mem_finGL.mp (finite k.val).property]
    exact Subgroup.one_mem _

theorem decay [Geometry F] (h : RapidData ψ ρ L) (hc : Cond ψ)
    (hk : IsCompact (adelK n F : Set G))
    {S : Set V} (hs : IsCompact S) :
    ∃ d, ∀ J, ∃ C, 0 < C ∧ ∀ i, ∀ v ∈ S,
      GlobalDecayEstimate (fun g => L i g v) d J C := by
  obtain ⟨d, hd⟩ := h.growth
  refine ⟨d, fun J => ?_⟩
  obtain ⟨T, ht, ht'⟩ := (h.boost hc).pow (fun _ => (R_pos _).le) J _
    (((hk.image continuous_arch).prod hs).image h.cont)
  obtain ⟨C, hc, he⟩ := hd _ ht
  refine ⟨C, hc, fun i v hv a k => ?_⟩
  let p : Point F n ι := ⟨i, a, ⟨_, finite_adelK k⟩, (finite k.val).property⟩
  obtain ⟨z, hz, hpay⟩ := ht' p (ρ (MGL.arch k.val) v)
    ⟨(_, v), ⟨Set.mem_image_of_mem _ k.property, hv⟩, rfl⟩
  have eq : L i (diag a * k.val) v = atPoint L p (ρ (MGL.arch k.val) v) := by
    change _ = L i (diag a * (finite k.val).val) _
    rw [h.arch, mul_assoc, ← (commute_ofArch _ (finite k.val).property).eq, ofArch_mul_finite]
  dsimp only
  rw [eq]
  refine hpay.trans ((he i _ z hz).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (height_pos _).le ?_ _) hc.le))
  refine (Geometry.height_mul ..).trans ?_
  rw [height_of_mem_adelK p.k.property, mul_one]
  exact height_le _

end RapidData
end OAI.NumberTheory.Langlands.MGL.TW
