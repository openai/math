module

public import OAI.NumberTheory.Langlands.RS.IntegralFactorization.IntegralFactorAPI
public import OAI.NumberTheory.Langlands.RS.IntegralFE
public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs
public import OAI.NumberTheory.Langlands.Place.WithInfinite
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# Euler integral and analytic continuation

Here we assemble the forward Euler factorization, weak functional equation
and (in equal rank) transfer of pole bounds,
given a global and finitely many local meromorphic continuations and
a uniform matching on a right half-plane for all good places.
-/

@[expose] public section

open MeasureTheory Filter

namespace OAI.NumberTheory.Langlands.RS

open MGL

variable {F : Type} [Field F] [NumberField F] {m : ℕ}
variable (b : Balanced)
  (W : MGL (b.rank m) (Adele F) → ℂ) (W' : MGL m (Adele F) → ℂ)
  (w : ∀ v : Place F, MGL (b.rank m) v.Comp → ℂ)
  (w' : ∀ v : Place F, MGL m v.Comp → ℂ)
  (Φ : ∀ v : Place F, (Fin m → v.Comp) → ℂ)
  (c c' : ℂ) (S : Finset (FinPlace F)) (D : EulerData F)

local notation "right" => comap Complex.re atTop
local notation "bad" => Place.withInfinite S

structure EulerInput : Prop where
  first : Factored W w c
  second : Factored W' w' c'
  wh (v : Place F) : ∃ ψ : AddCharacter v.Comp,
    ψ.IsWhittaker (w v) ∧ ψ⁻¹.IsWhittaker (w' v)
  sb : IsPureSB Φ

local notation:max "Iv " v:arg => bIntegral b (unipLocalQ m (Place.Comp v)) (w v) (w' v) (Φ v)

/-- Local matching at good places, with growth included. Euler factors omitted on S. -/
structure MatchesAway : Prop where
  growth : ∃ σ, D.HasGrowth σ
  empty : ∀ v ∈ S, D.roots v = 0
  value : ∀ᶠ s in right, ∀ v ∉ S, Iv (Place.finite v) s = D.localFinite v s

def MatchesBad (I : Place F → Mer) : Prop :=
  ∀ v ∈ bad, IsIntegral b (unipLocalQ m v.Comp) (w v) (w' v) (Φ v) (I v)

variable {b W W' w w' Φ c c' S D}

private theorem hasProd_place {f : Place F → ℂ} {g : FinPlace F → ℂ} {z}
    (he : ∀ v ∉ S, f (.finite v) = g v) (hS : ∀ v ∈ S, g v = 1)
    (hg : HasProd g z) :
    HasProd f ((∏ v ∈ bad, f v) * z) := by
  classical
  let g' : Place F → ℂ
    | .finite v => g v
    | .infinite _ => 1
  have hg' : HasProd g' z := by
    refine (Function.Injective.hasProd_iff (g := Place.finite) ?_ ?_).mp hg
    · intro _ _ h; cases h; rfl
    · rintro (v|v) hv
      · exact (hv ⟨v, rfl⟩).elim
      · rfl
  have hi : HasProd (fun v => if v ∈ bad then f v else 1) (∏ v ∈ bad, f v) := by
    let h v := if v ∈ bad then f v else 1
    rw [show ∏ v ∈ bad, f v = ∏ v ∈ bad, h v from
      Finset.prod_congr rfl (fun _ hv => (ite_eq_left hv).symm)]
    exact hasProd_prod_of_ne_finset_one (fun _ hv => ite_eq_right hv)
  convert hi.mul hg' using 1
  funext v
  cases v with
  | finite v =>
    by_cases hv : v ∈ S
    · simp [hv, g', hS v hv]
    · simp [hv, g', he v hv]
  | infinite => simp [g']

open Topology

private theorem continuation_aux {σ : ℝ} (hg : D.HasGrowth σ) {Z M : Mer}
    (hn : M ≠ 0) (he : ∀ᶠ s in right, Z s = M s * D.eulerProduct s) :
    D.HasContinuation := by
  obtain ⟨s, hs, he⟩ := he
  obtain ⟨x,hx⟩ := eventually_atTop.mp hs
  obtain ⟨y,hy⟩ := exists_gt (max x (σ+1))
  have hy' := (max_lt_iff.mp hy).2
  have hb : ∀ᶠ z in 𝓝[≠] (y : ℂ), max x (σ+1) < Complex.re z :=
    eventually_nhdsWithin_of_eventually_nhds
      (Complex.continuous_re.continuousAt.eventually
        (lt_mem_nhds (show _ < (y : ℂ).re by simpa only [Complex.ofReal_re] using hy)))
  have hp : ∀ᶠ z in 𝓝[≠] (y : ℂ), (Z / M) z = D.eulerProduct z ∧ (Z / M) z ≠ 0 := by
    filter_upwards [hb, Mer.eventually_ne_zero hn (y : ℂ)] with z hz hne
    obtain ⟨hz,hz'⟩ := max_lt_iff.mp hz
    rw [Mer.div_apply _ hne, he (hx _ hz.le), mul_div_cancel_left₀ _ hne]
    exact ⟨rfl,hg.eulerProduct_ne_zero hz'⟩
  have hn' : Z / M ≠ 0 := by
    obtain ⟨z,-,hz⟩ := hp.exists
    rintro h
    rw [h] at hz
    exact hz rfl
  exact ⟨.ofMer _ hn', EulerData.continues_of_eventuallyEq hg
    (by simpa using hy') (hp.mono (fun _ h => h.1))⟩

namespace EulerInput

variable [IntegralFactorization F] {Z : Mer} {I : Place F → Mer}
  (h : EulerInput b W W' w w' Φ c c')
  (hZ : IsIntegral b (unipAdelQ m F) W W' (Adele.tensor Φ) Z)
  (hD : MatchesAway b w w' Φ S D)

include h hZ hD

theorem eventually_eq :
    ∀ᶠ s in right, Z s = c * c' * (∏ v ∈ bad, Iv v s) * D.eulerProduct s := by
  obtain ⟨σ,hσ⟩ := hD.growth
  choose ψ hw hw' using h.wh
  filter_upwards [hZ, hD.value, tendsto_comap.eventually (eventually_gt_atTop (σ+1))]
    with s hs hv hσs
  rw [hs.2.2, mul_assoc (c*c')]
  exact IntegralFactorization.eq b h.first h.second hw hw' h.sb hs.1
    (hasProd_place hv (fun v hv => by simp [EulerData.localFinite, hD.empty v hv]) (hσ.hasProd hσs))

variable (hI : MatchesBad b w w' Φ S I)

include hI

local notation "M" => Mer.const (c * c') * ∏ v ∈ bad, I v

private theorem eventually_mer :
    ∀ᶠ s in right, Z s = (M) s * D.eulerProduct s := by
  have hs : ∀ᶠ s in right, ∀ v ∈ bad, I v ∈ Mer.Reg s ∧ I v s = Iv v s :=
    (eventually_all_finset _).mpr (fun v hv => (hI v hv).mono (fun _ h => h.2))
  filter_upwards [h.eventually_eq hZ hD, hs] with s hZs hs
  have reg v hv := (hs v hv).1
  rw [hZs, Mer.mul_apply_reg (Mer.const_mem_Reg ..) ((Mer.Reg s).prod_mem reg),
    Mer.prod_apply reg, Finset.prod_congr rfl (fun v hv => (hs v hv).2)]
  rfl

theorem factor (hc : D.HasContinuation) : Z = (M) * D.L.val := by
  apply Mer.ext_right
  filter_upwards [h.eventually_mer hZ hD hI, hc.eventuallyEq, hc.eventually_L_ne_zero]
    with s hs he hn
  rw [Mer.mul_apply_right]
  · rw [hs, ← he]
    rfl
  exact hn

theorem continuation (hc : c * c' ≠ 0) (hn : ∀ v ∈ bad, I v ≠ 0) :
    D.HasContinuation := by
  obtain ⟨_,hg⟩ := hD.growth
  refine continuation_aux hg ?_ (h.eventually_mer hZ hD hI)
  exact mul_ne_zero (by simpa using hc) (Finset.prod_ne_zero_iff.mpr hn)

end EulerInput

/-- A weak functional equation at exceptional set S.
Here γ should include all local signs (which should cancel in product). -/
structure WeakAt (S : Finset (FinPlace F)) (D E : EulerData F)
    (γ : Place F → MerUnits) : Prop where
  left : D.HasContinuation
  rightCont : E.HasContinuation
  eqn : D.L = E.L.reflect 1 * ∏ v ∈ Place.withInfinite S, γ v

variable [IntegralFactorization F]

/-- The local term for a finite L-function. -/
noncomputable def _root_.OAI.NumberTheory.Langlands.EulerData.unarch (D : EulerData F) : Place F → MerUnits
  | .finite v => D.localFinite v
  | .infinite _ => 1

/-- Assemble weak FE by global and local FE; in equal rank also
pass poles (with multiplicity) of the finite L-function up
to poles of a global integral, by well-chosen local tests. -/
theorem EulerInput.weak
    (h : EulerInput b W W' w w' Φ c c')
    (hc : c * c' ≠ 0)
    {Φ' : ∀ v : Place F, (Fin m → v.Comp) → ℂ}
    (h' : EulerInput b (tilde W) (tilde W') (fun v => tilde (w v))
      (fun v => tilde (w' v)) Φ' c c')
    {E : EulerData F} {γ : Place F → MerUnits}
    (hD : MatchesAway b w w' Φ S (D.omit S))
    (hE : MatchesAway b (fun v => tilde (w v)) (fun v => tilde (w' v)) Φ' S (E.omit S))
    {Z : Mer} (hg : IsFEPair b (unipAdelQ m F) W W' (Adele.tensor Φ) (Adele.tensor Φ') 1 Z)
    (s : ℂ)
    (hl : ∀ v ∈ bad, ∃ I : MerUnits, (b = .equal → I.ord s ≤ (D.unarch v).ord s) ∧
      IsFEPair b (unipLocalQ m v.Comp) (w v) (w' v) (Φ v) (Φ' v) (γ v) I) :
    WeakAt S (D.omit S) (E.omit S) γ ∧
      (b = .equal → meromorphicOrderAt Z s ≤ D.L.ord s) := by
  obtain ⟨hZ,hZ'⟩ := hg
  rw [one_mul] at hZ'
  choose! I hi hI using hl
  have hb : MatchesBad b w w' Φ S (fun v => (I v).val) := fun v hv => (hI v hv).1
  let I' v := Mer.reflect 1 ((γ v).val * (I v).val)
  have hb' : MatchesBad b (fun v => tilde (w v)) (fun v => tilde (w' v)) Φ' S I' :=
    fun v hv => (hI v hv).2
  have hn' (v) (_ : v ∈ bad) : I' v ≠ 0 :=
    (map_ne_zero (Mer.reflect 1)).mpr (mul_ne_zero (γ v).val_ne_zero (I v).val_ne_zero)
  have hd := h.continuation hZ hD hb hc fun v _ => (I v).val_ne_zero
  have he := h'.continuation hZ' hE hb' hc hn'
  have hf := h.factor hZ hD hb hd
  constructor
  · refine ⟨hd,he,MerUnits.val_injective ?_⟩
    rw [map_mul, map_prod, MerUnits.val_reflect]
    have hn : Mer.const (c * c') * (∏ v ∈ bad, (I v).val) ≠ 0 :=
      mul_ne_zero (by simpa using hc)
        (Finset.prod_ne_zero_iff.mpr fun v _ => (I v).val_ne_zero)
    apply mul_left_cancel₀ hn
    rw [← hf]
    have hback := congrArg (Mer.reflect 1) (h'.factor hZ' hE hb' he)
    have hh (v) : Mer.reflect 1 (I' v) = (γ v).val * (I v).val := by simp [I']
    rw [Mer.reflect_reflect, sub_self, Mer.translate_zero, map_mul, map_mul, map_prod,
      Mer.reflect_const] at hback
    simp_rw [hh, Finset.prod_mul_distrib] at hback
    rw [hback]
    ac_rfl
  · intro heq
    have fac : Z = (MerUnits.const (Units.mk0 _ hc) * (∏ v ∈ bad, I v) * (D.omit S).L).val := by
      rw [map_mul, map_mul, map_prod, MerUnits.val_const]
      exact hf
    have prod : ∏ v ∈ S, D.localFinite v = ∏ v ∈ bad, D.unarch v := by
      simp [Place.prod_withInfinite, EulerData.unarch]
    have ordle : (∏ v ∈ bad, I v).ord s ≤ (∏ v ∈ bad, D.unarch v).ord s := by
      rw [MerUnits.ord_prod, MerUnits.ord_prod]
      exact Finset.sum_le_sum (fun v hv => hi v hv heq)
    have ord (f : MerUnits) : meromorphicOrderAt f.val s = f.ord s :=
      f.meromorphicOrderAt_eq s
    rw [fac, ord, MerUnits.ord_mul, MerUnits.ord_mul, MerUnits.ord_const,
      (hd.of_omit S).L_omit, prod, MerUnits.ord_div]
    apply WithTop.coe_le_coe.mpr
    omega

end OAI.NumberTheory.Langlands.RS
