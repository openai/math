module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Stages
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveWeak

/-! # Tones

Weight-two forms, varying level. Closely parallels
`OAI.NumberTheory.Transcendence.MixedTate.Modular.Slash` but allowing noncuspidal.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open CongruenceSubgroup ModularForm UpperHalfPlane MatrixGroups
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open scoped Manifold

structure InTune (f : ℍ → ℂ) : Prop where
  holo : MDiff f
  bdd : Bounded 2 f
  level : ∃ N : ℕ, NeZero N ∧ InvAt 2 Γ(N) f

variable {N : ℕ}

namespace InTune
variable {f g : ℍ → ℂ}

theorem of_gamma [NeZero N] (f : ModularForm Γ(N) 2) : InTune f :=
  ⟨f.holo', bounded f, N, inferInstance, fixed f⟩

theorem zero : InTune 0 :=
  of_gamma (N := 1) 0

theorem add (hf : InTune f) (hg : InTune g) : InTune (f + g) := by
  obtain ⟨M, hM, hi⟩ := hf.level
  obtain ⟨N, hN, hj⟩ := hg.level
  exact of_gamma (N := M*N) <|
    bundle (hi.mono (gamma_le (dvd_mul_right ..))) hf.holo hf.bdd +
    bundle (hj.mono (gamma_le (dvd_mul_left ..))) hg.holo hg.bdd

theorem smul (hf : InTune f) (c : ℂ) : InTune (c • f) := by
  obtain ⟨M, hM, hi⟩ := hf.level
  exact of_gamma (c • bundle hi hf.holo hf.bdd)

open ConjAct
open scoped Pointwise in
theorem slash (hf : InTune f) (g : G) : InTune (f ∣[(2:ℤ)] g) := by
  -- As in Modular.Global.slash.
  obtain ⟨M, hM, hi⟩ := hf.level
  obtain ⟨N, hN, d⟩ := exists_deeper M g
  have ar : (toConjAct (toReal g)⁻¹ • (Γ(M) : Subgroup (GL (Fin 2) ℝ))).IsArithmetic := by
    rw [← map_inv]
    exact Subgroup.IsArithmetic.conj _ g⁻¹
  let f' := ModularForm.translate (bundle hi hf.holo hf.bdd) (toReal g)
  exact ⟨f'.holo', bounded f', N, hN, hi.slash d⟩

def space : Submodule ℂ (ℍ → ℂ) where
  carrier := { f | InTune f }
  zero_mem' := zero
  add_mem' := add
  smul_mem' c _ h := smul h c

end InTune

def Tone : Type := InTune.space

namespace Tone

instance : AddCommGroup Tone := inferInstanceAs (AddCommGroup InTune.space)
instance : Module ℂ Tone := inferInstanceAs (Module ℂ InTune.space)

def val : Tone →ₗ[ℂ] (ℍ → ℂ) := InTune.space.subtype

theorem val_inj : Function.Injective val := InTune.space.subtype_injective

theorem tuned (f : Tone) : InTune f.val := f.2

def slash (f : Tone) (g : G) : Tone := ⟨_, f.tuned.slash g⟩

@[simp] theorem val_slash (f : Tone) (g : G) :
    val (slash f g) = f.val ∣[(2:ℤ)] g := rfl

variable {Γ : Subgroup SL(2, ℤ)} {f g : Tone}

abbrev At (f : Tone) (Γ : Subgroup SL(2, ℤ)) : Prop := InvAt 2 Γ f.val

def form (f : Tone) (hf : f.At Γ) : ModularForm Γ 2 := bundle hf f.tuned.holo f.tuned.bdd

@[simp] theorem coe_form (hf : f.At Γ) : ⇑(f.form hf) = f.val := rfl

theorem level (f : Tone) : ∃ N : ℕ, NeZero N ∧ f.At Γ(N) := f.tuned.level

theorem at_zero : (0 : Tone).At Γ := InvAt.zero
theorem At.add (hf : f.At Γ) (hg : g.At Γ) : (f+g).At Γ := InvAt.add hf hg
theorem At.sub (hf : f.At Γ) (hg : g.At Γ) : (f-g).At Γ := InvAt.sub hf hg
theorem At.smul (hf : f.At Γ) (c : ℂ) : (c • f).At Γ := InvAt.smul hf c

def ofGamma [NeZero N] (f : ModularForm Γ(N) 2) : Tone := ⟨_, InTune.of_gamma f⟩

theorem at_ofGamma [NeZero N] (f : ModularForm Γ(N) 2) :
    (ofGamma f).At Γ(N) := fixed f

theorem ofForm [NeZero N] {Γ : Subgroup SL(2, ℤ)}
    [(Γ : Subgroup (GL (Fin 2) ℝ)).IsArithmetic]
    (hi : Γ(N) ≤ Γ) (f : ModularForm Γ 2) :
    ∃ t : Tone, t.val = f ∧ t.At Γ :=
  ⟨⟨f, f.holo', bounded f, N, inferInstance, (fixed f).mono hi⟩, rfl, fixed f⟩

def Cusp (f : Tone) : Prop := Global 2 f.val

namespace Cusp

theorem zero : (0 : Tone).Cusp := Global.zero
theorem add (hf : f.Cusp) (hg : g.Cusp) : (f+g).Cusp := Global.add hf hg
theorem sub (hf : f.Cusp) (hg : g.Cusp) : (f-g).Cusp := Global.sub hf hg
theorem smul (hf : f.Cusp) (c : ℂ) : (c • f).Cusp := Global.smul hf c
theorem slash (hf : f.Cusp) (g : G) : (f.slash g).Cusp := Global.slash hf g

end Cusp

def cuspSpace : Submodule ℂ Tone where
  carrier := {f | f.Cusp}
  zero_mem' := Cusp.zero
  add_mem' := Cusp.add
  smul_mem' c _ h := Cusp.smul h c

def cuspForm (f : Tone) (hf : f.At Γ) (hc : f.Cusp) : CuspForm Γ 2 :=
  Global.bundle hc hf

@[simp] theorem coe_cuspForm (hf : f.At Γ) (hc : f.Cusp) :
    ⇑(f.cuspForm hf hc) = f.val := rfl

theorem cusp_iff : f.Cusp ↔ Decays 2 f.val := by
  obtain ⟨N, hN, hi⟩ := f.level
  exact ⟨fun hc => decays (f.cuspForm hi hc),
    fun hd => of_gamma (bundleCusp hi f.tuned.holo hd)⟩

theorem Cusp.infty (hf : f.Cusp) : IsZeroAtImInfty f.val := by
  simpa using cusp_iff.mp hf 1

open Filter Topology

theorem tends (f : Tone) : Tendsto f.val atImInfty (𝓝 (valueAtInfty f.val)) := by
  obtain ⟨N, hN, hi⟩ := f.level
  obtain ⟨c, hc, h⟩ := ModularFormClass.exp_decay_sub_atImInfty' (f.form hi)
  rw [coe_form] at h
  have hτ : Tendsto UpperHalfPlane.im atImInfty atTop := tendsto_comap
  have hz := h.trans_tendsto <| Real.tendsto_exp_atBot.comp <|
    hτ.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
  simpa using hz.add_const (valueAtInfty f.val)

def lim : Tone →ₗ[ℂ] ℂ where
  toFun f := valueAtInfty f.val
  map_add' f g := tendsto_nhds_unique (tends (f+g)) (f.tends.add g.tends)
  map_smul' c f := tendsto_nhds_unique (tends (c • f)) (f.tends.const_smul c)

theorem zeroAt_iff : IsZeroAtImInfty f.val ↔ lim f = 0 :=
  ⟨fun h => h.valueAtInfty_eq_zero,
    fun h => (show Tendsto f.val atImInfty (𝓝 0) by rw [← h]; exact f.tends)⟩

theorem lim_slash_B (f : Tone) {a d : ℚ} (h : 0 < a * d) (b : ℚ) :
    lim (f.slash (Bmat a b d)) = lim f * a / d := by
  refine tendsto_nhds_unique (tends _) ?_
  simp only [val_slash]
  have hz : (toReal (Bmat a b d)).val 1 0 = 0 := by
    rw [toReal_apply, val_B h]; simp
  refine (((f.tends.comp (tendsto_smul_atImInfty hz)).mul_const _).div_const _).congr ?_
  intro z
  rw [slash_B h, Function.comp_apply, show (2:ℤ)-1 = 1 by rfl, zpow_one]

end Tone
end OAI.NumberTheory.RankCircuits.XL.Classic
