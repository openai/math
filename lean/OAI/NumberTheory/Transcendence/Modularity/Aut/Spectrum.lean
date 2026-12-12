module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packets
public import OAI.NumberTheory.Transcendence.Modularity.Aut.BridgeAPI
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalAdOp
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmProduct
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmUnitary
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmFactor
import OAI.NumberTheory.Transcendence.Modularity.Aut.GFinite
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Exclusion

/-!
# From classical newforms to spectrum

First half of Packets. Main points:

* The condition of having specified T,S eigenvalues as germs (all but finitely many
  primes) defines a subrepresentation. Classical strong multiplicity one separates
  the newforms by such germs.
* Every simple sub in holomorphic adelic cusp forms of weight at least two contains
  a classical newform: its local factors are generic by Fourier expansion. Thus
  have vectors of K1-level, so globally we have K1-level and can apply Bridge.extract.
* Hence, using semisimplicity, newform-generated spaces are irreducible and
  exhibit the full decomposition.
* The classical level reads off local K1-levels. Good eigenvalues.

-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)
open Filter

namespace GLAd

variable {B : Type*} [CommRing B] {π : Rep B GLAd}

def eventualEig (hp : π.IsSmooth) (a b : Primes → B) : π.Sub where
  toSubmodule := {
    carrier := {x | ∀ᶠ q in cofinite, opT π q x = a q • x ∧ opS π q x = b q • x}
    zero_mem' := by simp
    add_mem' := fun hx hy => by
      simp only [Set.mem_ofPred] at *
      filter_upwards [hx, hy] with q vx vy
      simp [vx, vy]
    smul_mem' := fun c x hx => by
      simp only [Set.mem_ofPred] at *
      filter_upwards [hx] with q vx
      simp only [map_smul, vx, smul_comm c, and_self]
  }
  apply_mem_toSubmodule g x hx := by
    -- Smoothness lets us truncate the translation; away from the truncation
    -- it commutes with both local operators.
    obtain ⟨s, hs⟩ := ((R.tendsto_mask _ g).eventually
      ((IsLocallyConstant.iff_eventually_eq _).mp (hp.lc x) g)).exists
    let y := R.mask GLq.K s g
    rw [← show π.ρ y x = π.ρ g x from hs]
    filter_upwards [hx, s.finite_toSet.eventually_cofinite_notMem] with q vx hq
    have hy : y q = 1 := (R.mask_apply ..).trans (ite_eq_right hq)
    rw [show opT π q (π.ρ y x) = π.ρ y (opT π q x) from
      LinearMap.congr_fun (commute_opT _ _ hy).eq _,
      opS_comm_ρ, vx.1, vx.2, map_smul, map_smul]
    exact ⟨rfl,rfl⟩

theorem mem_eventualEig (hp : π.IsSmooth) (a b : Primes → B) (x : π) :
    x ∈ eventualEig hp a b ↔
      ∀ᶠ q in cofinite, opT π q x = a q • x ∧ opS π q x = b q • x := Iff.rfl

end GLAd

namespace Spectrum

open GLq

variable {m : ℕ} (f : NF m)

theorem strong (g : NF m)
    (h : ∀ᶠ q in cofinite, f.T q = g.T q ∧ f.S q = g.S q) : f = g := by
  refine MixedTate.Modular.Weight.strong f g ?_
  obtain ⟨b,hb⟩ := ((eventually_cofinite.mp h).image (fun q => q.val)).bddAbove
  filter_upwards [eventually_gt_atTop b] with p hp
  intro hp'
  let q : Primes := ⟨p,hp'⟩
  have H : f.T q = g.T q ∧ f.S q = g.S q :=
    by_contra fun e => hp.not_ge (hb ⟨q, e, rfl⟩)
  exact ⟨H.1, mul_left_cancel₀ (pow_ne_zero m (Nat.cast_ne_zero.mpr hp'.ne_zero)) H.2⟩

section

variable [Bridge]

theorem ss (k : ℕ) : (A.rep k).IsSS := by
  obtain ⟨B,hn,he⟩ := Bridge.unitary k
  exact (Bridge.adm k).ss_form B hn fun g => ⟨_, he g⟩

theorem vec_ne : f.vec ≠ 0 := fun h => by simpa [h] using Bridge.W_vec f

theorem glVec_ne : f.glVec ≠ 0 := fun h =>
  vec_ne f (by rw [← f.incl_glVec, h, map_zero])

open GLAd in
theorem space_eventual {x} (hx : x ∈ f.space) : ∀ᶠ q in cofinite,
    opT (A.rep (m+2)) q x = f.T q • x ∧ opS (A.rep (m+2)) q x = f.S q • x := by
  rw [← mem_eventualEig (Bridge.adm _).smooth]
  refine f.space_le ?_ hx
  rw [mem_eventualEig]
  exact f.good_cofinite.mono fun q h => ⟨Bridge.vec_T f q h, Bridge.vec_S f q h⟩

theorem space_inj (g : NF m) (h : g.vec ∈ f.space) : g = f := by
  apply strong
  filter_upwards [space_eventual f h, space_eventual g g.vec_mem] with q h₁ h₂
  exact ⟨smul_left_injective ℂ (vec_ne g) (h₂.1.symm.trans h₁.1),
    smul_left_injective ℂ (vec_ne g) (h₂.2.symm.trans h₁.2)⟩

end

section

open GLAd
variable {B : Type*} [CommRing B] {π σ : Rep B GLAd}
  (F : π.Hom' σ) (q : Primes) (x : π)

theorem _root_.Rep.Hom'.map_opT :
    F (opT π q x) = opT σ q (F x) := GLAd.map_opT _ _ _ _ _ fun _ => F.map_ρ ..

theorem _root_.Rep.Hom'.map_opS :
    F (opS π q x) = opS σ q (F x) := GLAd.map_opS _ _ _ _ _ fun _ => F.map_ρ ..

theorem _root_.Rep.Hom'.map_opU :
    F (opU π q x) = opU σ q (F x) := GLAd.map_opU _ _ _ _ _ fun _ => F.map_ρ ..

end

section

open GLAd

variable [Bridge]

theorem gl_eventual (x : f.gl) : ∀ᶠ q in cofinite,
    opT f.gl q x = f.T q • x ∧ opS f.gl q x = f.S q • x := by
  filter_upwards [space_eventual f (x := f.incl x) x.property] with q hx
  refine ⟨f.incl_injective ?_, f.incl_injective ?_⟩
  · rw [f.incl.map_opT, hx.1, map_smul]
  · rw [f.incl.map_opS, hx.2, map_smul]

theorem gl_inj (g : NF m) (h : f.gl.IsEquiv g.gl) : f = g := by
  obtain ⟨e⟩ := h
  let y := e.hom' f.glVec
  have iny := smul_left_injective ℂ (show y ≠ 0 from
    (map_ne_zero_iff e e.injective).mpr (glVec_ne f))
  apply strong
  filter_upwards [gl_eventual f f.glVec, gl_eventual g y] with q hx hy
  refine ⟨iny ?_, iny ?_⟩ <;> beta_reduce
  · rw [← hy.1, ← e.hom'.map_opT, hx.1, map_smul]
  · rw [← hy.2, ← e.hom'.map_opS, hx.2, map_smul]

end

theorem generic_factor [Bridge] {k : ℕ} {V : (A.rep k).Sub} [Nontrivial V.rep]
    {q : Primes} {σ} (h : V.rep.HasFactor (GLAd.single q) σ) : Generic σ := by
  refine ⟨h.ai, ?_⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : V.rep)
  obtain ⟨g, hg⟩ := not_forall.mp (mt (Bridge.W_detect u.val)
    (fun e => hu (Subtype.ext e)))
  let v := V.rep.ρ g u
  have hv : A.W k v.val ≠ 0 := hg
  obtain ⟨x,hx⟩ := NormedField.exists_lt_norm ℚ_[q] 1
  use x
  by_contra! he
  have fixed : V.rep.ρ (GLAd.single q (n q x)) v = v :=
    h.ext fun F => (F.map_ρ (n q x) v).trans (he _)
  have fixed' : (A.rep k).ρ (GLAd.n (Af.single q x)) v.val = v.val := by
    rw [GLAd.n_single]
    exact congrArg V.subtype fixed
  have ww := Bridge.W_n v.val Af.ψ Af.lc_ψ.continuous
    (fun x => by rw [Af.ψ_rat]; simp) (Af.single q x)
  rw [fixed', ψ_single] at ww
  exact hx.not_ge ((ψ_one q x).mp (mul_right_cancel₀ hv (ww.symm.trans (one_mul _).symm)))

theorem level_exists (a : Primes → ℕ) (h : ∀ᶠ q in cofinite, a q = 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ q : Primes, N.factorization q = a q := by
  let s := (eventually_cofinite.mp h).toFinset
  refine ⟨∏ q ∈ s, q.val ^ a q, Finset.prod_pos (fun q _ => pow_pos q.2.pos _), fun q => ?_⟩
  rw [Nat.factorization_prod (fun r _ => pow_ne_zero _ r.2.ne_zero),
    Finsupp.finsetSum_apply, Finset.sum_eq_single q]
  · rw [q.2.factorization_pow, Finsupp.single_eq_same]
  · intro r _ hr
    rw [r.2.factorization_pow, Finsupp.single_eq_of_ne]
    exact mt Subtype.ext hr.symm
  · intro hx
    have : a q = 0 := by simpa [s] using hx
    simp [this]

theorem has_level [ProductTheory] {π : Rep.{0} ℂ GLAd} (h : π.IsAI)
    {σ : ∀ q, Rep.{0} ℂ (GLq q)}
    (hf : ∀ q, π.HasFactor (GLAd.single q) (σ q)) (N : ℕ) :
    π.Fixed (GLAd.K1 N) ≠ ⊥ ↔
      ∀ q, (σ q).Fixed (K1 q (N.factorization q)) ≠ ⊥ :=
  h.fixed_box_ne_bot co_K hf (fun _ => co_K1 ..)
    ((eventually_factorization N).mono fun _ h => by simp [h])

variable [Bridge] [ProductTheory] [Levels]

theorem simple_extract (V : (A.rep (m+2)).Sub) (hV : V.rep.IsIrred) :
    ∃ g : NF m, g.vec ∈ V ∧
      ∀ q a, (V.rep.factor (GLAd.single q)).Fixed (K1 q a) ≠ ⊥ →
        g.level.factorization q ≤ a := by
  classical
  let σ q := V.rep.factor (GLAd.single q)
  have hai : V.rep.IsAI := ⟨(Bridge.adm _).sub V, hV⟩
  have := hai.nontrivial
  have hf (q) : V.rep.HasFactor (GLAd.single q) (σ q) := hai.hasFactor_single co_K q
  have hl q := Levels.kOne_exists (generic_factor (hf q))
  obtain ⟨N,hN,ex⟩ := level_exists (fun q => Nat.find (hl q)) (by
    filter_upwards [hai.eventually_spherical_line co_K hf] with q hq
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (hl q) (by
      rw [K1_zero]
      intro e
      change Module.finrank ℂ ((σ q).Fixed (K q)) = 1 at hq
      rw [e] at hq
      simp at hq)))
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((has_level hai hf N).mpr fun q => (ex q).symm ▸ Nat.find_spec (hl q))
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨g,d,hg⟩ := Bridge.extract V N v.val (fun e => hn (Subtype.ext e)) v.property
    (V.mem_Fixed.mp hv)
  refine ⟨g,hg,fun q a ha => le_trans
    ((Nat.factorization_le_iff_dvd g.positive.ne' hN.ne').mpr d q) ?_⟩
  rw [ex q]
  exact Nat.find_min' _ ha

omit [ProductTheory] [Levels] in
theorem space_ne : f.space ≠ ⊥ := fun e =>
  vec_ne f (Subrepresentation.mem_bot.mp (e ▸ f.vec_mem))

theorem simple_eq (V : (A.rep (m+2)).Sub) (hV : V.rep.IsIrred) :
    ∃ g : NF m, g.space = V := by
  obtain ⟨g,hg,-⟩ := simple_extract V hV
  exact ⟨g, ((V.irred_iff_isAtom.mp hV).le_iff.mp
    (g.space_le hg)).resolve_left (space_ne g)⟩

theorem gl_ai : f.gl.IsAI := by
  let V : (A.rep (m+2)).Sub := f.space
  have := V.nontrivial_iff.mpr (space_ne f)
  obtain ⟨W,hW⟩ := ((ss _).sub V).exists_sub
  let i := V.subtype.comp' W.subtype
  have hi : Function.Injective i := V.subtype_injective.comp W.subtype_injective
  have hs := hW.of_isEquiv ⟨i.equivRange hi⟩
  obtain ⟨g,e⟩ := simple_eq _ hs
  obtain ⟨v,hv⟩ := i.mem_range' g.vec |>.mp (e ▸ g.vec_mem)
  have : g = f := space_inj f g (hv ▸ v.val.property)
  subst g
  refine ⟨(Bridge.adm _).sub V, ?_⟩
  change V.rep.IsIrred
  rw [show V = _ from e]
  exact hs

theorem decomp (m : ℕ) [DecidableEq (NF m)] :
    Function.Bijective (Rep.dsumLift (A.parts m) (fun f => f.incl)) := by
  constructor
  · intro x y e
    refine Rep.dsum_ext _ fun f => ?_
    obtain ⟨p,hp⟩ := (ss _).retract f.incl f.incl_injective
    suffices ∀ z, p (Rep.dsumLift (A.parts m) (fun f => f.incl) z) =
        Rep.dsumProj (A.parts m) f z by rw [← this, ← this, e]
    intro z
    induction z using Rep.dsum_induction with
    | zero => simp
    | add => simp_all only [map_add]
    | single g v =>
      rw [Rep.dsumLift_In]
      rcases eq_or_ne g f with rfl|hne
      · rw [Rep.dsumProj_In, hp v]
      rw [Rep.dsumProj_In_of_ne _ hne.symm]
      change (p.comp' g.incl) v = 0
      rw [(gl_ai g).irred.eq_zero (gl_ai f).irred (mt (gl_inj g f) hne) (p.comp' g.incl)]
      rfl
  · rw [Rep.surjective_dsumLift_iff]
    refine top_unique ?_
    rw [← (ss _).span]
    refine iSup_le fun V => iSup_le fun hV => ?_
    obtain ⟨f,rfl⟩ := simple_eq V hV
    exact le_iSup_of_le f (Rep.Sub.range'_subtype f.space).ge

theorem twisted_decomp (m i : ℕ) [DecidableEq (NF m)] :
    Function.Bijective
      (Rep.dsumLift (π := A.twisted (m+2) i) (A.twistedParts m i)
        (fun f => (Entry.mk m i f).incl)) :=
  decomp m

theorem hasFactor (q : Primes) :
    f.gl.HasFactor (GLAd.single q) (f.loc q) :=
  (gl_ai f).hasFactor_single co_K q

theorem generic (q : Primes) : Generic (f.loc q) := by
  let V : (A.rep (m+2)).Sub := f.space
  have : Nontrivial V.rep := (gl_ai f).nontrivial
  exact generic_factor (V := V) (hasFactor f q)

omit [ProductTheory] [Levels] in
theorem glVec_fixed : f.glVec ∈ f.gl.Fixed (GLAd.K1 f.level) :=
  (Rep.Sub.mem_Fixed f.space).mpr (Bridge.vec_fixed f)

theorem kOne_iff (q : Primes) (a : ℕ) :
    (f.loc q).Fixed (K1 q a) ≠ ⊥ ↔ f.level.factorization q ≤ a := by
  obtain ⟨g,hg,h⟩ := simple_extract f.space (gl_ai f).irred
  obtain rfl : f = g := (space_inj f g hg).symm
  refine ⟨h q a, fun ha => ?_⟩
  have hfix : f.gl.Fixed (GLAd.K1 f.level) ≠ ⊥ :=
    fun e => glVec_ne f (Submodule.mem_bot _ |>.mp (e ▸ glVec_fixed f))
  exact ne_bot_of_le_ne_bot
    ((has_level (gl_ai f) (hasFactor f) f.level).mp hfix q)
    ((f.loc q).Fixed_anti (K1_anti q ha))

omit [Bridge] [ProductTheory] [Levels] in
theorem good_iff_fact (q : Primes) : f.Good q ↔ f.level.factorization q = 0 := by
  simp [MixedTate.Modular.Weight.Newform.Good, q.2, q.2.ne_one, f.positive.ne']

theorem good_iff (q : Primes) :
    f.Good q ↔ (f.loc q).Fixed (K q) ≠ ⊥ := by
  rw [good_iff_fact, ← K1_zero, kOne_iff, Nat.le_zero]

omit [ProductTheory] [Levels] in
theorem glVec_fixed_q (q) :
    f.glVec ∈ GLAd.fixedAt f.gl (K1 q (f.level.factorization q)) :=
  GLAd.fixed_le_fixedAt _ (fun _ hx => (GLAd.single_mem_K1 ..).mpr hx) (glVec_fixed f)

end Spectrum

namespace Spectrum

open GLq

variable {q : Primes}

/-- Local packet eigenvalue bookkeeping. -/
structure Label (σ : Rep.{0} ℂ (GLq q)) (P : Prop) (t s : ℂ) : Prop where
  generic : Generic σ
  good : P ↔ σ.Fixed (K q) ≠ ⊥
  satake : P → ∀ {α β}, HasParam σ α β → t = Satake α β ∧ s = centVal α β

namespace Label

variable {σ : Rep.{0} ℂ (GLq q)} {P : Prop} {t s : ℂ}
  {π : Rep.{0} ℂ GLAd} [Spherical] (h : Label σ P t s)

include h

theorem ps (hg : P) : ∃ α β, IsPS σ α β :=
  let ⟨_,_,hp,_⟩ := (Spherical.k_iff h.generic).mp (h.good.mp hg)
  ⟨_,_,hp⟩

theorem T_loc {v} (hv : v ∈ σ.Fixed (K q)) : T σ v = t • v := by
  rcases eq_or_ne v 0 with rfl|hne
  · simp
  have hg := h.good.mpr fun e => hne (by rwa [e, Submodule.mem_bot] at hv)
  obtain ⟨_,_,hp⟩ := h.ps hg
  rw [(h.satake hg (.inl hp)).1]
  exact Spherical.T_spherical h.generic hp hv

theorem S_loc (hg : P) (v) : S σ v = s • v := by
  obtain ⟨_,_,hp⟩ := h.ps hg
  rw [(h.satake hg (.inl hp)).2]
  exact Spherical.S_param h.generic (.inl hp) v

theorem T_gl (hf : π.HasFactor (GLAd.single q) σ)
    {v} (hv : v ∈ GLAd.fixedAt π (K q)) :
    T (π.pull (GLAd.single q)) v = t • v :=
  hf.ext fun F => by rw [map_T, map_smul, h.T_loc (F.mem_Fixed hv)]

theorem S_gl (hf : π.HasFactor (GLAd.single q) σ)
    (hg : P) (v) : S (π.pull (GLAd.single q)) v = s • v :=
  hf.ext fun F => by rw [map_S, map_smul, h.S_loc hg]

omit [Spherical] in
theorem good_of_gl (hf : π.HasFactor (GLAd.single q) σ)
    (hk : GLAd.fixedAt π (K q) ≠ ⊥) : P := by
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  obtain ⟨F,hF⟩ := hf.exists_detect hn
  exact h.good.mpr fun e => hF (Submodule.mem_bot _ |>.mp (e ▸ F.mem_Fixed hv))

theorem unique {σ' : Rep.{0} ℂ (GLq q)} {P' : Prop} {t' s' : ℂ}
    (h' : Label σ' P' t' s') (hg : P) (hg' : P') (e : σ.IsEquiv σ') :
    t = t' ∧ s = s' := by
  obtain ⟨_,_,hp⟩ := h.ps hg
  obtain ⟨rfl,rfl⟩ := h'.satake hg' (.inl (e.symm.trans hp))
  exact h.satake hg (.inl hp)

variable [Classify]

omit h [Spherical] in
theorem satake_all (hg : Generic σ)
    (h : ∃ α β, IsPS σ α β ∧ t = Satake α β ∧ s = centVal α β)
    {α β} (hp : HasParam σ α β) : t = Satake α β ∧ s = centVal α β := by
  obtain ⟨_,_,hp',rfl,rfl⟩ := h
  rcases Classify.hasParam_unique hg hp (.inl hp') with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · exact ⟨add_comm .., by rw [centVal, centVal, mul_comm]⟩

theorem twist_satake (χ : X q) (hg : P) :
    ∃ α β, IsPS (twist σ χ) α β ∧
      χ (πq q) * t = Satake α β ∧ χ (πq q)^2 * s = centVal α β := by
  obtain ⟨_,_,hp⟩ := h.ps hg
  obtain ⟨rfl,rfl⟩ := h.satake hg (.inl hp)
  refine ⟨_, _, Classify.ps_twist hp χ, ?_, ?_⟩
  · simp [Satake,mul_add]
  · simp only [centVal, SmChar.mul_apply]; ring

end Label

variable [Bridge] [ProductTheory] [Levels] [Spherical] [Classify]

theorem label {m : ℕ} (f : NF m) (q : Primes) :
    Label (f.loc q) (f.Good q) (f.T q) (f.S q) := by
  have hg := generic f q
  have hk := good_iff f q
  refine ⟨hg, hk, fun h => Label.satake_all hg ?_⟩
  obtain ⟨_,_,hp,-⟩ := (Spherical.k_iff hg).mp (hk.mp h)
  obtain ⟨F,hF⟩ := (hasFactor f q).exists_detect (glVec_ne f)
  have hv := F.mem_Fixed (glVec_fixed_q f q)
  rw [(good_iff_fact f q).mp h, K1_zero] at hv
  refine ⟨_,_,hp, smul_left_injective ℂ hF ?_, smul_left_injective ℂ hF ?_⟩
  · beta_reduce
    rw [← Spherical.T_spherical hg hp hv, ← map_T, ← map_smul]
    refine congrArg F (f.incl_injective ?_)
    rw [map_smul, f.incl.map_opT, f.incl_glVec]
    exact (Bridge.vec_T f q h).symm
  · beta_reduce
    rw [← Spherical.S_param hg (.inl hp), ← map_S, ← map_smul]
    refine congrArg F (f.incl_injective ?_)
    rw [map_smul, f.incl.map_opS, f.incl_glVec]
    exact (Bridge.vec_S f q h).symm

end Spectrum

namespace Spectrum

open GLq

theorem entry_loc (e : Entry) (q : Primes) : e.loc q =
    (e.f.loc q).twist ((GLAd.detNegPow e.i).comp (GLAd.single q)) := by
  refine congrArg ((e.f.loc q).twist ·) (DFunLike.ext _ _ fun g => ?_)
  change ((ν q)⁻¹ ^ e.i) g.det = GLAd.detNegPow e.i (GLAd.single q g)
  rw [GLAd.detNegPow_apply, GLAd.detAbs_single]
  simp [ν_apply, prime_val]

theorem entry_fixed (e : Entry) {q} {H : Subgroup (GLq q)} (h : H ≤ K q) :
    (e.loc q).Fixed H ≠ ⊥ ↔ (e.f.loc q).Fixed H ≠ ⊥ := by
  rw [entry_loc, Rep.Fixed_twist]
  exact fun g hg => GLAd.detNegPow_K _ ((GLAd.single_mem_K ..).mpr (h hg))

variable [Bridge] [ProductTheory] [Levels]

theorem entry_kOne_iff (e : Entry) (q : Primes) (a : ℕ) :
    (e.loc q).Fixed (K1 q a) ≠ ⊥ ↔ e.f.level.factorization q ≤ a := by
  rw [entry_fixed e (K1_le ..), kOne_iff]

theorem entry_hasFactor (e : Entry) (q : Primes) :
    e.gl.HasFactor (GLAd.single q) (e.loc q) := by
  rw [entry_loc]
  exact (hasFactor e.f q).twist _ ((GLAd.detNegPow_lc _).comp_continuous (R.continuous_single ..))

variable [Spherical] [Classify]

theorem entry_label (e : Entry) (q : Primes) :
    Label (e.loc q) (e.Good q) (e.T q) (e.S q) := by
  have L := label e.f q
  have h := Classify.generic_twist L.generic ((ν q)⁻¹ ^ e.i)
  refine ⟨h, L.good.trans (entry_fixed e le_rfl).symm, fun hg => Label.satake_all h ?_⟩
  simpa only [Entry.T, Entry.S, mul_comm 2, pow_mul, SmChar.pow_apply, SmChar.inv_apply,
    ν_πq, inv_inv] using L.twist_satake ((ν q)⁻¹ ^ e.i) hg

theorem bound (S : Finset Primes) (b : Primes → ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ e : Entry,
      (∀ q ∈ S, (e.loc q).Fixed (Kp q (b q)) ≠ ⊥) →
      (∀ q ∉ S, e.Good q) →
      e.f.level ∣ N := by
  choose a ha using fun q => Levels.kOne_bounded q (b q)
  obtain ⟨N,hN,he⟩ := level_exists (fun q => if q ∈ S then a q else 0)
    (S.finite_toSet.eventually_cofinite_notMem.mono fun _ h => ite_eq_right h)
  refine ⟨N,hN,fun e hs hg => (Nat.factorization_le_iff_dvd e.f.positive.ne' hN.ne').mp ?_⟩
  intro q
  by_cases h : q.Prime
  · let p : Primes := ⟨q,h⟩
    rw [show q = p.val from rfl, he]
    split
    · rename_i hp
      exact (entry_kOne_iff e p _).mp (ha p _ (entry_label e p).generic (hs p hp))
    · rename_i hp
      exact ((good_iff_fact _ _).mp (hg p hp)).le
  · simp [Nat.factorization_eq_zero_of_not_prime _ h]

end Spectrum

end OAI.NumberTheory.Transcendence.Modularity
