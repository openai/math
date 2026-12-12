module

public import OAI.NumberTheory.Transcendence.MixedTate.Twists.Plane
public import OAI.NumberTheory.Transcendence.MixedTate.Twists.MellinInput
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaKSInputs

/-!
# The Dirichlet twist values

Using a matching plane outside the KS system.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Twists

open Groups MumfordTate MumfordTate.CForms MumfordTate.CForms.Kuga Modular.Weight

variable [Theory]
variable {n : Type} [DecidableEq n] [Fintype n] {X : Sys ⊥ n}

lemma packetMatches {M : ℕ} (f : Newform 0) (hf : f.level ∣ M)
    (hr : ∀ k, ∃ r : ℚ, f.a k = r)
    (A : Packet X 0 M) (full : A.Full) (tr : A.EtaleTraces) :
    Matches X (A.hol f) f.a := by
  have fixed (σ) : f.gal σ = f := Theory.a_injective (funext fun k => by
    obtain ⟨r,hr⟩ := hr k
    rw [Theory.gal_a, hr, map_ratCast])
  have e : twist kappa (A.hol f) = A.anti f := by
    rw [A.conj_hol f hf, show f.bar = f from fixed _]
  have basis : PlaneBasis (A.plane f) (cols (A.hol f)) := by
    have : cols (A.hol f) = A.pair f := by
      rw [Packet.pair, ← e]; rfl
    rw [this]
    exact A.pair_basis f hf
  have eq (ℓ σ) := basis.comm (full.stable f hf (X.rho_mem_group ℓ σ))
  refine ⟨⟨A.ne_zero f hf, A.rat, ?_, ?_, ?_⟩, fun ℓ σ => ⟨_, eq ℓ σ⟩, ?_⟩
  · exact fun σ => by rw [A.jump f hf σ, fixed]
  · exact fun t => (A.hod f hf t).trans (by rw [pow_one])
  · intro t
    rw [e, A.hod_anti f hf t, pow_one]
  · intro ℓ
    filter_upwards [Packet.frob_coord (f := ⟨0,f⟩) A hf full tr basis ℓ] with p hp
    intro i σ h m hm
    obtain ⟨r,hr⟩ := hr p
    rw [mat_cancel_left basis.inj (hm.symm.trans (eq ℓ σ))]
    exact (hp i σ h).1.trans (show conj (f.a p) = _ by rw [hr,map_ratCast])

def line {m : Type} (v : m → ℂ) (s : ℤ) : Submodule qbar ℂ :=
  Submodule.span qbar (Set.range fun i => v i + s * conj (v i))

variable [Arith.Local.FrobeniusDensity]
    {v : n → ℂ} {a : ℕ → ℂ}
    {geo : GeoPred} {t : Sys ⊥ Unit}

omit [Theory] in
lemma Matches.line_le (hv : Matches X v a)
    {m : Type} [DecidableEq m] [Fintype m] {Y : Sys ⊥ m} {w : m → ℂ}
    (hw : Matches Y w a)
    (h : Inputs geo t) (hx : geo ⊥ X) (hy : geo ⊥ Y)
    (s : ℤ) (hs : s = 1 ∨ s = -1)
    (j : m) (hj : w j + s * conj (w j) ≠ 0) :
    line v s ≤ Submodule.span qbar {w j + s * conj (w j)} := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨r,hr⟩ := hv.ratio hw h hx hy s hs i j
  exact Submodule.mem_span_singleton.mpr ⟨⟨r,qbar.algebraMap_mem r⟩, (eq_div_iff hj).mp hr⟩

theorem dirichlet_mem (h : KSInputs) (pp : Deep.PP) (hp : pp.Model)
    (mel : MellinInput)
    (f : Newform 0) (hr : ∀ k, ∃ r : ℚ, f.a k = r)
    (hv : Matches X v f.a) (hx : Geometric pp ⊥ X)
    {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (hc : χ (-1) = s) :
    center (dirichlet f.a χ) ∈ line v s := by
  obtain ⟨ks, ⟨_, input⟩, hz⟩ := h pp hp
  obtain ⟨M,hM,hf⟩ := ks.level f
  obtain ⟨T⟩ := ks.model hM
  obtain ⟨S⟩ := ks.space T 0
  obtain ⟨ι,⟨r⟩⟩ := ks.frames S
  obtain ⟨A,hA⟩ := hz S r
  have mem := mel.span S r f hf hr _ (hA.matches_class f hf) χ
  rw [hc] at mem
  have hw := packetMatches f hf hr A hA.full hA.etale
  obtain ⟨j,hj⟩ := hv.hol.exists_sign s
  apply (Submodule.span_singleton_le_iff_mem (v j + s * conj (v j)) (line v s)).mpr
    (Submodule.subset_span ⟨j,rfl⟩)
  exact hw.line_le hv input hA.geo_mem hx s hs j hj mem

end OAI.NumberTheory.Transcendence.MixedTate.Twists
