module

public import OAI.NumberTheory.Langlands.GM.Cuts
public import OAI.NumberTheory.Langlands.GM.ExpFix

/-!
# Lie space and exponentials given defining invariants.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM

open Matrix
open scoped Kronecker
variable {ι J J' : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  [Fintype J'] [DecidableEq J']
local notation "A" => Matrix ι ι ℂ
local notation "B" => Matrix J J ℂ

open Filter Topology

variable {G : Subgroup ((Matrix ι ι ℂ)ˣ)} {s : Shape ι J} {X Y : Matrix ι ι ℂ}

lemma Shape.Fixed.infinitesimal {v : J → ℂ} (hv : s.Fixed G v) (hX : Tangent G X) :
    s.da X *ᵥ v = 0 :=
  of_exp_fixed fun z => by rw [← s.da_smul, ← s.act_uexp]; exact hv _ (hX z)

lemma CutsOut.tangent (h : CutsOut G s)
    (hX : ∀ v, s.Fixed G v → s.da X *ᵥ v = 0) :
    Tangent G X := by
  intro z
  apply h.mem
  intro v hv
  rw [s.act_uexp, s.da_smul]
  exact exp_fixed (by rw [smul_mulVec, hX v hv, smul_zero])

lemma tangent_zero (G : Subgroup (Aˣ)) : Tangent G 0 := fun z => by simp

lemma Tangent.neg (hX : Tangent G X) : Tangent G (-X) := by
  simpa using hX.smul (-1)

lemma Tangent.adjoint (hX : Tangent G X) (hs : ∀ g ∈ G, star g ∈ G) :
    Tangent G Xᴴ := by
  intro z
  have : uexp (z • Xᴴ) = star (uexp (star z • X)) := by
    apply Units.ext
    change NormedSpace.exp _ = (NormedSpace.exp (star z • X))ᴴ
    rw [← exp_conjTranspose, conjTranspose_smul, star_star]
  exact this ▸ hs _ (hX _)

lemma HasCut.add (h : HasCut G) (hX : Tangent G X) (hY : Tangent G Y) :
    Tangent G (X + Y) := by
  obtain ⟨_,_,_,t,ht⟩ := h

  exact ht.tangent fun _ hv => by
    rw [t.da_add, add_mulVec, hv.infinitesimal hX, hv.infinitesimal hY, add_zero]

lemma HasCut.bracket (h : HasCut G) (hX : Tangent G X) (hY : Tangent G Y) :
    Tangent G (X * Y - Y * X) := by
  obtain ⟨_,_,_,t,ht⟩ := h
  exact ht.tangent fun _ hv => by
    rw [t.da_bracket, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
      hv.infinitesimal hX, hv.infinitesimal hY, mulVec_zero, mulVec_zero, sub_self]

theorem HasCut.eventually_exp (h : HasCut G) :
    ∀ᶠ g in 𝓝 (1 : Aˣ), g ∈ G → ∃ X, Tangent G X ∧ uexp X = g := by
  obtain ⟨_,_,_,t,ht⟩ := h
  have hc : Continuous t.da := t.daLinear.continuous_of_finiteDimensional
  have hh : ∀ᶠ X in 𝓝 (0 : A), uexp X ∈ G → Tangent G X := by
    have h₀ := hc.tendsto 0
    rw [t.da_zero] at h₀
    filter_upwards [h₀.eventually eventually_of_exp_fixed] with X hX hg
    exact ht.tangent fun v hv => hX v (by rw [← t.act_uexp]; exact hv _ hg)
  filter_upwards [eventually_exists_uexp hh] with g hg
  obtain ⟨X,hX,rfl⟩ := hg
  exact fun hx => ⟨X, hX hx, rfl⟩
