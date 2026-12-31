module

public import OAI.RepresentationTheory.Langlands.Mirabolic.Stage
public import OAI.NumberTheory.Langlands.SmRep.IsCoinv
import OAI.NumberTheory.Langlands.BZ.ParabolicBasic
import OAI.NumberTheory.Langlands.Decompose

/-!
# Mirabolic pairings reducing to Whittaker if Jacquet pairings vanish
-/

@[expose] public section
noncomputable section

namespace OAI.RepresentationTheory.Langlands.Mirabolic

open NumberTheory.Langlands
open MGL BZ

variable {K : Type} [NontriviallyNormedField K] {n m a b c : ℕ} {ψ : AddCharacter K}

abbrev res (π : SmRep (MGL n K)) := π.pull (mirab n K).subtypeₜ

lemma tailWh_self (V : SmRep (mirab n K)) (L : V →ₗ[ℂ] ℂ) :
    TailWh V ψ (le_refl n) L := by
  intro u hu v
  simp [hu.full, simpleSum_one]

lemma wh_of_tail {π : SmRep (MGL n K)} {hn : 1 ≤ n} {L : π →ₗ[ℂ] ℂ}
    (h : TailWh (res π) ψ hn L) : L ∈ wh ψ π :=
  fun u hu => h (tail_one _ ⟨u,hu⟩)

lemma Rad.radical {π : SmRep (MGL n K)} {L : π →ₗ[ℂ] ℂ}
    (hr : Rad (res π) a L) (e : a+b=n) :
    ∀ u ∈ (Blocks.bin a b e).unipotent K, ∀ v, L (π.ρ u v) = L v := by
  intro u hu v
  rw [← rad₂_slice e hu]
  exact hr e _ v

variable [LocalFld K] [IsUltrametricDist K]

lemma jacProj_coinv (π : SmRep (MGL n K)) (e : a+b=n) :
    π.IsCoinv ((Blocks.bin a b e).unipotent K).subtypeₜ 1 (jacquetProj _ _ e π) := by
  refine π.coinv_isCoinv (f := blockHom _ _ e) ?_
  intro m u
  refine ⟨⟨_,(Blocks.bin a b e).conj_mem_unipotent (block₂_mem_parabolic e m) u.property⟩, ?_, rfl⟩
  exact (inv_mul_cancel_right ..).symm

lemma jacProj_embed (π : SmRep (MGL n K)) (e : a+b=n) (g : MGL a K) (v : π) :
    (jacquet a b e π).ρ (g, 1) (jacquetProj _ _ e π v) =
      nu (-(b/2)) g • jacquetProj _ _ e π (π.ρ (embedUL (by omega) g) v) := by
  have h : (deltaHalf (g, (1 : MGL b K)) : ℂ) = nu (b/2) g := by simp [deltaHalf_apply, nu]
  rw [embedUL_eq_block₂ _ _ e, jacquetProj_block, h, nu_neg,
    inv_smul_smul₀ (nu_ne _ _)]

variable (π : SmRep (MGL n K)) (τ : SmRep (MGL m K))

def JacPair (e : a+b=n) (d : a+c=m) (z : ℂ) : Prop :=
  ∃ b' : jacquet a b e π →ₗ[ℂ] jacquet a c d τ →ₗ[ℂ] ℂ,
    b' ≠ 0 ∧ ∀ (g : MGL a K) v w,
      b' ((jacquet a b e π).ρ (g, 1) v) ((jacquet a c d τ).ρ (g, 1) w) =
        nu (z - 1 - (n+m : ℂ)/2) g * b' v w

variable {π τ}

lemma jacPair_of_terminal (e : a+b=n) (d : a+c=m) (z : ℂ)
    {B : π →ₗ[ℂ] τ →ₗ[ℂ] ℂ} (hb : B ≠ 0)
    (hl : ∀ w, Rad (res π) a (B.flip w)) (hr : ∀ v, Rad (res τ) a (B v))
    (he : ∀ (g : MGL a K) v w,
      B (π.ρ (embedUL (by omega) g) v) (τ.ρ (embedUL (by omega) g) w) =
        nu (z - (a+1)) g * B v w) :
    JacPair π τ e d z := by
  have hp := jacProj_coinv π e
  have ht := jacProj_coinv τ d
  obtain ⟨B₁,H⟩ := hp.factor B (by
    intro u v
    change _ = (1 : ℂ) • _
    rw [one_smul]
    ext w
    exact Rad.radical (hl w) e _ u.property v)
  obtain ⟨B₂,H₂⟩ := ht.factor B₁.flip (by
    intro u w
    change _ = (1 : ℂ) • _
    rw [one_smul]
    ext x
    obtain ⟨v,rfl⟩ := hp.surjective x
    rw [LinearMap.flip_apply, LinearMap.flip_apply, H]
    exact Rad.radical (hr v) d _ u.property w)
  have desc v w : B₂.flip (jacquetProj _ _ e π v) (jacquetProj _ _ d τ w) = B v w := by
    rw [LinearMap.flip_apply, H₂, LinearMap.flip_apply, H]
  refine ⟨B₂.flip, fun h => hb ?_, fun g x y => ?_⟩
  · ext v w
    rw [← desc, h]
    simp
  · obtain ⟨v,rfl⟩ := hp.surjective x
    obtain ⟨w,rfl⟩ := ht.surjective y
    have hz : z - 1 - (n+m : ℂ)/2 = -(c/2) + (-(b/2) + (z-(a+1))) := by
      rw [← e, ← d]
      push_cast
      ring
    rw [jacProj_embed, jacProj_embed, map_smul, map_smul, LinearMap.smul_apply,
      desc, he, desc, hz, nu_add, nu_add, smul_eq_mul, smul_eq_mul]
    ring

variable [Geometry K] [SimpleRad K]

lemma reduction (V W : SmRep (mirab n K)) (hn : 0 < n) (hψ : ψ ≠ 1) (s : ℂ)
    {B : V →ₗ[ℂ] W →ₗ[ℂ] ℂ} (hb : B ≠ 0)
    (he : ∀ p v w, B (V.ρ p v) (W.ρ p w) = nu s p.val * B v w) :
    ((∃ L ≠ 0, TailWh V ψ hn L) ∧ (∃ M ≠ 0, TailWh W ψ⁻¹ hn M)) ∨
    ∃ (j : ℕ) (h : j < n), 0 < j ∧ ∃ b ≠ 0, Terminal V W h h (s+n-(j+1)) b := by
  apply or_iff_not_imp_right.mpr
  intro no
  obtain ⟨P,hP⟩ := stage_reduction (π := V) (τ := W) hψ (s+n) hn le_rfl le_rfl
    (fun j hj _ h _ b e => by_contra fun ne => no ⟨j,h,hj,b,ne,e⟩)
  obtain ⟨stage,nz⟩ := hP B
    ⟨fun p v w => by rw [mirP_self, add_sub_cancel_right]; exact he p v w,
      fun _ => tailWh_self .., fun _ => tailWh_self ..⟩
  obtain ⟨v,w,nw⟩ : ∃ v w, P B v w ≠ 0 :=
    by_contra fun h => nz hb (by ext v w; exact by_contra fun n => h ⟨v,w,n⟩)
  exact ⟨⟨_, fun e => nw (DFunLike.congr_fun e v), stage.left w⟩,
    ⟨_, fun e => nw (DFunLike.congr_fun e w), stage.right v⟩⟩

lemma pairing (hn : 0 < n) (π τ : SmRep (MGL n K)) (hψ : ψ ≠ 1)
    (s : ℂ) (B : π →ₗ[ℂ] τ →ₗ[ℂ] ℂ) (hB : B ≠ 0)
    (h : ∀ g ∈ mirab n K, ∀ v w, B (π.ρ g v) (τ.ρ g w) = nu s g * B v w) :
      (wh ψ π ≠ ⊥ ∧ wh ψ⁻¹ τ ≠ ⊥) ∨
      ∃ (a b : ℕ) (hab : a + b = n), 0 < a ∧ 0 < b ∧
        ∃ b' : jacquet a b hab π →ₗ[ℂ] jacquet a b hab τ →ₗ[ℂ] ℂ,
          b' ≠ 0 ∧ ∀ g : MGL a K, ∀ v w,
            b' ((jacquet a b hab π).ρ (g, 1) v) ((jacquet a b hab τ).ρ (g, 1) w) =
              nu (s - 1) g * b' v w := by
  rcases reduction (res π) (res τ) hn hψ s hB (fun p => h p p.property) with
    ⟨⟨L,nL,hL⟩,⟨M,nM,hM⟩⟩ | ⟨j,hj,hpos,b,nb,hb⟩
  · left
    exact ⟨fun e => nL (Submodule.mem_bot _ |>.mp (e ▸ wh_of_tail hL)),
      fun e => nM (Submodule.mem_bot _ |>.mp (e ▸ wh_of_tail hM))⟩
  right
  have e := Nat.add_sub_of_le hj.le
  refine ⟨_,_,e,hpos, by omega, ?_⟩
  rw [show s-1 = s+n-1-(n+n : ℂ)/2 by ring]
  exact jacPair_of_terminal e e (s+n) nb hb.left hb.right hb.equiv

end OAI.RepresentationTheory.Langlands.Mirabolic
