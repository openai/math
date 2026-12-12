module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.CoreDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.CrClosed
import OAI.NumberTheory.Transcendence.Groups.RSys.Mixed
import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient

/-! # Inverse crystalline implies crystalline for geometric systems -/

public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys
open MumfordTate Matrix Arith.Local Deep

variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {n m l : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [DecidableEq l] [Fintype l]
  {X : Sys K n} {Y : Sys K m} {Z : Sys K l}
  {p : Nat.Primes} {ι : qbar →+* Qpbar p}

lemma Polarizable.crystalline {i} {t : Sys K Unit}
    (hx : X.Polarizable i t) (hu : localField K ι ≤ unram p)
    (ht : t.Crystalline p ι) (h : X.InverseCrystalline p ι) :
    X.Crystalline p ι := by
  obtain ⟨B,hB⟩ := hx
  rw [crystalline_iff_inverse]
  have := h.epi hu hB.isHom (mulVec_surjective_iff_isUnit.mpr hB.isUnit)
  exact ⟨h, by simpa using this.lineTwist ht.dualInverse⟩

lemma InverseCrystalline.crystalline_exact
    (hu : localField K ι ≤ unram p)
    {f : Matrix m n ℂ} {g : Matrix l m ℂ}
    (hf : X.IsHom Y f) (hg : Y.IsHom Z g)
    (hi : Function.Injective f.mulVec) (hs : Function.Surjective g.mulVec)
    (he : Function.Exact f.mulVec g.mulVec)
    (hy : Y.InverseCrystalline p ι) (hx : X.Crystalline p ι) (hz : Z.Crystalline p ι) :
    Y.Crystalline p ι := by
  obtain ⟨a,ha,ea⟩ := hf.rat.exists_leftInverse hi
  obtain ⟨b,hb,eb⟩ := hg.rat_dR.exists_rightInverse ((msurj_dR ..).mpr hs)
  refine ⟨hy, ?_⟩
  let R := crSubring p ι
  have q {ν μ : Type} {A : Matrix ν μ ℂ} (h : IsRationalPoint ℚ A) (i j) : A i j ∈ R := by
    obtain ⟨_,rfl⟩ := isRationalPoint_matrix_iff_range.mp h
    exact crSubring_rat ..
  have k {ν μ : Type} {A : Matrix ν μ ℂ} (h : IsRationalPoint K A) (i j) : A i j ∈ R := by
    obtain ⟨_,rfl⟩ := isRationalPoint_matrix_iff_range.mp h
    exact crSubring_base hu _
  have mv {ν μ : Type} [Fintype μ] {A : Matrix ν μ ℂ} (h : ∀ i j, A i j ∈ R)
      {v} (hv : ∀ i, v i ∈ R) (i) : (A *ᵥ v) i ∈ R :=
    sum_mem fun _ _ => mul_mem (h ..) (hv _)
  suffices ∀ v : m → ℂ, (∀ i, v i ∈ R) → ∀ i, ((Y.pp p ι).val *ᵥ v) i ∈ R by
    intro i j
    simpa only [mulVec_single_one, col_apply] using this (Pi.single j 1) (fun k => by
      rw [Pi.single_apply]; split; exact one_mem _; exact zero_mem _) i
  intro v hv
  let w := b *ᵥ ((Z.pp p ι).val *ᵥ (g *ᵥ v))
  have hw := mv (k hb) (mv hz.forward (mv (q hg.rat) hv))
  let u := v - ((Y.pp p ι)⁻¹).val *ᵥ w
  have heu : (Y.pp p ι).val *ᵥ u = (Y.pp p ι).val *ᵥ v - w := by
    rw [mulVec_sub, mulVec_mulVec, Units.mul_inv, one_mulVec]
  have hu' (i) : u i ∈ R := sub_mem (hv i) (mv hy hw i)
  have h0 : g *ᵥ u = 0 := by
    apply (mulVec_injective_iff_isUnit.mpr (Z.pp p ι).isUnit)
    rw [mulVec_zero, mulVec_mulVec, ← hg.pp_comm, ← mulVec_mulVec, heu,
      mulVec_sub, mulVec_mulVec, hg.pp_comm, ← mulVec_mulVec,
      show (Y.dR Z g) *ᵥ w = _ from mulVec_mulVec .., eb, one_mulVec, sub_self]
  obtain ⟨x,hx'⟩ := (he u).mp h0
  have hxR := mv (q ha) hu'
  rw [← hx', mulVec_mulVec, ea, one_mulVec] at hxR
  rw [← sub_add_cancel ((Y.pp p ι).val *ᵥ v) w, ← heu, ← hx',
    mulVec_mulVec, ← hf.pp_comm, ← mulVec_mulVec]
  exact fun _ => add_mem (mv (k hf.rat_dR) (mv hx.forward hxR) _) (hw _)

theorem InverseCrystalline.crystalline_of_basic
    {geo : GeoPred} {t : Sys ⊥ Unit} (hb : G.Basic geo t)
    (ht : t.Crystalline p ι) (hx : geo K X)
    (hu : localField K ι ≤ unram p)
    (h : X.InverseCrystalline p ι) :
    X.Crystalline p ι := by
  refine (hb.weights X hx).weights.induction (fun _ _ _ Y => Y.Crystalline p ι) ?_ ?_
  · intro w a A hs hw
    exact (hb.polarizable A ((hb.tens K).subquotient hx hs) w hw).crystalline hu
      (Crystalline.linePow (show (t.base (show ⊥ ≤ K from bot_le)).Crystalline p ι from
        (crystalline_base ..).mpr ht) _) (h.subquotient hu hs)
  · intro w a b c A B C f g hf hg hi hs he _ _ hB
    exact crystalline_exact hu hf hg hi hs he (h.subquotient hu hB)

end OAI.NumberTheory.Transcendence.Groups.RSys
