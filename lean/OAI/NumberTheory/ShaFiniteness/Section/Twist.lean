module
public import OAI.NumberTheory.ShaFiniteness.Twist.Basic
public import OAI.NumberTheory.ShaFiniteness.Section.Monomials
public import OAI.NumberTheory.ShaFiniteness.Section.Eigen

/-!
# Twisted sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter


variable {E : Geo} {T : Twist E} {m : ℕ} {f : Pt → ℂ}

lemma Twist.Killed.nsmul_twist (h : T.Killed m) (g P) :
    m • T.twist g P = E.auto g (m • P) := by
  rw [Twist.twist,smul_add,h,add_zero,map_nsmul]

lemma Sects.conj_twist [NeZero m] (hf : f ∈ Sects E m 1) (h : T.Killed m) (g) :
    conjFn T.twist g f ∈ Sects E m 1 := by
  let t : Grid m := ⟨T.coc g⁻¹, h g⁻¹⟩
  rw [show conjFn T.twist g f = conjFn (fun σ => E.auto σ) g (fun P => f (t.val + P)) from
    funext fun P => congrArg (g ∘ f) (add_comm ..)]
  exact Sects.conj (Sects.add_grid hf _) _

lemma covariant_untwist {K} (h : T.Defined K 0) :
    Covariant T.twist K f ↔ Covariant (fun g => E.auto g) K f :=
  forall_congr' fun g => forall_congr' fun hg => forall_congr' fun P => by
    simp [Twist.twist,T.defined_zero.mp h g hg]

lemma Covariant.untwist (hf : Covariant T.twist ⊥ f) :
    Covariant (fun g => E.auto g) alg f :=
  (covariant_untwist T.defined_zero_alg).mp (fun g _ => hf g (fixes_bot g))

lemma Covariant.mem_twist {K P}
    (hf : Covariant T.twist ⊥ f) (hp : T.Defined K P) :
    f P ∈ K :=
  mem_iff_fixed.mpr fun g hg => by rw [←hf g (fixes_bot g),hp g hg]

lemma feeS_conj_twist (h : T.Killed m) (w g f P) :
    feeS E m 1 w (conjFn T.twist g f) (T.twist g P) =
      feeS E m 1 (wact w g) f P := by
  rw [feeS,conjFn,T.twist_inv_twist,h.nsmul_twist,feeS,v_wact,green_wact]

lemma Covariant.fee_twist {w w' : World} (hf : Covariant T.twist ⊥ f)
    (h : T.Killed m) (g P) (he : ∀ x, w'.v (g x) = w.v x) :
    feeS E m 1 w' f (T.twist g P) = feeS E m 1 w f P := by
  rw [feeS,hf g (fixes_bot g),h.nsmul_twist,he,feeS,
    green_transport (K := ⊤) (fun x _ => he x) (mem_defined.mpr ⟨trivial,trivial⟩)]

end OAI.NumberTheory.ShaFiniteness
