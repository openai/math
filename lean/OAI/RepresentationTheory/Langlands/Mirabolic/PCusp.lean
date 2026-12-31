module

public import OAI.RepresentationTheory.Langlands.Mirabolic.Pairing
import OAI.NumberTheory.Langlands.SmRep.Dual

/-!
# Whittaker on cuspidal quotients
-/

@[expose] public section
noncomputable section

namespace OAI.RepresentationTheory.Langlands.Mirabolic

open NumberTheory.Langlands
open MGL BZ

variable {K : Type} [NontriviallyNormedField K] {n m a b c : ℕ} {ψ : AddCharacter K}

variable [LocalFld K] [IsUltrametricDist K] [Geometry K] [SimpleRad K]

omit [Geometry K] [SimpleRad K] in
private lemma dual_ne (V : SmRep (mirab n K)) [Nontrivial V] :
    V.eval.flip ≠ 0 := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨l,hl⟩ := SmRep.exists_dual hv
  intro e
  change V.eval.flip v l = 1 at hl
  simp [e] at hl

lemma cuspidal_quot {π : SmRep (MGL n K)} (hc : Cuspidal π) (hψ : ψ ≠ 1)
    {V : SmRep (mirab n K)} [Nontrivial V] (q : (res π).Hom V)
    (hq : Function.Surjective q) :
    ∃ L : wh ψ π, L ≠ 0 ∧ ∀ v, q v = 0 → L.val v = 0 := by
  suffices h : ∃ l : V →ₗ[ℂ] ℂ, l ≠ 0 ∧ l.comp q.toLinearMap ∈ wh ψ π by
    obtain ⟨l,ne,hl⟩ := h
    refine ⟨⟨_,hl⟩,fun e => ne ?_,fun v hv => ?_⟩
    · ext w
      obtain ⟨v,rfl⟩ := hq w
      exact DFunLike.congr_fun (congrArg Subtype.val e) v
    · change l (q v) = 0
      rw [hv,map_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · obtain ⟨v,hv⟩ := exists_ne (0 : V)
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℂ hv
    refine ⟨l,by rintro rfl; simp at hl, ?_⟩
    intro u hu w
    rw [Subsingleton.elim u 1]
    simp [simpleSum_one]
  have he g v l :
      V.eval.flip (V.ρ g v) (V.dual.ρ g l) = nu 0 g.val * V.eval.flip v l := by
    rw [LinearMap.flip_apply, V.eval_ρ, ← V.ρ_mul]
    simp [nu]
  rcases reduction V _ hn hψ 0 (dual_ne V) he with
    ⟨⟨l,nl,hl⟩,_⟩ | ⟨j,hj,hpos,b,nb,hb⟩
  · refine ⟨l,nl,wh_of_tail (hn := hn) ?_⟩
    intro u hu v
    change l (q ((res π).ρ _ v)) = _
    rw [q.comm, hl hu]
    rfl
  exfalso; apply nb
  ext w l
  obtain ⟨v,rfl⟩ := hq w
  have hr : Rad (res π) j ((b.flip l).comp q.toLinearMap) := by
    intro _ e x v
    change b.flip l (q _) = _
    rw [q.comm,hb.left l e]
    rfl
  have e := Nat.add_sub_of_le hj.le
  exact DFunLike.congr_fun (hc _ _ e hpos (by omega) _ (hr.radical e)) v

lemma wh_cusp {π : SmRep (MGL n K)} [Nontrivial π] (hψ : ψ ≠ 1) (hc : Cuspidal π) :
    wh ψ π ≠ ⊥ := by
  have : Nontrivial (res π) := ‹Nontrivial π›
  obtain ⟨L,nL,_⟩ := cuspidal_quot hc hψ (.id _) (fun _ => ⟨_,rfl⟩)
  exact fun e => nL (Subtype.ext ((Submodule.mem_bot _).mp (show L.val ∈ (⊥ : Submodule ℂ _) from le_of_eq e L.property)))

lemma onto_cusp {π : SmRep (MGL (n+1) K)} (hψ : ψ ≠ 1)
    (hc : Cuspidal π) (hw : WhSmall ψ π) {L : wh ψ π} {j} (hj : Lifts L j)
    (f : Test ψ n) (hf : eval 1 f = 1) :
    Function.Surjective j := by
  have he := hj.eval_wh f 1
  simp [hf,whFn] at he
  have stable (p : mirab (n+1) K) (g : Test ψ n) :
      π.ρ p.val (j g) ∈ LinearMap.range j := by
    rw [← mirab_decomp p, π.ρ_mul, ← hj.equiv]
    exact (hj.column _ _).imp fun _ h => h.1
  let S : (res π).Sub := ⟨j.range, by rintro p _ ⟨g,rfl⟩; exact stable p g⟩
  rcases subsingleton_or_nontrivial ((res π).quot S) with h | h
  · exact fun v => (S.proj_eq_zero v).mp (Subsingleton.elim ..)
  obtain ⟨M,nM,z⟩ := cuspidal_quot hc hψ S.proj S.toSubmodule.mkQ_surjective
  obtain ⟨c,rfl⟩ := hw M L nM
  change (c • M.val) (j f) = 1 at he
  rw [LinearMap.smul_apply,z _ ((S.proj_eq_zero _).mpr ⟨f,rfl⟩),smul_zero] at he
  exact (zero_ne_one he).elim

end OAI.RepresentationTheory.Langlands.Mirabolic
