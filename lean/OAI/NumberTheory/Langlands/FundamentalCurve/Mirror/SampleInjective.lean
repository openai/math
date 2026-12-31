module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sample.SampleWeight

/-!
# Injectivity of sampling theta coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED ED.Torsion ED.Code
open scoped Ac Space Matrix

open Hull

variable {C : Ac.{0}} [Abel C] [Space C] {X : C}
    [Division] [TorsionData] [Phases] [UnaryLaws]

namespace Sample

variable {F : P → Mor X X}

lemma paired (h : IsPair F) (c v : P) (x) (L : El X →ₗ[K0] K0) :
    (fun s => L (F (c-s) (F (s+v) x))) ∈ code 2 (v-c) := by
  let ev : Mor X X →ₗ[K0] K0 :=
    { toFun f := L (f x)
      map_add' := by simp
      map_smul' := by simp }
  have g := code_shift (h.relation (v+c) ev) v
  push_cast at g
  rw [show -(v+c)+2*v = v-c by ring] at g
  convert g using 1
  funext s
  rw [show v+c-(s+v) = c-s by abel,(h.commute _ _).eq,Mor.mul_def]
  exact congrArg L (Mor.seq_apply ..).symm

lemma pair_column (h : IsPair F) {d} (hd : 0 < d) (u c) (x) (L : El X →ₗ[K0] K0) :
    (fun s => L (F (c-s) (column F d u s x))) ∈ code (d+1) (u-c) := by
  let v := offset d u
  let g i := weight d i * fun s => L (F (c-s)
    (F (s+v i) (bipro.proj (fun _ => X) i x)))
  have hg i : g i ∈ code (d+1) (u-c) := by
    rw [show u-c = u-v i+(v i-c) by abel, show d+1 = d-1+2 by omega]
    exact code_add_mul (weight_code hd u i) (paired h ..)
  convert (code _ _).sum_mem (t := Finset.univ) (fun i _ => hg i) using 1
  funext s
  simp [Finset.sum_apply,g,v,column,bipro.desc_apply,Mor.map_sum]

end Sample

variable [TorsionLaws] {J : Type} [Fintype J]

lemma Bundle.Valid.map_monic {n : Type} [Fintype n] {b : Bundle n X} (h : b.Valid)
    {q : Query n J} (hq : q.Good b.T) : (b.map q).Monic := by
  let d := q.actual b.T
  let u := b.twistAt q
  let F := b.F q.p
  obtain ⟨c,hc⟩ : ∃ c, Function.Injective (eval (d+1) (u-c) q.pt) := by
    rcases (Int.add_one_le_iff.mpr hq.lt).lt_or_eq with lt | eq
    · exact ⟨0, eval_injective _ hq.inj lt⟩
    · obtain ⟨x,hx⟩ := exists_ne (red (u + ∑ j, q.pt j))
      obtain ⟨c,rfl⟩ := red_surjective x
      refine ⟨c,(eval_injective_iff _ hq.inj eq).mpr ?_⟩
      rw [sub_add_eq_add_sub,← red_eq_iff]
      exact Ne.symm hx
  apply Mor.monic_iff.mpr
  intro x hx
  have z j : Sample.column F d u (q.pt j) x = 0 := by
    apply (h.v_iso (along q.p q.a (q.pt j))).monic
    unfold d F u
    rw [← b.proj_map,hx,Mor.map_zero,Mor.map_zero]
  apply (Sample.anchor_bijective (h.iso hq.ne) d u).1
  funext i
  apply (h.iso hq.ne (c - Sample.anchor d i)).monic
  simp only [Mor.map_zero]
  apply (Module.forall_dual_apply_eq_zero_iff K0 _).mp
  intro L
  let f : code (d+1) (u-c) := ⟨_,Sample.pair_column (h.coordinates.pair hq.ne) hq.pos u c x L⟩
  have hf : f = 0 := by
    apply hc
    funext j
    change L (F (c - q.pt j) (Sample.column F d u (q.pt j) x)) = 0
    rw [z,Mor.map_zero,map_zero]
  exact congrFun (congrArg Subtype.val hf) (Sample.anchor d i)

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
