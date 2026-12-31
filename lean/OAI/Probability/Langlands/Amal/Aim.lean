module

public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.AbelEnd
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Approximate support projectors
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

open Filter
open scoped Topology

variable {ι : Type} {C : Ac.{0}} [Abel C] [Measured C] {X : C}

structure Aim (l : Filter ι) (a : ι → Mor X X) (p : Mor X X) : Prop where
  idem : p ≫ₐ p = p
  range : Tendsto (fun i => (a i).range) l (𝓝 p.range)
  ker : Tendsto (fun i => (a i).ker) l (𝓝 p.ker)
  comm (i) : p ≫ₐ a i = a i ≫ₐ p

namespace Aim

local notation "r" => Length.rk (len C)

private theorem ker_rank (x : Mor X X) : rk x.ker = len C X - r x :=
  eq_sub_of_add_eq ((len C).ker_add_rk x)

theorem estimates {x y : Mor X X} (h : x ≫ₐ y = y ≫ₐ x) :
    dist x.range y.range ≤ r x + r y - 2*r (x ≫ₐ y) ∧
    dist x.ker y.ker ≤ r x + r y - 2*r (x ≫ₐ y) := by
  let z := x ≫ₐ y
  have d {u v : Sb X} (h : u ≤ v) : dist u v = rk v - rk u := rdist_of_le h
  constructor
  · have hx : z.range ≤ x.range := by unfold z; rw [h]; exact Mor.range_seq_le ..
    have hy : z.range ≤ y.range := Mor.range_seq_le ..
    apply (dist_triangle _ z.range _).trans
    rw [dist_comm _ z.range,d hx,d hy]
    change r x - r z + (r y - r z) ≤ _
    linarith
  · have hx : x.ker ≤ z.ker := Mor.ker_le_seq ..
    have hy : y.ker ≤ z.ker := by unfold z; rw [h]; exact Mor.ker_le_seq ..
    apply (dist_triangle _ z.ker _).trans
    rw [d hx, dist_comm z.ker,d hy,ker_rank,ker_rank,ker_rank]
    linarith

variable {l : Filter ι} {a b : ι → Mor X X} {p q : Mor X X}

theorem close {s : ℝ} (ha : Tendsto (fun i => r (a i)) l (𝓝 s))
    (hb : Tendsto (fun i => r (b i)) l (𝓝 s))
    (hab : Tendsto (fun i => r (a i ≫ₐ b i)) l (𝓝 s))
    (comm : ∀ i, a i ≫ₐ b i = b i ≫ₐ a i) :
    Tendsto (fun i => dist (a i).range (b i).range) l (𝓝 0) ∧
      Tendsto (fun i => dist (a i).ker (b i).ker) l (𝓝 0) := by
  have h := (ha.add hb).sub (hab.const_mul 2)
  rw [show s+s-2*s=0 by linarith] at h
  exact ⟨squeeze_zero (fun _ => dist_nonneg) (fun i => (estimates (comm i)).1) h,
    squeeze_zero (fun _ => dist_nonneg) (fun i => (estimates (comm i)).2) h⟩

theorem rank (h : Aim l a p) : Tendsto (fun i => r (a i)) l (𝓝 (r p)) :=
  (continuous_rk.tendsto _).comp h.range

theorem criterion (hi : p ≫ₐ p = p)
    (hc : ∀ i, p ≫ₐ a i = a i ≫ₐ p)
    (ha : Tendsto (fun i => r (a i)) l (𝓝 (r p)))
    (hm : Tendsto (fun i => r (a i ≫ₐ p)) l (𝓝 (r p))) :
    Aim l a p := by
  obtain ⟨h₁,h₂⟩ := close (b := fun _ => p) ha tendsto_const_nhds hm (fun i => (hc i).symm)
  exact ⟨hi,tendsto_iff_dist_tendsto_zero.mpr h₁,tendsto_iff_dist_tendsto_zero.mpr h₂,hc⟩

theorem mixed (h : Aim l a p) :
    Tendsto (fun i => r (a i ≫ₐ p)) l (𝓝 (r p)) := by
  have z := (continuous_rk.tendsto _).comp ((p.continuous_push.tendsto _).comp h.range)
  simpa only [Function.comp_def,← Mor.range_seq,h.idem] using! z

theorem map {D : Ac.{0}} [Abel D] [Measured D] {Y : D} (h : Aim l a p)
    (F : Mor X X → Mor Y Y) (mul : ∀ x y, F (x ≫ₐ y) = F x ≫ₐ F y)
    (s : ℝ) (scale : ∀ x, (len D).rk (F x) = s * r x) :
    Aim l (fun i => F (a i)) (F p) := by
  apply criterion
  · rw [← mul,h.idem]
  · intro i; rw [← mul,← mul,h.comm]
  · simp_rw [scale]; exact h.rank.const_mul _
  · simp_rw [← mul,scale]; exact h.mixed.const_mul _

omit [Measured C] in
private theorem preserve (ip : p ≫ₐ p = p) (iq : q ≫ₐ q = q) {f : Mor X X}
    (hr : f.push p.range ≤ q.range)
    (hk : f.push p.ker ≤ q.ker) : p ≫ₐ f = f ≫ₐ q := by
  refine Mor.ext fun x => ?_
  have pp : p (p x) = p x := by rw [← Mor.seq_apply,ip]
  have qq (y) : q (q y) = q y := by rw [← Mor.seq_apply,iq]
  have h₁ : f (p x) ∈ q.range := hr ⟨_,⟨x,rfl⟩,rfl⟩
  obtain ⟨y,hy⟩ := h₁
  have h₂ : f (p x - x) ∈ q.ker := hk ⟨_,by simp [pp],rfl⟩
  simpa [← hy,qq,sub_eq_zero] using h₂

omit [Measured C] in
private theorem eq_of (ip : p ≫ₐ p = p) (iq : q ≫ₐ q = q)
    (hr : p.range = q.range) (hk : p.ker = q.ker) : p = q :=
  by simpa using preserve (f := aid X) ip iq (by simp [hr]) (by simp [hk])

variable [l.NeBot]

theorem unique (h : Aim l a p) (k : Aim l a q) : p = q :=
  eq_of h.idem k.idem (tendsto_nhds_unique h.range k.range) (tendsto_nhds_unique h.ker k.ker)

theorem agree (h : Aim l a p) (k : Aim l b q) {s : ℝ}
    (ha : Tendsto (fun i => r (a i)) l (𝓝 s))
    (hb : Tendsto (fun i => r (b i)) l (𝓝 s))
    (hab : Tendsto (fun i => r (a i ≫ₐ b i)) l (𝓝 s))
    (c : ∀ i, a i ≫ₐ b i = b i ≫ₐ a i) :
    p = q := by
  obtain ⟨h₁,h₂⟩ := close ha hb hab c
  exact eq_of h.idem k.idem
    (tendsto_nhds_unique (h.range.congr_dist h₁) k.range)
    (tendsto_nhds_unique (h.ker.congr_dist h₂) k.ker)

attribute [local instance] RankMetric.orderClosedTopology

private theorem commute' (ip : p ≫ₐ p = p)
    (hr : Tendsto (fun i => (a i).range) l (𝓝 p.range))
    (hk : Tendsto (fun i => (a i).ker) l (𝓝 p.ker)) {f : Mor X X}
    (h : ∀ i, a i ≫ₐ f = f ≫ₐ a i) :
    p ≫ₐ f = f ≫ₐ p := by
  apply preserve ip ip
  · apply le_of_tendsto_of_tendsto' ((f.continuous_push.tendsto _).comp hr) hr
    intro i
    rw [Function.comp_apply,← Mor.range_seq,h]
    exact Mor.range_seq_le ..
  · rw [Mor.push_le_iff]
    apply le_of_tendsto_of_tendsto' hk ((f.continuous_pull.tendsto _).comp hk)
    intro i
    rw [Function.comp_apply,← Mor.ker_seq,← h]
    exact Mor.ker_le_seq ..
theorem commute (h : Aim l a p) {f : Mor X X}
    (c : ∀ i, a i ≫ₐ f = f ≫ₐ a i) :
    p ≫ₐ f = f ≫ₐ p := commute' h.idem h.range h.ker c

theorem commute₂ (h : Aim l a p) (k : Aim l b q)
    (c : ∀ i j, a i ≫ₐ b j = b j ≫ₐ a i) :
    p ≫ₐ q = q ≫ₐ p :=
  h.commute (fun i => (k.commute (fun j => (c i j).symm)).symm)

omit [l.NeBot] in
theorem aid_const : Aim l (fun _ => aid X) (aid X) :=
  ⟨Mor.aid_seq _,tendsto_const_nhds,tendsto_const_nhds,fun _ => rfl⟩

theorem seq (h : Aim l a p) (k : Aim l b q)
    (c : ∀ i j, a i ≫ₐ b j = b j ≫ₐ a i) :
    Aim l (fun i => a i ≫ₐ b i) (p ≫ₐ q) := by
  have t := h.commute₂ k c
  have u i := h.commute (fun j => c j i)
  have v i := k.commute (fun j => (c i j).symm)
  constructor
  · rw [Mor.seq_assoc,← Mor.seq_assoc q,← t,Mor.seq_assoc,k.idem,← Mor.seq_assoc,h.idem]
  · rw [t,Mor.range_seq]
    apply ((p.continuous_push.tendsto _).comp k.range).congr_dist
    apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_iff_dist_tendsto_zero.mp h.range)
    intro i
    rw [Function.comp_apply,dist_comm,← Mor.range_seq,← u,Mor.range_seq,Mor.range_seq]
    exact Mor.dist_push_le ..
  · rw [t,Mor.ker_seq]
    apply ((q.continuous_pull.tendsto _).comp h.ker).congr_dist
    apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_iff_dist_tendsto_zero.mp k.ker)
    intro i
    rw [Function.comp_apply,dist_comm,← Mor.ker_seq,v,Mor.ker_seq,Mor.ker_seq]
    exact Mor.dist_pull_le ..
  · intro i
    rw [Mor.seq_assoc,← Mor.seq_assoc q,v,Mor.seq_assoc,k.comm,← Mor.seq_assoc,h.comm,
      Mor.seq_assoc,← Mor.seq_assoc p,u,Mor.seq_assoc,Mor.seq_assoc]

private theorem idempotent {P K : Sb X}
    (h : (len C).sb K + (len C).sb P = len C X)
    (k : (len C).sb (P ⊓ K) = 0) :
    ∃ p : Mor X X, p ≫ₐ p = p ∧ p.range = P ∧ p.ker = K := by
  let f := P.incl ≫ₐ K.proj
  have m : r f = (len C).sb P := by
    unfold f
    have := (len C).rk_seq_add P.incl K.proj
    rwa [P.range_incl,K.ker_proj,k,add_zero,Length.rk_incl] at this
  have iso : f.IsIso :=
    (len_faithful C).isIso_iff.mpr ⟨m,
      m.trans (add_left_cancel (h.trans ((len C).add K.short)))⟩
  let p := K.proj ≫ₐ iso.iso.inv ≫ₐ P.incl
  refine ⟨p,?_,?_,?_⟩
  · have hf : P.incl ≫ₐ K.proj ≫ₐ iso.iso.inv ≫ₐ P.incl = P.incl := by
      rw [← Mor.seq_assoc]
      exact iso.iso.hom_inv_seq _
    unfold p
    rw [Mor.seq_assoc,Mor.seq_assoc,hf]
  · unfold p; rw [K.proj_epic.range_seq,iso.iso.inv_epic.range_seq,P.range_incl]
  · exact ((iso.iso.inv_monic.seq P.incl_monic).ker_seq K.proj).trans K.ker_proj

private theorem aux {S : Type} [MetricSpace S] [CompleteSpace S] (f : ι → S)
    (h : Tendsto (fun z => dist (f z.1) (f z.2)) (l ×ˢ l) (𝓝 0)) :
    ∃ P, Tendsto f l (𝓝 P) := by
  change ∃ P, l.map f ≤ 𝓝 P
  rw [← cauchy_iff_exists_le_nhds,cauchy_map_iff,
    tendsto_uniformity_iff_dist_tendsto_zero]
  exact ⟨inferInstance,h⟩

theorem exists_aim [LengthComplete C] {s : ℝ}
    (c : ∀ i j, a i ≫ₐ a j = a j ≫ₐ a i)
    (ha : Tendsto (fun i => r (a i)) l (𝓝 s))
    (hm : Tendsto (fun z => r (a z.1 ≫ₐ a z.2)) (l ×ˢ l) (𝓝 s)) :
    ∃ p, Aim l a p := by
  obtain ⟨cr,ck⟩ := close (l := l ×ˢ l) (a := fun z => a z.1) (b := fun z => a z.2)
    (ha.comp tendsto_fst) (ha.comp tendsto_snd) hm (fun _ => c ..)
  obtain ⟨P,hp⟩ := aux (fun i => (a i).range) cr
  obtain ⟨K,hk⟩ := aux (fun i => (a i).ker) ck
  have sum : rk K + rk P = len C X :=
    tendsto_nhds_unique
      (((continuous_rk.tendsto _).comp hk).add ((continuous_rk.tendsto _).comp hp))
      (tendsto_const_nhds.congr fun i => ((len C).ker_add_rk (a i)).symm)
  let := RankMetric.topologicalLattice (Sb X)
  have meet : rk (P ⊓ K) = 0 := by
    apply tendsto_nhds_unique ((continuous_rk.tendsto _).comp (hp.inf_nhds hk))
    have ht := ha.sub (hm.comp (tendsto_id.prodMk tendsto_id))
    rw [sub_self] at ht
    exact ht.congr (fun i => (eq_sub_of_add_eq' ((len C).rk_seq_add (a i) (a i))).symm)
  obtain ⟨p,e,rfl,rfl⟩ := idempotent sum meet
  exact ⟨_,e,hp,hk,fun i => commute' e hp hk (fun j => c j i)⟩

end Aim

end OAI.Probability.Langlands.Amal
