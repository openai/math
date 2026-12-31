module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Screen.Display
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rollup.Guards
import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.ConcreteBasic

/-! # Pencil rules from realization -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Screen.Display
open scoped Ac

variable {k V : Type} [Field k] {P : Pool V}
variable {C : Ac.{0}} [Tensor C] {L : V → C}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]
variable {d : Model k P} {s : Screen L d} {F : TFun C D}
variable {ι : Type} [Fintype ι]

theorem support (y : ι → d.R) : ∃ t, ∀ i, y i ∈ d.onWord t := by
  classical
  choose t h using fun i => d.cover (y i)
  exact ⟨_,fun i => d.mono (Finset.subset_biUnion_of_mem t (Finset.mem_univ i)) (h i)⟩

variable (h : s.Display F)
include h

theorem joint (s₀ t : Finset P.I) (dis : Disjoint s₀ t)
    (y : ι → d.R) (hy : ∀ i, y i ∈ d.onWord t)
    (hl : LeftCover y) :
    ∃ (v : P.Word) (f : ι → Mor (v.objAt L) (v.objAt L)),
      Disjoint v.rows s₀ ∧ (∀ i, h.hp v (f i) = y i) ∧ JointMono (fun i => F.map (f i)) := by
  classical
  obtain ⟨p,hp⟩ := avoiding (s₀ ∪ t)
  obtain ⟨q,fix,off⟩ := Rollup.splice (t : Set P.I) p
    (fun i hi => hp i (Finset.subset_union_right hi))
  have avoids (i) : q i ∉ s₀ := by
    by_cases hi : i ∈ t
    · rw [fix i hi]
      exact Finset.disjoint_right.mp dis hi
    · rw [off i hi]
      exact fun hh => hp i (Finset.subset_union_left hh)
  obtain ⟨z,hz⟩ := hl
  replace hz : ∑ i, d.move q (z i) * y i = 1 := by
    have e (i) : d.move q (y i) = y i :=
      (d.move_congr (q := 1) (hy i) fix).trans (d.move_one _)
    simpa only [map_sum,map_mul,e,map_one] using congrArg (d.move q) hz
  obtain ⟨a,ha⟩ := support z
  obtain ⟨v,hv⟩ := P.exists_word (t ∪ a.map q.emb)
  have sub : t ⊆ v.rows := hv.symm ▸ Finset.subset_union_left
  have sub' : a.map q.emb ⊆ v.rows := hv.symm ▸ Finset.subset_union_right
  choose f hf using fun i => h.exists_put v (d.mono sub (hy i))
  choose g hg using fun i => h.exists_put v (d.mono sub' (d.move_mem q (ha i)))
  refine ⟨v,f,?_,hf,?_⟩
  · rw [hv, Finset.disjoint_union_left]
    refine ⟨dis.symm, Finset.disjoint_left.mpr fun i hi => ?_⟩
    obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp hi
    exact avoids j
  · have hc : ∑ i, g i * f i = 1 := by
      have he : h.hp v (∑ i, g i * f i) = h.hp v 1 := by
        rw [map_sum,map_one]
        simp only [map_mul,hp_apply,hg,hf]
        exact hz
      exact h.inj v he
    intro x hx
    replace hc := congrArg (fun e => F.map e x) hc
    simpa [hx] using hc.symm

theorem commute (v : P.Word) (f g : Mor (v.objAt L) (v.objAt L))
    (hc : Commute (h.hp v f) (h.hp v g)) : Commute (F.map f) (F.map g) := by
  have he : h.hp v (f*g) = h.hp v (g*f) := by rw [map_mul,map_mul,hc.eq]
  exact Commute.map (h.inj v he) (F.endHom _)

variable [TensorMeasured D] [HaveDiffuse]

theorem pencils : d.Pencils where
  diffuse_unit {s₀ x} hx {t} ht {n} y hy hc hl := by
    obtain ⟨u,rfl⟩ := P.exists_word s₀
    obtain ⟨g,rfl⟩ := h.exists_put u hx.mem
    obtain ⟨v,f,dis,hf,hm⟩ := h.joint _ _ ht y hy hl
    let w := v.pair u dis
    let z := ∑ i : Fin n, f i ⊗ₐ (g ^ (i : ℕ))
    have hz : h.hp w z = ∑ i : Fin n, h.hp u g ^ (i : ℕ) * y i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_pow,← hf,hp_apply,h.pair]
      exact d.commute (h.mem v _) (h.mem u _) dis
    have mono := pencil_monic ((h.diffuse_iff u g).mp hx) (fun _ => F (v.objAt L))
      (fun _ i => F.map (f i)) (fun _ => hm)
      (fun _ i j => h.commute _ (f j) (f i) (by rw [hf,hf]; exact hc ..))
    suffices (F.map z).Monic by
      rw [hp_apply] at hz
      simpa only [hz,hp_apply] using (h.unit_iff w z).mpr this
    refine (monic_transfer (F.mul _ _) ?_).mp mono
    rw [Mor.sum_seq, AF.map_sum, Mor.seq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hg : F.map (g ^ (i : ℕ)) = F.map g ^ (i : ℕ) :=
      map_pow (F.endHom _) _ _
    rw [← hg, F.mul_nat]
  cocountable {n} y hc hl := by
    obtain ⟨t,hy⟩ := support y
    obtain ⟨v,f,-,hf,hm⟩ := h.joint ∅ t (by simp) y hy hl
    choose z hz using fun a => h.exists_put v ((d.onWord v.rows).algebraMap_mem a)
    change ∀ a : k, h.hp v (z a) = algebraMap k d.R a at hz
    have hd (a b : k) (ne : a ≠ b) : (F.map (z a) - F.map (z b)).Monic := by
      rw [← AF.map_sub, ← h.unit_iff v]
      change IsUnit (h.hp v _)
      rw [map_sub,hz,hz,← map_sub]
      exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)).map _
    refine (pencil_cocountable (fun i => F.map (f i)) hm
      (fun i j => h.commute _ _ _ (by rw [hf,hf]; exact hc ..))
      (fun a => F.map (z a)) hd
      (fun a b => h.commute _ _ _ (by rw [hz]; exact Algebra.commutes ..))
      (fun a i => h.commute _ _ _ (by rw [hz]; exact Algebra.commutes ..))).mono ?_
    intro a ha hunit
    apply ha
    let q := ∑ i : Fin n, z a ^ (i : ℕ) * f i
    have eq : h.hp v q = ∑ i : Fin n, algebraMap k d.R a ^ (i : ℕ) * y i := by
      simp only [q,map_sum,map_mul,map_pow,hz,hf]
    rw [← eq,hp_apply,h.unit_iff]
    have fq : IsUnit (F.endHom _ q) := by
      simp only [q,map_sum,map_mul,map_pow]
      exact hunit
    exact ((Mor.isUnit_iff _).mp fq).monic
