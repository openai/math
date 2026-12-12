module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormAverage
public import OAI.NumberTheory.Transcendence.Geo.Kahler.Punctured

/-! # Reduction of the punctured-polydisc calculation to exhibiting invariant bases
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

namespace Punctured
open Function Form

variable {X : Type} [TopologicalSpace X] [Plots X]
  {Y : Type} [TopologicalSpace Y] [Plots Y]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Plots E] [IsSmoothModel E]
  {U : Opens X} {W : Opens Y}
  {I : Type} [LinearOrder I] {S : Finset I} {m : ℤ}

private def cut (s : Powers S m) : Finset S := s.val.subtype (· ∈ S)

private lemma cut_map (s : Powers S m) :
    (cut s).map (Embedding.subtype _) = s.val := by
  ext i
  simp [cut]
  exact fun h => s.property.1 h

private lemma cut_inj : Injective (cut (S:=S) (m:=m)) := by
  intro a b h
  apply Subtype.ext
  rw [← cut_map, ← cut_map b, h]

private lemma cut_surj (u : Finset S) (h : (u.card : ℤ) = m) :
    ∃ s : Powers S m, cut s = u := by
  let e := Embedding.subtype (· ∈ S)
  refine ⟨⟨u.map e, ?_, by rwa [Finset.card_map]⟩, ?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  · apply Finset.map_injective e
    exact cut_map _

private lemma cut_wedge {M : Type*} [Monoid M] (g : I → M) (s : Powers S m) :
    wedge g s = wedge (fun i : S => g i) (cut s) := by
  rw [← cut_map s,wedge,← Finset.map_sort _ _ (· ≤ ·) _ (fun _ _ _ _ => Iff.rfl), List.map_map]
  rfl

section
variable {t : I → Form X U}

private lemma conjugate_wedge
    (hn : ∀ i : S, bar (t i) = - t i) (s : Powers S m) :
    bar (wedge t s) = Cx.sign m • wedge t s := by
  refine powers_induction t s (fun k α => bar α = Cx.sign k • α) (by simp) ?_
  intro i hi k α h
  have hn' : bar (t i) = - t i := hn ⟨i,hi⟩
  rw [map_mul,hn',h,neg_mul,mul_smul_comm,Cx.sign_add,Cx.sign_one,neg_one_mul,neg_smul]

private lemma conjugate_gen (hd : ∀ i ∈ S, d (t i) = 0)
    (hn : ∀ i : S, bar (t i) = - t i) (s : Powers S m) :
    barCx.H m (gen t s) = Cx.sign m • gen t s := by
  rw [gen,barCx_cls _ (wedge_closed hd s),conjugate_wedge hn s]
  rw [← Int.cast_smul_eq_zsmul ℂ, cls_smul _ _ (wedge_closed hd s), Int.cast_smul_eq_zsmul]

end

variable [Fintype I]

private def combo (t : I → Form X U) (c : Powers S m → ℂ) : Form X U :=
  ∑ s, c s • wedge t s

private lemma cls_combo {t : I → Form X U} (hd : ∀ i ∈ S, d (t i) = 0)
    (c : Powers S m → ℂ) : cls m (combo t c) = ∑ s, c s • gen t s := by
  rw [combo,cls_sum]
  · exact Finset.sum_congr rfl fun s _ => cls_smul _ _ (wedge_closed hd s)
  · intro s _; rw [map_smul,wedge_closed hd s,smul_zero]

section
variable {V : Velocity E X} {o : X} {t : I → Form X}
    (b : Module.Basis S ℂ (Cov E))

private def readSymbol (V : Velocity E X) (o : X) (α : Form X)
    (s : Powers S m) : ℂ :=
  (Ext.basis b).repr (V.symbol o α) (cut s)

private lemma read_combo (hs : ∀ i : S, V.symbol o (t i) = Ext.ι (b i))
    (c : Powers S m → ℂ) :
    readSymbol b V o (combo t c) = c := by
  have he (s : Powers S m) : V.symbol o (wedge t s) = Ext.basis b (cut s) := by
    rw [cut_wedge,map_wedge,Ext.basis_sort]
    exact wedge_congr (fun i _ => hs i)
  funext s
  rw [readSymbol,combo,← Module.Basis.coord_apply,map_sum,map_sum]
  simp only [map_smul,he,Module.Basis.coord_apply,Module.Basis.repr_self_apply,
    cut_inj.eq_iff,smul_eq_mul]
  simp


omit [Fintype I] in
private lemma symbol_ext {α β : Form X}
    (da : α.HasDeg m) (db : β.HasDeg m)
    (e : readSymbol (m:=m) b V o α = readSymbol b V o β) :
    V.symbol o α = V.symbol o β := by
  apply (Ext.basis b).ext_elem
  intro u
  by_cases hu : (u.card : ℤ) = m
  · obtain ⟨s,rfl⟩ := cut_surj u hu
    exact congrFun e s
  · rw [(V.symbol_deg o da).repr_eq_zero b u hu,(V.symbol_deg o db).repr_eq_zero b u hu]

theorem Basis.of_invariant
    (hf : V.Full) (hg : V.Homogeneous o)
    (hi : ∀ i : S, V.Invariant (t i))
    (hd : ∀ i : S, (t i).HasDeg 1)
    (hn : ∀ i : S, bar (t i) = - t i)
    (hs : ∀ i : S, V.symbol o (t i) = Ext.ι (b i)) :
    Basis S t m := by
  have hc : ∀ i ∈ S, d (t i) = 0 := fun i h => hg.closed (hi ⟨i,h⟩)
  have di (c : Powers S m → ℂ) : (combo t c).HasDeg m :=
    hasDeg_sum (fun s _ => (wedge_degree (fun i h => hd ⟨i,h⟩) s).smul _)
  have ii (c : Powers S m → ℂ) : V.Invariant (combo t c) :=
    Velocity.invariant_sum fun s _ =>
      (powers_induction t s (fun _ => V.Invariant) V.invariant_one
        (fun i h _ _ => (hi ⟨i,h⟩).mul)).smul _
  refine ⟨⟨?_,?_⟩, conjugate_gen hc hn⟩

  · intro c c' e
    have e' := hg.ext_cls hf (ii c) (ii c') (di c) (di c') (by simpa [cls_combo hc] using e)
    rw [← read_combo b hs c,← read_combo b hs c',e']
  · intro x
    obtain ⟨α,ia,da,_,rfl⟩ := V.exists_invariant hf x
    have e := hg.ext_symbol (ii (readSymbol b V o α)) ia
      (symbol_ext b (di _) da (read_combo b hs _))
    exact ⟨_,(cls_combo hc _).symm.trans (congrArg (cls m) e)⟩

end

theorem Basis.of_pull {t : I → Form X U} (hd : ∀ i : S, d (t i) = 0)
    {f : Y → X} (hf : SmoothOn f W) (mf : MapsTo f W U)
    (he : Bijective ((pullCx f hf mf).H m))
    (hb : Basis S (fun i => pull f hf mf (t i)) m) :
    Basis S t m := by
  have g (s : Powers S m) :
      (pullCx f hf mf).H m (gen t s) = gen (fun i => pull f hf mf (t i)) s := by
    rw [gen,pullCx_cls _ _ _ _ (wedge_closed (fun i h => hd ⟨i,h⟩) s),map_wedge,gen]
  constructor
  · apply Bijective.of_comp_iff' he _ |>.mp
    simpa only [comp_def,map_sum,(pullCx_linear f hf mf).H_smul,g] using hb.bijective
  · intro s
    apply he.1
    rw [map_zsmul,g,← hb.conj,← g]
    simp only [← AddMonoidHom.comp_apply,← Cx.Hom.comp_H,barCx_pull]

end Punctured
end OAI.NumberTheory.Transcendence.Analytic
