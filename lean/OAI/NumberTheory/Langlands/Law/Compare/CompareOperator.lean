module

public import OAI.NumberTheory.Langlands.Law.Compare.CompareSpan
public import OAI.NumberTheory.Langlands.UFrame.Moves
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-! # From spans to conjugacy of operator lists -/

namespace OAI.NumberTheory.Langlands.Law.Compare

open scoped Ac Topology
open Swap Filter

variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  {ι : Type} {H : Bool → A} (f : ∀ s, ι → Mor (H s) (H s)) {d : ℝ}

@[expose] public def conjugate : Prop :=
  ∃ (V : Bool → A)
    (e : IsoA (H false ⊗ₒ V false) (H true ⊗ₒ V true)),
    (∀ s, len A (V s) = 1) ∧
    ∀ i, f false i ▷ₐ V false ≫ₐ e.hom = e.hom ≫ₐ f true i ▷ₐ V true

theorem conjugate_of_span (hm : ∀ s, len A (H s) = d) (h : span f d 0) :
    conjugate f := by
  obtain ⟨V,X,p,w,k,m,z⟩ := h
  rw [add_zero] at k
  simp only [sub_zero] at m
  have hp s : (p s).IsIso := by
    rw [(len_faithful A).isIso_iff]
    refine ⟨le_antisymm ((len A).rk_le_src _) (k.trans (m s)),
      le_antisymm ((len A).rk_le_tgt _) ?_⟩
    rw [len_tObj,hm,w,mul_one]
    exact m s
  let e := (hp false).iso.symm.trans (hp true).iso
  have he : p false ≫ₐ e.hom = p true :=
    (hp false).iso.hom_seq_eq_iff.mpr rfl
  refine ⟨V,e,w,fun i => (hp false).cancel_left.mp ?_⟩
  obtain ⟨Y,a,b,q,l,u,v⟩ := z i
  rw [add_zero] at l
  have ha : a.Epic := by
    rw [(len_faithful A).epic_iff]
    apply le_antisymm ((len A).rk_le_tgt _)
    calc
      len A Y ≤ (len A).rk (a ≫ₐ q false) := by rw [u]; exact (l.trans k).trans (m false)
      _ ≤ _ := (len A).rk_seq_le_left ..
  have hq : q false ≫ₐ e.hom = q true := ha.cancel.mp (by rw [← Mor.seq_assoc,u,u,he])
  rw [← Mor.seq_assoc,← v,Mor.seq_assoc,hq,v,← Mor.seq_assoc,he]

variable [Serre.Available.{0}] {I : Type} (U : UFrame I)
local notation "P" => U.ranked (fun _ => A)
local notation "D" => U.rankedDiag A

theorem span_limit {r : I → ℝ} {t} (hr : Tendsto r U.f (𝓝 t)) (h : ∀ i, span f d (r i)) :
    span (H := fun s => D (H s)) (fun s k => (D).map (f s k)) d t := by
  choose v x p w l m h using h
  have T := U.ranked_transfers (fun _ => A)
  have build (a : I → A) {b : I → ℝ} {c} (hc : Tendsto b U.f (𝓝 c))
      (hb : ∀ i, len A (a i) ≤ b i) : (P).ok a :=
    ⟨_, (hc.eventually (ge_mem_nhds (lt_add_one _))).mono fun i => (hb i).trans⟩
  let V s := (P).obj (fun i => v i s) (build _ tendsto_const_nhds (fun i => (w i s).le))
  let X := (P).obj x (build _ (tendsto_const_nhds.add hr) l)
  let Z s := D (H s) ⊗ₒ V s
  refine ⟨V,X,fun s => (P).map X (Z s) (fun i => p i s),?_,?_,?_,?_⟩
  · exact fun s => tendsto_nhds_unique (T (V s)) (tendsto_const_nhds.congr (fun i => (w i s).symm))
  · exact le_of_tendsto_of_tendsto' (T X) (tendsto_const_nhds.add hr) l
  · exact fun s => le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hr) (T.rk ..) (fun i => m i s)
  intro k
  choose y a b q n u v' using fun i => h i k
  let Y := (P).obj y (build _ ((T X).add hr) n)
  refine ⟨Y,(P).map X Y a,(P).map X Y b, fun s => (P).map Y (Z s) (fun i => q i s),
    le_of_tendsto_of_tendsto' (T Y) ((T X).add hr) n, fun s => ?_, fun s => ?_⟩
  · rw [← (P).map_seq]
    exact congrArg _ (funext fun i => u i s)
  · dsimp only
    rw [U.rankedDiag_map,← (P).map_aid,← (P).map_tensor,← (P).map_seq,← (P).map_seq]
    exact congrArg _ (funext fun i => v' i s)

public theorem operator [Fintype ι] [QLinear A] [AllLengths A] [Swap.API] [U.CI]
    (seed : HasSeed A) (ha : Aligned (point f)) :
    conjugate (H := fun s => D (H s)) (fun s k => (D).map (f s k)) := by
  let d := len A (H false)
  have hm s : len A (H s) = d := ha.len_eq none (fun _ => rfl) s false
  refine conjugate_of_span _ (fun s => ((U.rankedDiag_scales A).len_eq _).trans (hm s)) ?_
  rcases ((len A).nonneg (H false) : 0 ≤ d).eq_or_lt with e|h
  · rw [show d = 0 from e.symm]
    refine ⟨fun _ => tUnit _, 0, fun _ => 0, fun _ => len_tUnit _, ?_, fun _ => ?_, fun _ => ⟨0,0,0,fun _ => 0,?_⟩⟩ <;>
      simp [Length.zero]
  obtain ⟨x,-,xp,hx⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one (α := ℝ))
  obtain ⟨n,hn⟩ := UFrame.CI.exists_tendsto U
  have k := (hx.comp hn).mul_const d
  rw [zero_mul] at k
  exact span_limit f U k (fun i => obtain_span f seed ha h hm (xp (n i)).1)

end OAI.NumberTheory.Langlands.Law.Compare

