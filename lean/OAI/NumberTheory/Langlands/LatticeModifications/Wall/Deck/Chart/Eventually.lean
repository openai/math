module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Melody
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStageExist

/-!
# Uniform short arcs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

namespace Deck.Chart

open AlgebraicGeometry.Langlands

open Filter
open scoped Ultra

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
  {O : Layer S} {σ : Type} {Y : Deck O σ} {W : Setting R} {r : Reading W O}
  {ct : Y.Activation r C}
  {D : CFF.FunctionField R.k} {T : Finset D.Places}
  {b : BG Y.special D T} {j : Y.Chart b} {U : Finset D.Places} {δ : ℝ}

/-- Uniformity from slides. -/
lemma Slide.uniform (hδ : 0 < δ)
    {P : ℝ → (x : j.Arc ct U δ) → x.Spot → Prop}
    (mono : ∀ {e e' x z}, 0 < e → e ≤ e' → P e' x z → P e x z)
    (h : ∀ {Δ : UFrame ℕ} (s : j.Slide ct Δ U δ),
      ∃ e > 0, ∀ᶠ i in Δ.f, P e (s.x i) (s.z i)) :
    ∃ e > 0, ∀ (x : j.Arc ct U δ) (z : x.Spot), LegsBound x.Γ U e → P e x z := by
  by_contra! neg
  obtain ⟨u,-,pu,tu⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose x z l n using fun i => neg _ (pu i)
  let Δ : UFrame ℕ := ⟨Ultrafilter.of atTop⟩
  have ev e (he : 0 < e) : ∀ᶠ i in Δ.f, u i ≤ e :=
    Ultrafilter.of_le _ (tu.eventually (ge_mem_nhds he))
  let s : j.Slide ct Δ U δ := ⟨hδ,x,z,by
    intro e he
    filter_upwards [ev e he] with i hi
    exact fun w hw y => (l i w hw y).trans hi⟩
  obtain ⟨e,he,h⟩ := h s
  obtain ⟨i,hi,li⟩ := (h.and (ev e he)).exists
  exact n i (mono (pu i) li hi)

lemma Slide.eventual (hδ : 0 < δ)
    {P : (x : j.Arc ct U δ) → x.Spot → Prop}
    (h : ∀ {Δ : UFrame ℕ} (s : j.Slide ct Δ U δ), ∀ᶠ i in Δ.f, P (s.x i) (s.z i)) :
    ∃ e > 0, ∀ (x : j.Arc ct U δ) (z : x.Spot), LegsBound x.Γ U e → P x z :=
  Slide.uniform (P := fun _ => P) hδ (fun _ _ he => he) (fun s => ⟨_,zero_lt_one,h s⟩)

variable {I : Type} {Δ : UFrame I}

lemma Slide.error (s : j.Slide ct Δ U δ) (a : j.algebra) :
    ∃ e > 0, ∀ᶠ i in Δ.f,
      ‖((s.x i).sample (s.z i) a : F.K) - D.eval (s.β i) (j.bg a)‖ ≤ Real.exp (-e) := by
  obtain ⟨P⟩ := TwoStage.nonempty F Δ
  have h : P.spec (s.coord P a - s.mist.reg P (j.bg a)) = 0 :=
    (map_sub ..).trans (sub_eq_zero.mpr (ConcreteCategory.congr_hom (s.spec_coord P) a))
  rw [P.spec_zero, map_sub, s.generic_coord, s.mist.generic_reg, Δ.cls_sub, F.faint_cls] at h
  obtain ⟨c,c1,ev⟩ := h
  obtain ⟨d,hd,d1⟩ := exists_between (max_lt c1 zero_lt_one)
  obtain ⟨cd,h0⟩ := max_lt_iff.mp hd
  refine ⟨_, neg_pos.mpr (Real.log_neg h0 d1), ?_⟩
  rw [neg_neg, Real.exp_log h0]
  exact ev.mono fun _ hi => hi.trans cd.le

variable (j ct U)

lemma short_coordinates (hδ : 0 < δ) (a : j.algebra) :
    ∃ e > 0, ∀ x : j.Arc ct U δ, LegsBound x.Γ U e →
      ‖(x.y a : (F.perf x.A).B) - F.evalReg D x.Γ x.sub (j.bg a)‖ ≤ Real.exp (-e) := by
  obtain ⟨e,pe,h⟩ := Slide.uniform (P := fun e (x : j.Arc ct U δ) z =>
      ‖(x.sample z a : F.K) - D.eval (x.Γ.branch z) (j.bg a)‖ ≤ Real.exp (-e)) hδ
    (fun _ he hi => hi.trans (Real.exp_le_exp.mpr (neg_le_neg he))) (fun s => s.error a)
  refine ⟨e,pe,fun x hx => (Ban.norm_le_iff (Real.exp_pos _).le).mpr fun z => ?_⟩
  change ‖(F.eval z).app _‖ ≤ _
  rw [map_sub, F.eval_evalReg]
  exact h x z hx

lemma short_coordinates_many (hδ : 0 < δ) (t : Finset j.algebra) :
    ∃ e > 0, ∀ x : j.Arc ct U δ, LegsBound x.Γ U e → ∀ a ∈ t,
      ‖(x.y a : (F.perf x.A).B) - F.evalReg D x.Γ x.sub (j.bg a)‖ ≤ Real.exp (-e) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨_,zero_lt_one,by simp⟩
  | @insert a _ _ ih =>
    obtain ⟨u,pu,hu⟩ := ih
    obtain ⟨v,pv,hv⟩ := short_coordinates ct j U hδ a
    refine ⟨_, lt_min pu pv, fun x hx c hc => ?_⟩
    rcases Finset.mem_insert.mp hc with rfl|hc
    · exact (hv x (fun _ hw y => (le_min_iff.mp (hx _ hw y)).2)).trans
        (Real.exp_le_exp.mpr (neg_le_neg (min_le_right ..)))
    · exact (hu x (fun _ hw y => (le_min_iff.mp (hx _ hw y)).1) c hc).trans
        (Real.exp_le_exp.mpr (neg_le_neg (min_le_left ..)))

private lemma read_vec {A : R.Alg} (φ : j.algebra ⟶ A) (i : σ) :
    φ (core.proj R.p _ (Y.vec.app j.render i)) =
      core.proj R.p _ (Y.vec.app (Y.space.map φ j.render) i) := by
  rw [Y.vec.naturality]
  exact ConcreteCategory.congr_hom (core.map_proj _ _).symm _

lemma short_vec [Finite σ] (hδ : 0 < δ)
    (h : ∀ i, Y.vec.app (Y.spIncl.app b.main.pt) i = 0) :
    ∃ e > 0, ∀ x : j.Arc ct U δ, LegsBound x.Γ U e → ∀ i,
      ‖(core.proj R.p _ (Y.vec.app x.point i) : (F.perf x.A).B)‖ ≤ Real.exp (-e) := by
  let a i := core.proj R.p _ (Y.vec.app j.render i)
  obtain ⟨e,pe,he⟩ := j.short_coordinates_many ct U hδ (Set.finite_range a).toFinset
  refine ⟨e,pe,fun x hx i => ?_⟩
  have t := he x hx (a i) ((Set.Finite.mem_toFinset _).mpr ⟨i,rfl⟩)
  have hh : j.bg (a i) = (0 : D.Reg T) := by
    dsimp only [a]
    rw [read_vec, j.lift, h]
    exact (core.proj _ _).hom.map_zero
  rw [hh, show (0 : D.Reg T) = (0 : D.reg _) from rfl, map_zero, sub_zero] at t
  rw [Arc.point, ← read_vec]
  exact t

end Deck.Chart
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
