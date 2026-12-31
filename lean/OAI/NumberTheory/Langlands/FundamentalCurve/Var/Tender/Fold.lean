module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.Motion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.Neutral
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.Local

/-!
# Fold: matching through actual isomorphisms

Nozzles on two different objects, matched up to o(1) in the costs,
through an actual family of isomorphisms pushing cuts.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Tender

open scoped Ac
open ArithmeticIntersections Arith Spindle Filter Topology

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
  {X Y Z : Clear U R}
  {a : Nozzle D X} {b : Nozzle D Y} {c : Nozzle D Z}
  {e : IsoA X Y} {e' : IsoA Y Z}

structure Fold (a : Nozzle D X) (b : Nozzle D Y) (e : IsoA X Y) : Prop where
  diff : Tendsto (fun i => b.c i - a.c i) U.f (𝓝 0)
  push : ∃ f : ∀ i, IsoA (X.rep i) (Y.rep i),
    (clearPlan U R).map X Y (fun i => (f i).hom) = e.hom ∧
    ∀ᶠ i in U.f, (R.nGen.map (f i).hom).push (a.cut i) = b.cut i

namespace Fold

theorem congr {a' : Nozzle D X} (hd : Tendsto (fun i => a'.c i - a.c i) U.f (𝓝 0))
    (he : ∀ᶠ i in U.f, a.cut i = a'.cut i) :
    Fold a a' (.refl _) := by
  refine ⟨hd,fun i => .refl _,rfl,?_⟩
  filter_upwards [he] with i hi
  rw [IsoA.refl_hom, AF.map_aid, Mor.aid_push]
  exact hi

theorem refl (a : Nozzle D X) : Fold a a (.refl _) :=
  congr (by simp) (.of_forall fun _ => rfl)

theorem trans (h : Fold a b e) (h' : Fold b c e') :
    Fold a c (e.trans e') where
  diff := by simpa using h'.diff.add h.diff
  push := by
    obtain ⟨f,hf,hp⟩ := h.push
    obtain ⟨g,hg,hq⟩ := h'.push
    refine ⟨fun i => (f i).trans (g i),?_,?_⟩
    · rw [IsoA.trans_hom, ← hf, ← hg]
      exact (clearPlan U R).map_seq ..
    filter_upwards [hp,hq] with i hi hj
    rw [IsoA.trans_hom, AF.map_seq, Mor.seq_push, hi, hj]

theorem symm (h : Fold a b e) : Fold b a e.symm where
  diff := by simpa using h.diff.neg
  push := by
    obtain ⟨f,hf,hp⟩ := h.push
    have he : (clearPlan U R).iso X Y f = e := IsoA.ext hf
    refine ⟨fun i => (f i).symm, by subst e; rfl, ?_⟩
    filter_upwards [hp] with i hi
    rw [← hi, ← Mor.seq_push, ← AF.map_seq, IsoA.symm_hom, IsoA.hom_inv, AF.map_aid,
      Mor.aid_push]

private theorem pay_eq (i) (f : IsoA (X.rep i) (Y.rep i))
    (h : (R.nGen.map f.hom).push (a.cut i) = b.cut i)
    (J : CutTilt (Sb ((Dye X).rep i))) (t : ℝ) :
    pay a (t + (b.c i - a.c i)) i J =
      pay b t i (J.refMap (R.nGen.map f.hom).push) := by
  have hm := R.exact_nGen.map_monic f.hom_monic
  have hd (s) : (purse Y i).d ((R.nGen.map f.hom).push s) = (purse X i).d s :=
    Bundle.d_push _ _ (Bundle.satMono_of_isIso _ _ (R.nObj.map_isIso f.hom_isIso)) s
  have e : (R.nGen.map f.hom).pull ∘ (R.nGen.map f.hom).push = id :=
    funext hm.pull_push
  rw [pay, pay, ← h, cap_push (A := purse X i) (B := purse Y i) hm hd,
    ← CutTilt.refMap_comp, e, CutTilt.refMap_id]
  congr 1
  ring


private theorem diff' (h : Fold a b e) (t : ℝ) :
    Tendsto (fun i => t + (b.c i - a.c i)) U.f (𝓝 t) := by
  simpa using h.diff.const_add t

variable [NozzleAPI] [U.CI]

theorem soft [OnClock D] (h : Fold a b e) (ha : Soft a) : Soft b := by
  obtain ⟨f,_,hp⟩ := h.push
  have lim (t : ℝ) : Tendsto (tab b t) U.f (𝓝 (max t 0 * len _ Y)) := by
    rw [← (len _).iso e]
    refine (ha.tendsto_tab (h.diff' t)).congr' ?_
    filter_upwards [hp] with i hi
    simpa only [CutTilt.refMap_nil, pay_nil] using pay_eq i (f i) hi [] t
  exact soft_of_tab (by simpa [Small] using lim 0) (by simpa using lim 1)

theorem buy_eq [OnClock D] (h : Fold a b e) (ha : Soft a)
    (t : ℝ) (J : CutTilt (Sb X)) :
    buy b t (J.refMap e.hom.push) = buy a t J := by
  obtain ⟨f,hf,hp⟩ := h.push
  choose g hg using (clearPlan U R).sub_surjective X
  have he : (fun x => (clearPlan U R).sub Y fun i => (f i).hom.push (g x i)) = e.hom.push := by
    funext x
    rw [(clearPlan U R).sub_push, hf, hg]
  have hl := (h.soft ha).tendsto_buy J (fun x i => (f i).hom.push (g x i))
    (tendsto_const_nhds (x := t))
  rw [he] at hl
  have ht := ha.tendsto_buy J g (h.diff' t)
  rw [show (fun x => (clearPlan U R).sub X (g x)) = id from funext hg, CutTilt.refMap_id] at ht
  refine tendsto_nhds_unique hl (ht.congr' ?_)
  filter_upwards [hp] with i hi
  rw [pay_eq i (f i) hi, ← CutTilt.refMap_comp]
  simp only [R.exact_nGen.sub_push, Function.comp_def]

end Fold

theorem Soft.exact [OnClock D] [NozzleAPI] [U.CI] (ha : Soft a) :
    ∃ b, Settles a b ∧ b.c = a.c := by
  obtain ⟨b,h⟩ := ha
  let b' : Nozzle D X := ⟨a.c,b.k⟩
  have f : Fold b b' (.refl _) := .congr h.diff (.of_forall fun _ => rfl)
  refine ⟨b',⟨h.small,⟨h.hard.finite, h.hard.full, ?_, (f.soft h.hard.soft).small⟩,
    by simp [b'], h.below⟩,rfl⟩
  exact score_near _ f.diff h.hard.score

end Tender
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
