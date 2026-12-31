module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Glaze.Tray
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.Cash
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Nozzle flattening
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Glaze
open scoped Ac
open ArithmeticIntersections Spindle Filter Topology

variable {I J : Type} [Serre.Available.{0}]
open Tender
variable {V : UFrame J} {U : UFrame I}

section
variable {G : Type} [TopologicalSpace G]
  {f : (Σ _ : J, I) → G} {g : J → G} {x : G}

omit [Serre.Available] in
lemma tendsto_last (h : ∀ᶠ j in V.f, Tendsto (fun i => f ⟨j,i⟩) U.f (𝓝 (g j)))
    (k : Tendsto g V.f (𝓝 x)) :
    Tendsto f (last V U).f (𝓝 x) := by
  intro s hs
  change ∀ᶠ ji in (last V U).f, f ji ∈ s
  apply V.eventually_bind.mpr
  filter_upwards [h,k.eventually (eventually_eventually_nhds.mpr hs)] with j hj gj
  exact hj gj

omit [Serre.Available] in
lemma of_tendsto_last [RegularSpace G]
    (h : ∀ᶠ j in V.f, Tendsto (fun i => f ⟨j,i⟩) U.f (𝓝 (g j)))
    (k : Tendsto f (last V U).f (𝓝 x)) :
    Tendsto g V.f (𝓝 x) := by
  intro s hs
  obtain ⟨t,ht,hc,hsub⟩ := exists_mem_nhds_isClosed_subset hs
  change ∀ᶠ j in V.f, g j ∈ s
  filter_upwards [h,V.eventually_bind.mp (k.eventually (eventually_mem_set.mpr ht))]
    with j hj tj
  exact hsub (hc.mem_of_tendsto hj tj)

end

variable {R : Arith} [R.Ambient]
  {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}

def powder (X : double V U R) (f : ∀ j, Nozzle D (X.rep j)) :
    Nozzle D (press V U R X) where
  c ji := (f ji.1).c ji.2
  k ji := (f ji.1).k ji.2

variable {X Y : double V U R} {A B : Clear (last V U) R}
  {f : ∀ j, Nozzle D (X.rep j)} {g : ∀ j, Nozzle D (Y.rep j)}
  {a : Nozzle D A} {b : Nozzle D B} {C : Raw (last V U) R}

def Echoes (X : double V U R) (f : ∀ j, Nozzle D (X.rep j)) (a : Nozzle D A) :=
  press V U R X = A ∧ HEq (powder X f) a

lemma Echoes.tensor (ha : Echoes X f a) (hb : Echoes Y g b) :
    Echoes (X ⊗ₒ Y) (fun j => (f j).tensor (g j)) (a.tensor b) := by
  obtain ⟨rfl,h⟩ := ha
  obtain ⟨rfl,k⟩ := hb
  rw [← eq_of_heq h, ← eq_of_heq k]
  exact ⟨rfl, HEq.rfl⟩

lemma Echoes.hard (ha : Echoes X f a)
    (hf : ∀ᶠ j in V.f, Hard (f j)) (h : ∀ j i, FiniteAt (f j) i) : Hard a := by
  obtain ⟨rfl,k⟩ := ha
  rw [← eq_of_heq k]
  constructor
  · exact fun ji => h ji.1 ji.2
  · erw [(V.rankedFlat_scales _ _).len_eq X]
    exact tendsto_last (hf.mono fun _ hj => hj.full) (V.ranked_transfers _ X)
  · exact tendsto_last (hf.mono fun _ hj => hj.score) tendsto_const_nhds
  · exact tendsto_last (hf.mono fun _ hj => hj.small) tendsto_const_nhds

private lemma paint_eq (tr : Tray X (Dye (press V U R X))) (s) :
    tr.paint s = (amber (last V U) R).toAF.sub
      ((press V U R).toAF.sub ((board V U R).sub X s)) :=
  (V.rankedFlat_scales _ _).exact.seq_sub _ _

lemma clear_paint (tr : Tray X C) (h : press V U R X = A) (e : IsoA (Dye A) C) (he : e.IsRefl)
    (k : Sb C) :
    ClearCut (e.inv.push k) ↔ ∃ s, tr.paint s = k := by
  subst A
  obtain ⟨rfl,rfl⟩ := he
  change ClearCut ((aid _).push k) ↔ _
  rw [Mor.aid_push]
  simp only [paint_eq]
  constructor
  · rintro ⟨l,rfl⟩
    obtain ⟨s,rfl⟩ := (clearPlan (last V U) R).sub_surjective _ l
    refine ⟨fun j => (clearPlan U R).sub _ (fun i => s ⟨j,i⟩),congrArg _ ?_⟩
    exact V.rankedFlat_sub _ _ X (fun j i => s ⟨j,i⟩)
  · rintro ⟨_,rfl⟩
    exact ⟨_,rfl⟩

variable [NozzleAPI] [U.CI]

private lemma tendsto_powder (hf : ∀ᶠ j in V.f, Hard (f j)) (h : Hard (powder X f))
    {α : Type} (L : CutTilt α) (s : α → ∀ j, Sb (X.rep j)) (t : ℝ) :
    Tendsto (fun j => buy (f j) t (L.refMap fun x => s x j)) V.f
      (𝓝 (buy (powder X f) t (L.refMap fun x =>
        (press V U R).toAF.sub ((board V U R).sub X (s x))))) := by
  let r := fun x => (press V U R).toAF.sub ((board V U R).sub X (s x))
  change Tendsto _ _ (𝓝 (buy _ _ (L.refMap r)))
  choose g hg using fun x j => (clearPlan U R).sub_surjective _ (s x j)
  have hr : r = fun x => (clearPlan (last V U) R).sub _ (fun ji => g x ji.1 ji.2) := by
    funext x
    unfold r
    rw [← funext (hg x)]
    exact V.rankedFlat_sub _ _ X (g x)
  rw [hr]
  refine of_tendsto_last ?_ (h.soft.tendsto_buy L _ tendsto_const_nhds)
  filter_upwards [hf] with j hj
  simp only [← hg]
  exact hj.soft.tendsto_buy L (fun x => g x j) tendsto_const_nhds

lemma Echoes.tendsto_buy (ha : Echoes X f a)
    (hf : ∀ᶠ j in V.f, Hard (f j)) (h : Hard a)
    (tr : Tray X C) (e : IsoA (Dye A) C) (he : e.IsRefl) (φ : Degree (Sb C))
    (hφ : ∀ k, φ (e.hom.push k) = a.d k)
    {α : Type} (L : CutTilt α) (s : α → ∀ j, Sb (X.rep j)) (t : ℝ) :
    Tendsto (fun j => buy (f j) t (L.refMap fun x => s x j)) V.f
      (𝓝 ((φ + (L.refMap fun x => tr.paint (s x)).charges).capacity ⊤ t)) := by
  obtain ⟨rfl,k⟩ := ha
  have := eq_of_heq k
  subst a
  obtain ⟨rfl,rfl⟩ := he
  let a := powder X f
  have heq : φ = a.degree := by
    ext k
    rw [a.degree_apply h.valid.degreeOK, ← hφ]
    exact congrArg φ (Mor.aid_push k).symm
  rw [heq, ← h.settles.cash_eq]
  simp only [paint_eq]
  let r := fun x => (press V U R).toAF.sub ((board V U R).sub X (s x))
  change Tendsto _ _ (𝓝 (cash _ _ (L.refMap ((amber _ _).toAF.sub ∘ r))))
  rw [CutTilt.refMap_comp, ← buy]
  exact tendsto_powder hf h L s t

end Glaze
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
