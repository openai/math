module

public import OAI.NumberTheory.RankCircuits.DeskTheory.API
public import OAI.NumberTheory.RankCircuits.Flow.Motion

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits


namespace Flow.Ctx.Dom

variable {F : Flow} {A B : Type} {c d e : Ctx F}
  {f : c.Ω → A} {g : d.Ω → A} {h : e.Ω → A}

lemma refl (c : Ctx F) (f : c.Ω → A) : c.Dom f c f :=
  ⟨subset_rfl, fun _ _ _ => le_rfl⟩

lemma trans (h₁ : c.Dom f d g) (h₂ : d.Dom g e h) : c.Dom f e h :=
  ⟨h₁.1.trans h₂.1, fun z _ a => (h₁.2 z a).trans (h₂.2 z a)⟩

lemma comp (h : c.Dom f d g) (a : A → B) :
    c.Dom (a ∘ f) d (a ∘ g) := by
  refine ⟨?_, fun z _ b => h.2 z (b ∘ a)⟩
  simpa only [Set.range_comp] using Set.image_mono (f := a) h.1

lemma le_ent [Laws F] (h : c.Dom f d g) : c.ent f ≤ d.ent g := by
  rw [← c.ent_prod_fst c, ← d.ent_prod_fst c]
  exact h.2 c (fun x _ => x)

end Flow.Ctx.Dom

namespace DeskTheory

open Spectrum Filter
open Flow (Ctx Ports Test Read Request)
open scoped NumberField RealInnerProductSpace Topology

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α β γ A B : Type}

lemma wt_pos (K : Type) [Field K] [NumberField K] : 0 < wt K := by
  rw [wt]
  exact inv_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)

namespace Desk

section
variable [Flow.Laws P.flow] (x : Desk P α)

lemma ht_nonneg : 0 ≤ x.ht := Flow.Laws.ht_nonneg x.bundle

lemma H_nonneg (f : α → A) : 0 ≤ x.H f := x.ctx.ent_nonneg f

lemma e_nonneg : 0 ≤ x.e := x.H_nonneg id

lemma H_le_e (f : α → A) : x.H f ≤ x.e := x.ctx.ent_comp_le f id

lemma H_inj {f : α → A} (h : Function.Injective f) : x.H f = x.e :=
  x.ctx.ent_comp_eq h id

lemma H_le (f : α → A) : x.H f ≤ Config.rangeLog f := Flow.Laws.size x.ctx f

lemma e_le : x.e ≤ Real.log (Nat.card α) := by
  simpa [Config.rangeLog] using x.H_le id

end

section
variable [Grading P] (x : Desk P α)

lemma liquid_mono : Monotone x.liquid :=
  fun _ _ h => Grading.liquid x (fun w => (h w).trans Test.fst_le)

lemma ht_le (t : Ticket K α) : x.ht ≤ x.liquid t :=
  x.liquid_mono (show 0 ≤ t from fun _ => Test.nonneg)

lemma liquid_nonneg (t) : 0 ≤ x.liquid t :=
  x.ht_nonneg.trans (x.ht_le t)

end

variable {x : Desk P α} {y : Desk P β} {z : Desk P γ}
         {f : α → A} {g : β → A} {h : γ → A} {F : Frame S} {n : F.M}

lemma Carries.refl (x : Desk P α) (f : α → A) : x.Carries f x f :=
  fun _ => .refl _ _

lemma Carries.trans (h₁ : x.Carries f y g) (h₂ : y.Carries g z h) : x.Carries f z h :=
  fun _ => (h₁ _).trans (h₂ _)

lemma Carries.comp (h : x.Carries f y g) (a : A → B) : x.Carries (a ∘ f) y (a ∘ g) :=
  fun _ => (h _).comp a

lemma Vanish.carry (h : x.Vanish f) (hc : x.Carries f y g) : y.Vanish g :=
  fun v F U i j a => (hc v).zero F U i j.hBd a (h v F U i j a)

lemma Wall.carry (h : x.Wall F n f) (hc : x.Carries f y g) : y.Wall F n g :=
  fun v U i j k a => (hc v).zero F U i j a (h v U i j k a)

lemma Confinement.carry (h : x.Confinement F n f) (hc : x.Carries f y g) :
    y.Confinement F n g :=
  fun v U i j k a => (hc v).zero F U i j.hBd a (h v U i j k a)

lemma Vanish.comp (h : x.Vanish f) (a : A → B) : x.Vanish (a ∘ f) :=
  fun v F U i j b => h v F U i j (b ∘ a)
lemma Wall.comp (h : x.Wall F n f) (a : A → B) : x.Wall F n (a ∘ f) :=
  fun v U i j k b => h v U i j k (b ∘ a)

lemma Confinement.comp (h : x.Confinement F n f) (a : A → B) :
    x.Confinement F n (a ∘ f) :=
  fun v U i j k b => h v U i j k (b ∘ a)

lemma forward (x : Desk P α) [Probing P] (v) : (x.world v).Forward :=
  (Probing.single x v).forward

abbrev packet (x : Desk P α) : Flow.Packet P.flow α where
  desk := x.bundle
  signal := id
  inj := Function.injective_id

end Desk

namespace Merge

variable {c : Ctx P.flow} {x : Desk P c.Ω}

lemma ht (h : Merge c x) : x.ht ≤ c.height := by
  simpa only [Pi.zero_apply, Test.zero_pull, Finset.sum_const_zero]
    using! h.liquid (fun _ => 0)

lemma joint_H (h : Merge c x) (z : Ctx P.flow) (f : c.Ω × z.Ω → A) :
    (x.ctx.prod z).ent f = (c.prod z).ent f := by
  rw [Ctx.ent, Ctx.ent, x.ctx.zero_prod, c.zero_prod]
  exact h.joint z none 0 _ _

lemma dom (h : Merge c x) (f : c.Ω → A) : x.ctx.Dom f c f :=
  ⟨subset_rfl, fun z _ _ => (h.joint_H z _).le⟩

lemma dom' (h : Merge c x) (f : c.Ω → A) : c.Dom f x.ctx f :=
  ⟨subset_rfl, fun z _ _ => (h.joint_H z _).ge⟩

end Merge

namespace Kernel

variable [Grading P] {x k : Desk P α} {f : α → A} {r : ℝ}

lemma liquid (h : Kernel x f k r) (t : Ticket K α) (a : Request P.flow) :
    k.liquid t + r + a.rebate x.ctx f ≤ x.liquid t := by
  have L := h.budget t (fun _ => 0) (fun _ => le_rfl) a
  simp only [zero_mul, Finset.sum_const_zero, mul_zero, add_zero] at L
  refine L.trans (Grading.liquid x (fun w => add_le_add le_rfl ?_))
  exact Test.exact_le.mpr (fun _ _ H => congrArg f (show id _ = _ from H.eq le_rfl))

lemma ht (h : Kernel x f k r) (a : Request P.flow) :
    k.ht + r + a.rebate x.ctx f ≤ x.ht := h.liquid 0 a

lemma liquid' (h : Kernel x f k r) (t : Ticket K α) :
    k.liquid t + r ≤ x.liquid t := by
  simpa [Request.rebate] using h.liquid t ⟨∅,0, by simp⟩

lemma ht' (h : Kernel x f k r) : k.ht + r ≤ x.ht := h.liquid' 0

end Kernel

namespace Block

variable {x : Desk P α} {f : α → A} {r ε : ℝ}

abbrev packet (b : Block x f r ε) : Flow.Packet P.flow (b.I → A) where
  desk := b.y.bundle
  signal a i := (a i).val
  inj := fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

lemma ht_div (b : Block x f r ε) :
    b.y.ht / (Fintype.card b.I : ℝ) ≤ r + ε :=
  (div_le_iff₀' (by positivity)).mpr b.ht

def grade [Grading P] (b : Block x f r ε) {k : Desk P α}
    (h : Kernel x f k r) (a : Request P.flow) : Flow.Grade x.bundle f a ε where
  I := b.I
  k := k.packet
  y := b.packet
  k_dom := h.dom
  k_entropy := h.e
  k_trivial := h.trivial
  y_dom := b.dom.comp (fun z i => (z i).val)
  y_entropy := b.e
  budget := by
    change k.ht + b.y.ht / _ + a.rebate x.ctx f ≤ x.ht + ε
    linarith only [b.ht_div, h.ht a]

end Block

instance [Grading P] : Flow.Good P.flow where
  fresh A _ _ := by
    obtain ⟨x,hx,h⟩ := Grading.fresh (P := P) A
    exact ⟨x.packet, Function.surjective_id, h, hx⟩
  pack c _ f := by
    obtain ⟨x,hx⟩ := Grading.merge c
    obtain ⟨y,hy⟩ := Grading.image x f
    exact ⟨⟨y.bundle,Subtype.val,Subtype.val_injective⟩,
      hy.dom.trans (hx.dom f), hy.e.trans (hx.H f), hy.ht.trans hx.ht⟩
  grade d _ f a ε hε := by
    obtain ⟨k,r,h,block⟩ := Grading.reveal d.2 f
    obtain ⟨b⟩ := block ε hε
    exact ⟨b.grade h a⟩

/-- Relabeling on an alphabet equivalence (new-to-old direction). -/
abbrev relabelCtx (x : Desk P α) (e : β ≃ α) : Ctx P.flow :=
  { x.ctx with Ω := β, symbols := e.trans x.ctx.symbols }

namespace Desk

variable [Grading P] (x : Desk P α) (e : β ≃ α)

def relabel : Desk P β :=
  (Grading.merge (relabelCtx x e)).choose

lemma relabel_merge : Merge (relabelCtx x e) (x.relabel e) :=
  (Grading.merge _).choose_spec

lemma carry_relabel : x.Carries id (x.relabel e) e :=
  (x.relabel_merge e).carry ()

lemma liquid_relabel (t : Ticket K α) :
    (x.relabel e).liquid (fun w => (t w).pull e) ≤ x.liquid t := by
  simpa only [Fintype.sum_unique] using! (x.relabel_merge e).liquid (fun _ => t)

lemma ht_relabel : (x.relabel e).ht ≤ x.ht := x.liquid_relabel e 0

lemma H_relabel (f : α → A) : (x.relabel e).H (f ∘ e) = x.H f :=
  ((x.relabel_merge e).H _).trans
    (Flow.Laws.reindex (relabelCtx x e) x.ctx (Equiv.refl _) e
      (fun _ => rfl) (fun _ _ => rfl) none 0 (.exact 1 f))

lemma e_relabel : (x.relabel e).e = x.e :=
  ((x.relabel e).H_inj e.injective).symm.trans (x.H_relabel e id)

lemma relabel_joint (z : Ctx P.flow) (f : α → z.Ω → A) :
    ((x.relabel e).ctx.prod z).ent (fun p => f (e p.1) p.2) =
      (x.ctx.prod z).ent (fun p => f p.1 p.2) := by
  refine ((x.relabel_merge e).joint_H z _).trans ?_
  exact Flow.Laws.reindex ((relabelCtx x e).prod z) (x.ctx.prod z)
    (Equiv.refl _) (e.prodCongr (.refl _)) (fun _ => rfl)
    (by rintro (_|_) _ <;> rfl) none 0 (.exact 1 (fun p => f p.1 p.2))

lemma relabel_dom : (x.relabel e).Dom e x id :=
  ⟨by simp, fun z _ f => (x.relabel_joint e z f).le⟩

lemma dom_relabel : x.Dom id (x.relabel e) e :=
  ⟨by simp, fun z _ f => (x.relabel_joint e z f).ge⟩

end Desk

end DeskTheory
end OAI.NumberTheory.RankCircuits
