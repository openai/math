module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedStandard
public import OAI.NumberTheory.Langlands.LatticeModifications.Bounded
public import OAI.NumberTheory.Langlands.AG.Cancel
public import OAI.NumberTheory.Langlands.AG.Op.Post

/-! # Bounded generators for marked classes -/

@[expose] public section
noncomputable section
universe u
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E}
    {u v w : List (Step n E)} {S T : Space k} {a b c : ℕ}

variable (p k n E) [ChowBM k] in
class MarkProper : Prop where
  proper (σ : Equiv.Perm E) (w : List (Step n E)) (a : ℕ) :
    BProper (bounded p k σ w a).toPt
  mapsBounded {σ : Equiv.Perm E} {w : List (Step n E)} {T : Space k}
      (ht : BProper T.toPt) (f : T ⟶ marked p k σ w) :
    ∃ a, marked.MapsBounded f a

variable [ChowBM k] [MarkProper p k n E]

namespace bounded

lemma proper : BProper (bounded p k σ w a).toPt := MarkProper.proper ..

instance instGood [BMLaws (Space k)] [Good (pt k)] : Good (bounded p k σ w a) :=
  (proper (k := k)).rep.source

lemma proper_in [BMLaws (Space k)] [ProperCancel (Space k)]
    {g : T ⟶ bounded p k σ w a} (ht : BProper T.toPt) : BProper g :=
  .of_comp (g := toPt _) ht proper.rep

end bounded

namespace MarkCH
variable [Finite E] [Biv (Space k)] [Good (pt k)]
    {W : Type u} [AddCommGroup W] [Module ℂ W]
    (ρ : J p k n σ →* Module.End ℂ W)
    {M : Type*} [AddCommGroup M] [Module ℂ M]

def inject : Op (bounded p k σ w a).toPt →ₗ[ℚ] W →ₗ[ℂ] MarkCH ρ w :=
  of ρ bounded.proper (bounded.ι ..) ∘ₗ Op.onClass (ptClass k) _

lemma inject_eq (x : Op (bounded p k σ w a).toPt) :
    inject ρ x = of ρ bounded.proper (bounded.ι ..) (x.eval (ptClass k)) := rfl

variable [ProperCancel (Space k)]

lemma inject_post (g : T ⟶ bounded p k σ w a) (ht : BProper T.toPt)
    (x : Op T.toPt) :
    inject ρ (x.post g rfl) = of ρ ht (g ≫ bounded.ι ..) (x.eval (ptClass k)) := by
  have hg : BProper g := bounded.proper_in ht
  erw [inject_eq, Op.post_eval _ hg bounded.proper.rep, push _ hg _ ht]

lemma inject_expand (h : a ≤ b) (x : Op (bounded p k σ w a).toPt) :
    inject ρ (x.post (bounded.expand p k σ w h) rfl) = inject ρ x :=
  inject_post _ _ bounded.proper _

lemma inject_translate {j : J p k n σ} (h : j.Allows a b)
    (x : Op (bounded p k σ w a).toPt) (m : W) :
    inject ρ (x.post (bounded.translate w h) rfl) (ρ j m) = inject ρ x m := by
  rw [inject_post _ _ bounded.proper, bounded.translate_ι]
  exact translate ..


variable [ChowPointAPI k]

lemma of_eq_inject (ht : BProper T.toPt) {f : T ⟶ marked p k σ w}
    (h : marked.MapsBounded f a) (x : CH T) :
    of ρ ht f x = inject ρ ((ofCH _ x).post (bounded.lift h) rfl) := by
  have : Good T := ht.rep.source
  rw [inject_post _ _ ht, ofCH_eval, bounded.lift_ι]

lemma inject_ext {g g' : MarkCH ρ w →ₗ[ℂ] M}
    (h : ∀ (a) (x : Op (bounded p k σ w a).toPt) m,
      g (inject ρ x m) = g' (inject ρ x m)) : g = g' := by
  refine ext ρ fun T ht f x m => ?_
  obtain ⟨a,ha⟩ := MarkProper.mapsBounded ht f
  rw [of_eq_inject _ ht ha]; exact h ..

omit [ProperCancel (Space k)] in
lemma inject_grade {x : Op (bounded p k σ w a).toPt} {i : ℤ} (hx : x.HasDegree i) (m) :
    inject ρ x m ∈ grade ρ w (-i) := by
  rw [inject_eq, ← zero_sub]
  exact Coin.mem_grade _ _ _ _ (hx.eval (pt_duality k).degree) _

lemma grade_le_inject {i : ℤ} {s : Submodule ℂ (MarkCH ρ w)}
    (h : ∀ (a) (x : Op (bounded p k σ w a).toPt) (m), x.HasDegree (-i) → inject ρ x m ∈ s) :
    grade ρ w i ≤ s := by
  apply (Coin.grade_le ..).mpr
  intro T ht f x m hx
  have : Good T := ht.rep.source
  obtain ⟨a,ha⟩ := MarkProper.mapsBounded ht f
  change of ρ ht f x m ∈ s
  rw [of_eq_inject _ ht ha]
  exact h _ _ _ ((ofCH_degree hx).post _)

/-- A family on bounded pieces. Additivity in `Op` (equivalently rational linearity)
and complex linearity in the coefficients. -/
structure Family (w : List (Step n E)) (M : Type*) [AddCommGroup M] [Module ℂ M] where
  app : ∀ a, Op (bounded p k σ w a).toPt →+ (W →ₗ[ℂ] M)
  expand {a b : ℕ} (h : a ≤ b) (x : Op (bounded p k σ w a).toPt) :
    app b (x.post (bounded.expand p k σ w h) rfl) = app a x
  translate {a b : ℕ} {j : J p k n σ} (h : j.Allows a b)
      (x : Op (bounded p k σ w a).toPt) (m : W) :
    app b (x.post (bounded.translate w h) rfl) (ρ j m) = app a x m

namespace Family
variable {ρ} (F : Family ρ w M)

def put (ht : BProper T.toPt) (f : T ⟶ marked p k σ w) :
    Op T.toPt →+ (W →ₗ[ℂ] M) :=
  (F.app _).comp (Op.postₗ (bounded.lift (MarkProper.mapsBounded ht f).choose_spec) rfl).toAddMonoidHom

omit [Good (pt k)] [ChowPointAPI k] in
lemma put_eq (ht : BProper T.toPt) {f : T ⟶ marked p k σ w}
    (h : marked.MapsBounded f a) (x : Op T.toPt) :
    F.put ht f x = F.app a (x.post (bounded.lift h) rfl) := by
  suffices ∀ {b} (g : marked.MapsBounded f b),
      F.app _ (x.post (bounded.lift g) rfl) = F.app a (x.post (bounded.lift h) rfl) from this _
  have aux {b c} (le : b ≤ c) (g : marked.MapsBounded f b) (g' : marked.MapsBounded f c) :
      F.app c (x.post (bounded.lift g') rfl) = F.app b (x.post (bounded.lift g) rfl) := by
    erw [← F.expand le, Op.post_post _ (bounded.proper_in ht)
      (bounded.proper_in bounded.proper) bounded.proper.rep rfl rfl rfl]
    rfl
  intro b g
  exact (le_total a b).elim (fun le => aux le _ _) fun le => (aux le _ _).symm

def family : Coin.Family (fun j => marked.translate j w) ρ M where
  app ht f := (F.put ht f).comp (ofCH _).toAddMonoidHom
  push := by
    intro T U u hu f h₁ h₂ x
    have : Good T := h₁.rep.source
    have : Good U := h₂.rep.source
    have eq : ofCH U (BM.push u x) = (ofCH T x).post u rfl :=
      (pt_duality k).ext (by erw [ofCH_eval, Op.post_eval _ hu h₂.rep, ofCH_eval])
    obtain ⟨_,h⟩ := MarkProper.mapsBounded h₂ f
    simp only [AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, Function.comp_apply]
    erw [eq, F.put_eq _ h, F.put_eq _ (h.comp u),
      Op.post_post _ hu (bounded.proper_in h₂) bounded.proper.rep rfl rfl rfl]
    rfl
  act := by
    intro T f j ht x m
    obtain ⟨a,h⟩ := MarkProper.mapsBounded ht f
    obtain ⟨b,hj⟩ := j.exists_allows a
    simp only [AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, Function.comp_apply]
    erw [F.put_eq _ (h.translate hj), F.put_eq _ h, ← F.translate hj,
      Op.post_post _ (bounded.proper_in ht)
        (bounded.proper_in bounded.proper) bounded.proper.rep rfl rfl rfl]
    rfl

def lift : MarkCH ρ w →ₗ[ℂ] M := F.family.lift

lemma lift_inject (x : Op (bounded p k σ w a).toPt) (m) :
    F.lift (inject ρ x m) = F.app a x m := by
  unfold lift
  rw [inject_eq, Coin.Family.lift_of]
  simp only [family, AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, Function.comp_apply]
  rw [ofCH_eval_pt, F.put_eq _ bounded.ι_mapsBounded]
  erw [Op.post_id _ bounded.proper.rep]

end Family
end MarkCH
end OAI.NumberTheory.Langlands.LatticeModifications
