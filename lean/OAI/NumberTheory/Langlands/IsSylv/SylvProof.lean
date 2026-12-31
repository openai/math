module

public import OAI.NumberTheory.Langlands.IsSylv.SylvRealize
public import OAI.NumberTheory.Langlands.Initial
public import OAI.NumberTheory.Langlands.RankQuot
import OAI.NumberTheory.Langlands.SylvBasic
import OAI.NumberTheory.Langlands.Corep
import OAI.NumberTheory.Langlands.RankQuotClosure

/-!
# Realizing a Sylvester rank

Instead of explicitly constructing a free abelian category then a Serre quotient,
work directly on the predicates in the initial PP system, evaluated using all
finitely presented functors. A Sylvester rank gives values for all such predicates,
using a cospan presentation. Every inclusion admits a witness by actual morphisms
(`Initial`); we exploit that witness to bound values via the triangular inequality.
Then rank quotient gives realization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.IsSylv

open scoped Ac
open bip

variable {C : Ac} {G : Type} [AddCommGroup G] {X Y Z : C}

/-- Rank assigned to a presentation: object rank plus range rank minus constraint rank. -/
def cost (r : {X Y : C} → Mor X Y → G) (p : Cospan X) : G :=
  r (aid X) + r p.g - r p.matrix

variable [PartialOrder G] {r : {X Y : C} → Mor X Y → G} (hr : IsSylv r)
include hr

theorem cost_range (f : Mor X Y) : cost r (.range f) = r f := by
  have h : r (desc (aid Y) f) = r (aid Y) := by
    refine le_antisymm (hr.le_tgt _) ?_
    simpa using hr.seq_right inl (desc (aid Y) f)
  change _ + r f - r (desc (aid Y) f) = r f
  rw [h, add_sub_cancel_left]


private theorem aug_rank (f : Mor X Y) (p : Cospan X) :
    r (p.map f).matrix = r (aid Y) + r p.matrix := by
  let h : Mor (bip X p.Z) Y := fst ≫ₐ f
  change r (desc inr (lift p.matrix h)) = _
  rw [← hr.diag]
  apply le_antisymm
  · apply hr.factor (lift (desc (aid _) h) snd) (lift snd fst)
    apply Mor.model_ext; simp [pp_chase]
  · apply hr.factor (lift (desc (aid _) (-h)) snd) (lift snd fst)
    apply Mor.model_ext; simp [pp_chase]

theorem cost_add (f : Mor X Y) (p : Cospan X) :
    cost r p = cost r (p.kernel f) + cost r (p.map f) := by
  have e1 : (p.kernel f).matrix = p.aug f := by
    change desc (lift p.f f) (p.g ≫ₐ inl) = lift (desc p.f p.g) (fst ≫ₐ f)
    apply Mor.model_ext; simp [pp_chase]
  have e2 : r (p.kernel f).g = r p.g :=
    hr.split_right p.g inl fst (by simp)
  rw [cost, cost, cost, hr.aug_rank, e2, e1]
  rw [add_sub_add_left_eq_sub]
  exact (sub_add_sub_cancel _ _ _).symm


variable [IsOrderedAddMonoid G]

theorem cost_mono {p q : Cospan X} (h : p.Implies q) : cost r p ≤ cost r q := by
  rw [cost, cost, sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le,
    add_assoc, add_assoc, add_le_add_iff_left,
    add_comm (r q.g)]
  obtain ⟨u,v,eq⟩ := h
  refine (hr.upper _ (fst ≫ₐ p.f) _).trans ?_
  rw [← hr.diag]
  -- (z,x,w) ↦ ((x,z), u(x,z)+w); diagonal; (a,b) ↦ (a, v(a)+b)
  let k : Mor (bip p.Z (bip X q.Z)) (bip X p.Z) := lift (snd ≫ₐ fst) fst
  apply hr.factor (lift k ((k ≫ₐ u) + (snd ≫ₐ snd))) (lift fst (desc v (aid _)))
  apply Mor.model_ext
  intro M
  simp only [k, Cospan.matrix, pp_chase]

  intro z x w
  refine ⟨add_comm .., ?_⟩
  have hz := congrArg (fun g => M.act g (M.pair x z)) eq
  simp only [Cospan.matrix, pp_chase] at hz
  rw [hz, ← add_assoc, sub_add_cancel]

theorem exists_initial_length {S : PP C} (hs : S.Initial) :
    ∃ L : S.Length G, L.Mono ∧ ∀ {X Y} (f : Mor X Y), L.rank f = r f := by
  have hp : ∀ {X} (p : S.pred X), ∃ a : Cospan X, a.eval S = p :=
    fun p => RawPP.Free.exists_eval hs.free p
  let v {X} (p : S.pred X) := cost r (hp p).choose
  have hv {X} (a : Cospan X) : v (a.eval S) = cost r a := by
    have e := (hp (a.eval S)).choose_spec
    exact le_antisymm (hr.cost_mono (hs.witness _ _ e.le)) (hr.cost_mono (hs.witness _ _ e.ge))
  let L : S.Length G :=
    { val := v
      bot := by
        intro X
        rw [← Cospan.eval_bot, hv, Cospan.bot, hr.cost_range, hr.zero]
      add := by
        intro X Y f p
        obtain ⟨a,rfl⟩ := hp p
        rw [← Cospan.eval_kernel, ← Cospan.eval_map, hv, hv, hv]
        exact hr.cost_add .. }
  refine ⟨L, ?_, ?_⟩
  · intro X p q e
    apply hr.cost_mono
    apply hs.witness
    rwa [(hp p).choose_spec, (hp q).choose_spec]
  · intro X Y f
    change v _ = _
    rw [← Cospan.eval_range, hv, hr.cost_range]


universe u
instance realization : Realization.{u} where
  exists_rep := by
    intro C G _ _ _ r hr
    obtain ⟨S,hs⟩ := PP.exists_initial C
    obtain ⟨L,hL,he⟩ := hr.exists_initial_length hs
    obtain ⟨T,⟨k⟩⟩ := hL.exists_quot
    refine ⟨T, RawPP.Free.of_surjective hs.free k.toHom k.surj, ?_⟩
    intro X Y f
    rw [← he, RawPP.Length.rank, RawPP.Length.rank, ← k.len_app,
      k.app_map, k.app_top]

end OAI.NumberTheory.Langlands.IsSylv
