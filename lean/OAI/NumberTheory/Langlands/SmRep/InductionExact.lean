module

public import OAI.NumberTheory.Langlands.SmRep.InductionCell
public import OAI.NumberTheory.Langlands.SmRep.Admissible
public import OAI.NumberTheory.Langlands.SmRep.ExactOp

/-!
# Exactness of induction

The image after inducing a morphism is exactly the vectors taking values
in its image, both for induction and compact induction. The lifting can
even preserve support.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open _root_.Topology

variable [IsTopologicalGroup G]
variable {π σ τ : SmRep H} {f : H →ₜ* G}

lemma subsingleton_ind (f : H →ₜ* G) (h : Subsingleton π) :
    Subsingleton (π.ind f) :=
  ⟨fun _ _ => π.ext_ind f fun _ => h.elim _ _⟩

lemma subsingleton_cind (f : H →ₜ* G) (h : Subsingleton π) :
    Subsingleton (π.cind f) :=
  ⟨fun _ _ => π.ext_cind f fun _ => h.elim _ _⟩

variable [T2Space G] [TotallyDisconnectedSpace G] [LocallyCompactSpace G]

lemma subsingleton_ind_iff (π : SmRep H) (hf : IsInducing f) :
    Subsingleton (π.ind f) ↔ Subsingleton π :=
  ⟨fun _ => (π.evalInd_surjective hf 1).subsingleton, subsingleton_ind f⟩

lemma subsingleton_cind_iff (π : SmRep H) (hf : IsInducing f) :
    Subsingleton (π.cind f) ↔ Subsingleton π :=
  ⟨fun _ => (π.evalCind_surjective hf 1).subsingleton, subsingleton_cind f⟩

lemma nontrivial_ind_iff (π : SmRep H) (hf : IsInducing f) :
    Nontrivial (π.ind f) ↔ Nontrivial π := by
  simpa only [not_subsingleton_iff_nontrivial] using not_congr (π.subsingleton_ind_iff hf)

lemma nontrivial_cind_iff (π : SmRep H) (hf : IsInducing f) :
    Nontrivial (π.cind f) ↔ Nontrivial π := by
  simpa only [not_subsingleton_iff_nontrivial] using not_congr (π.subsingleton_cind_iff hf)

variable [IsTopologicalGroup H]

lemma Hom.lift_ind (T : π.Hom σ) (hf : IsClosedEmbedding f)
    (w : σ.ind f) (h : ∀ g, ∃ x, T x = σ.evalInd f g w) :
    ∃ v : π.ind f, T.ind f v = w ∧
      ∀ g, σ.evalInd f g w = 0 → π.evalInd f g v = 0 := by
  obtain ⟨K,hK,hw⟩ := (σ.ind f).exists_isCO_fixed w
  have aux (c : IndCell f K) : ∃ x : π.fixed (indStab f c.rep K),
      T x.val = σ.evalInd f c.rep w ∧ (σ.evalInd f c.rep w = 0 → x.val = 0) := by
    by_cases hc : σ.evalInd f c.rep w = 0
    · exact ⟨0, (map_zero T).trans hc.symm, fun _ => rfl⟩
    obtain ⟨x,e⟩ := h c.rep
    have hk := (indStab_co hf c.rep hK).isCompact
    refine ⟨⟨_, π.avg_mem hk x⟩, ?_, fun ee => (hc ee).elim⟩
    dsimp only
    rw [T.map_avg hk, e, σ.avg_fixed hk (evalInd_fixed hw _)]
  choose x hx hz using aux
  obtain ⟨v,hv,ev⟩ := exists_ind_of_cells hK.isOpen x
  refine ⟨v, fixed_ind_ext ((T.ind f).mem_fixed hv) hw (fun c => ?_), ?_⟩
  · rw [evalInd_ind, ev, hx]
  · intro g
    generalize hc : IndCell.mk f K g = c
    obtain ⟨a,k,hk,rfl⟩ := IndCell.mk_eq_mk.mp (hc.trans c.mk_rep.symm)
    rw [evalInd_cell hw _ _ hk, evalInd_cell hv _ _ hk,
      map_eq_zero_iff _ (σ.ρ_bijective _).injective, ev]
    intro e
    rw [hz c e, map_zero]

lemma Hom.lift_cind (T : π.Hom σ) (hf : IsClosedEmbedding f)
    (w : σ.cind f) (h : ∀ g, ∃ x, T x = σ.evalCind f g w) :
    ∃ v : π.cind f, T.cind f v = w ∧
      ∀ g, σ.evalCind f g w = 0 → π.evalCind f g v = 0 := by
  obtain ⟨v,e,hv⟩ := T.lift_ind hf (σ.cindToInd f w) h
  have hc : v ∈ π.compactSub f :=
    (mem_compactSub _).mpr ((boundedMod_cind w).mono fun g => mt (hv g))
  exact ⟨⟨v,hc⟩, Subtype.ext e, hv⟩

lemma Hom.range_ind (T : π.Hom σ) (hf : IsClosedEmbedding f) (w : σ.ind f) :
    (∃ v, T.ind f v = w) ↔ ∀ g, ∃ x, T x = σ.evalInd f g w := by
  constructor
  · rintro ⟨v,rfl⟩ g
    exact ⟨_, rfl⟩
  · intro h
    obtain ⟨v,e,_⟩ := T.lift_ind hf w h
    exact ⟨v,e⟩

lemma Hom.surjective_ind (T : π.Hom σ) (hf : IsClosedEmbedding f)
    (h : Function.Surjective T) : Function.Surjective (T.ind f) :=
  fun w => (T.range_ind hf w).mpr fun _ => h _

lemma SES.ind {i : π.Hom σ} {p : σ.Hom τ} (h : SES i p) (hf : IsClosedEmbedding f) :
    SES (i.ind f) (p.ind f) where
  injective := i.injective_ind f h.injective
  exact w := by
    rw [i.range_ind hf]
    simp_rw [← h.exact, ← evalInd_ind]
    exact ⟨fun e g => by rw [e, map_zero],
      fun H => τ.ext_ind f fun g => by rw [H, map_zero]⟩
  surjective := p.surjective_ind hf h.surjective

lemma exactOp_ind (hf : IsClosedEmbedding f) : ExactOp (fun π : SmRep H => π.ind f) where
  zero h := subsingleton_ind f h
  ses h := .inl (h.ind hf).extension

lemma Hom.range_cind (T : π.Hom σ) (hf : IsClosedEmbedding f) (w : σ.cind f) :
    (∃ v, T.cind f v = w) ↔ ∀ g, ∃ x, T x = σ.evalCind f g w := by
  constructor
  · rintro ⟨v,rfl⟩ g
    exact ⟨_, rfl⟩
  · intro h
    obtain ⟨v,e,_⟩ := T.lift_cind hf w h
    exact ⟨v,e⟩

lemma Hom.surjective_cind (T : π.Hom σ) (hf : IsClosedEmbedding f)
    (h : Function.Surjective T) : Function.Surjective (T.cind f) :=
  fun w => (T.range_cind hf w).mpr fun _ => h _

lemma SES.cind {i : π.Hom σ} {p : σ.Hom τ} (h : SES i p) (hf : IsClosedEmbedding f) :
    SES (i.cind f) (p.cind f) where
  injective := i.injective_cind f h.injective
  exact w := by
    rw [i.range_cind hf]
    simp_rw [← h.exact, ← evalCind_cind]
    exact ⟨fun e g => by rw [e, map_zero],
      fun H => τ.ext_cind f fun g => by rw [H, map_zero]⟩
  surjective := p.surjective_cind hf h.surjective

lemma exactOp_cind (hf : IsClosedEmbedding f) : ExactOp (fun π : SmRep H => π.cind f) where
  zero h := subsingleton_cind f h
  ses h := .inl (h.cind hf).extension

end OAI.NumberTheory.Langlands.SmRep
