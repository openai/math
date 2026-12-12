module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.UniquePullback
public import OAI.NumberTheory.Transcendence.Groups.RSys.ChevalleyDefs
import OAI.NumberTheory.Transcendence.Groups.Group.Quotient
import OAI.NumberTheory.Transcendence.Groups.Group.Image

/-! # Functoriality of maximal covers

The map on covers is obtained via a connected pullback.
The map has connected kernel since the target cover is maximal:
divide by the identity component of that kernel and use maximality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Groups Function

variable {n : Type} [DecidableEq n] [Fintype n]
    {G : Subgroup (GL n ℂ)}
    {n' : Type} [DecidableEq n'] [Fintype n']
    {G' : Subgroup (GL n' ℂ)}
    {m : Type} [DecidableEq m] [Fintype m]
    {H : Subgroup (GL m ℂ)}
    {m' : Type} [DecidableEq m'] [Fintype m']
    {H' : Subgroup (GL m' ℂ)}

variable {p : H →* G}

private lemma quotient [Chevalley] (h : QSurjection p) :
    ∃ (d : ℕ) (D : Subgroup (GL (Fin d) ℂ)) (f : H →* D) (e : D →* G),
      QSurjection f ∧ RationalCover e ∧
      f.ker = zIdentityComponent p.ker ∧ e.comp f = p := by
  have := h.source.closed.affine_subgroup
  let N := zIdentityComponent p.ker
  have : N.Normal := by
    rw [← Subgroup.normalizer_eq_top_iff]
    apply top_unique
    exact le_trans (Subgroup.normalizer_eq_top p.ker).ge
      (normalizer_le_normalizer_zIdentityComponent p.ker)
  have hd : DefinedOver ℚ (SetLike.coe (N.map H.subtype)) := by
    rw [(regular_subgroup_subtype H).map_zIdentityComponent h.regular.zClosed_ker]
    apply DefinedOver.zIdentityComponent
    intro σ hσ
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨⟨_, h.source.defined σ hσ x.prop⟩, ?_, rfl⟩
    exact MonoidHom.mem_ker.mpr (Subtype.ext (by
      refine (h.rational.twist_eq hσ (x := x) rfl).symm.trans ?_
      rw [show p x = 1 from hx]
      exact twist_one _))
  obtain ⟨d,q,hq,hqr,hker⟩ :=
    h.source.defined.exists_quotient hd h.regular.zClosed_ker.zIdentityComponent
  let f := q.rangeRestrict
  have hf : QSurjection f := .from_range h.source q hq hqr
  have ker : f.ker = zIdentityComponent p.ker :=
    (MonoidHom.ker_rangeRestrict _).trans hker
  obtain ⟨e,he,eq⟩ := hf.factor h (ker.le.trans (zIdentityComponent_le _))
  refine ⟨d,_,f,e,hf,he.cover ?_,ker, MonoidHom.ext eq⟩
  have heker : e.ker = p.ker.map f := by
    conv_rhs => rw [← show e.ker.comap f = p.ker from by ext; simp [eq]]
    rw [Subgroup.map_comap_eq_self_of_surjective hf.surjective]
  have := hf.target.closed.affine_subgroup
  have hi : zIdentityComponent e.ker = ⊥ := by
    rw [heker, ← hf.regular.map_zIdentityComponent h.regular.zClosed_ker,
      ← ker]
    simp
  have hm := (zOpen_zIdentityComponent e.ker).finiteIndex
  rw [hi, Subgroup.bot_subgroupOf] at hm
  rw [Subgroup.finiteIndex_iff, Subgroup.index_bot] at hm
  exact Nat.finite_of_card_ne_zero hm

lemma IsMaxCover.connected_kernel [Chevalley]
    {μ : ℂˣ → GL n ℂ} (h : IsMaxCover p μ)
    {L : H' →* H} (hL : QSurjection L) (hl : Root.Lifts (p.comp L) μ) :
    ZConnected (SetLike.coe L.ker) := by
  obtain ⟨d,D,f,e,hf,he,ker,rfl⟩ := quotient hL
  have hi : Injective e := by
    obtain ⟨ν,hν,eν⟩ := hl
    exact h.injective he ⟨f.comp ν, hf.regular.comp hν, eν⟩
  have hz := zConnected_zIdentityComponent (e.comp f).ker
  rwa [← ker, ← MonoidHom.ker_comp_of_injective f e hi] at hz

theorem Functorial.assemblyStep [Chevalley] : Functorial := by
  intro n _ _ G n' _ _ G' m _ _ H m' _ _ H' μ μ' f p p' hf h h'
  obtain ⟨ν,hν,eν⟩ := h.lifts
  obtain ⟨ν',hν',eν'⟩ := h'.lifts
  have hs : QSurjection f :=
    ⟨h.cover.surjection.target,hf.regular,hf.rational,hf.surjective⟩
  have ec (t) : (f.comp p) (ν t) = p' (ν' t) := by
    obtain ⟨g,hg,hg'⟩ := hf.compatible t
    exact (congrArg f (Subtype.ext ((eν t).trans hg.symm))).trans
      (Subtype.ext (hg'.trans (eν' t).symm))
  obtain ⟨D,e,e',square⟩ := (hs.comp h.cover.surjection).exists_pullback h'.cover
  have hi : Injective e := by
    obtain ⟨u,hu,eu⟩ := square.cochar ν ν' hν hν' ec
    refine h.injective square.first ⟨u,hu,fun t => ?_⟩
    rw [MonoidHom.comp_apply, eu, eν]
  obtain ⟨L,hL,eL⟩ := square.first.surjection.factor square.second
    (by rw [(MonoidHom.ker_eq_bot_iff e).mpr hi]; exact bot_le)
  have over (x) : p' (L x) = f (p x) := by
    obtain ⟨x,rfl⟩ := square.first.surjective x
    rw [eL]
    exact (square.agree x).symm
  refine ⟨L,hL.regular,hL.rational,over,hL.surjective,?_,?_⟩
  · exact h'.connected_kernel hL ⟨ν, hν, fun t =>
      (congrArg Subtype.val ((over _).trans (ec t))).trans (eν' t)⟩
  · intro L' hL' hover
    exact MonoidHom.ext (h'.cover.ext_hom hL.source hL' hL.regular
      (fun x => (hover x).trans (over x).symm))

end OAI.NumberTheory.Transcendence.MumfordTate.J
