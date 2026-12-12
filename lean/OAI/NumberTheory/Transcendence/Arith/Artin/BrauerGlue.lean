module

public import OAI.NumberTheory.Transcendence.Arith.Artin.BrauerSupport
public import OAI.NumberTheory.Transcendence.Arith.Artin.BrauerNilpotent

/-!
# Gluing support from proper subgroups

Suppose for every proper subgroup H containing the center, our additive
invariant composed with induction from H is supported through q
(i.e. on irreps, vanishes except on those factoring through q).
Two criteria for deducing global support, assuming the group is
not nilpotent:
* kernel of q central;
* a connectivity property on proper subgroups.

Both use determination from proper subgroups containing the center
(by Brauer induction from nilpotent subgroups).

In the connectivity case, choose a proper subgroup hitting the quotient,
subtract off an invariant factoring through the quotient so as to have
complete vanishing on induction from that subgroup; propagate such
vanishing down along inclusions, up along inclusions preserving image
in the quotient, and by conjugation.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin

variable {k : Type} [Field k]
  {G Q : Type} [Group G] [Group Q]
  {M : Type*} [AddCommGroup M]

namespace Brauer

/-- Rules for propagating vanishing. -/
structure Propagation (q : G →* Q) (P : Subgroup G → Prop) : Prop where
  down {H K} : H ≤ K → P K → P H
  twist {H K} (g : G) : (∀ x ∈ H, g*x*g⁻¹ ∈ K) → P K → P H
  up {H K} : H ≤ K → Subgroup.center G ≤ K → K ≠ ⊤ →
    K.map q ≤ H.map q → P H → P K

/-- Connectivity criterion. -/
def Glues (q : G →* Q) : Prop :=
  ∃ B : Subgroup G, Subgroup.center G ≤ B ∧ B ≠ ⊤ ∧ B.map q = ⊤ ∧
    ∀ P, Propagation q P → P B →
      ∀ H, Subgroup.center G ≤ H → H ≠ ⊤ → P H

end Brauer


variable [TopologicalSpace G] [DiscreteTopology G] [Finite G] [CharZero k]

lemma character_push_conj (A : Artin k G) (g : G) :
    (A.push (MulAut.conj g).toMonoidHom).character = A.character := by
  rw [character_eq_iff]
  intro i
  rw [mult, pair_push_right]
  exact pair_congr_left _ (funext fun t => i.rep.character_conj g t)

def VanishesFrom (d : Artin k G → M) (H : Subgroup G) : Prop :=
  ∀ W : Artin k H, d W.pushSub = 0

def LocalSupport (q : G →* Q) (d : Artin k G → M) : Prop :=
  ∀ H : Subgroup G, Subgroup.center G ≤ H → H ≠ ⊤ →
    Supported (q.comp H.subtype).ker (fun W : Artin k H => d W.pushSub)

variable {d d' : Artin k G → M}

lemma VanishesFrom.down (hd : IsAdditive d) {H K : Subgroup G} (e : H ≤ K)
    (h : VanishesFrom d K) : VanishesFrom d H := by
  intro W
  obtain ⟨V,he⟩ := W.exists_pushSub H.subtype K (by rwa [Subgroup.range_subtype])
  exact (hd.congr he).trans (h V)


lemma VanishesFrom.twist (hd : IsAdditive d) {H K : Subgroup G} (g : G)
    (e : ∀ x ∈ H, g*x*g⁻¹ ∈ K)
    (h : VanishesFrom d K) : VanishesFrom d H := by
  intro W
  obtain ⟨V,hv⟩ := W.exists_pushSub ((MulAut.conj g).toMonoidHom.comp H.subtype) K (by
    rintro _ ⟨x,rfl⟩
    exact e _ x.prop)
  rw [← character_push_push, character_push_conj] at hv
  exact (hd.congr hv).trans (h V)

omit [CharZero k] [Finite G] in
private theorem IsAdditive.sub (hd : IsAdditive d) (hd' : IsAdditive d') :
    IsAdditive (fun A => d A - d' A) where
  base := by rw [hd.base, hd'.base, sub_zero]
  congr e := by rw [hd.congr e, hd'.congr e]
  prod _ _ := by rw [hd.prod, hd'.prod, add_sub_add_comm]

lemma eq_of_proper [IsAlgClosed k] (hn : ¬ Group.IsNilpotent G)
    (hd : IsAdditive d) (hd' : IsAdditive d')
    (h : ∀ H, Subgroup.center G ≤ H → H ≠ ⊤ →
      VanishesFrom (fun A => d A - d' A) H) :
    d = d' := by
  funext A
  rw [← sub_eq_zero]
  apply Brauer.vanishes_of_nilpotent (hd.sub hd')
  intro H hH
  apply VanishesFrom.down (hd.sub hd') le_sup_left (h (H ⊔ Subgroup.center G) le_sup_right ?_)
  intro he
  have := Brauer.nil_sup_center H
  rw [he, Group.isNilpotent_top] at this
  exact hn this


namespace LocalSupport

variable {q : G →* Q} (h : LocalSupport q d) (hd : IsAdditive d)
include h

omit [CharZero k] in
lemma mono {Q' : Type} [Group Q'] (q' : G →* Q') (hk : q'.ker ≤ q.ker) :
    LocalSupport q' d :=
  fun H hZ hne => (h H hZ hne).mono (fun t ht => hk (show H.subtype t ∈ q'.ker from ht))

variable [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]

lemma sub_push {b : Artin k Q → M} (hb : IsAdditive b) :
    LocalSupport q (fun A => d A - b (A.push q)) := by
  intro H hZ hne W hw hk
  exact sub_eq_zero.mpr ((h H hZ hne W hw hk).trans
    ((hb.congr (W.character_push_push H.subtype q)).trans
      (hb.supported_push _ W hw hk)).symm)

include hd

lemma propagates : Brauer.Propagation q (VanishesFrom d) where
  down := VanishesFrom.down hd
  twist := VanishesFrom.twist hd
  up {H K} e hZ hne hi hH W :=
    (h K hZ hne).ascend _ (hd.compPush K.subtype) (Subgroup.inclusion e)
      (fun x => by
        obtain ⟨y,hy,he⟩ := hi ⟨_,x.prop,rfl⟩
        exact ⟨⟨y,hy⟩,he⟩)
      (fun V => (hd.congr (V.character_push_push _ K.subtype)).trans (hH V)) W

/-- Primitive obstruction. -/
lemma zero_of_induced {A : Artin k G} (ha : A.Irred) (hk : ¬q.ker ≤ A.ρ.ker)
    (H : Subgroup G) (hZ : Subgroup.center G ≤ H) (hne : H ≠ ⊤)
    (W : Artin k H) (e : A.character = W.pushSub.character) :
    d A = 0 := by
  rw [hd.congr e]
  apply (h H hZ hne).zero_of_dim_push_zero _ (hd.compPush H.subtype)
  rw [← ha.dim_push_zero q hk]
  exact dim_eq_of_character_eq _ _
    ((W.character_push_push H.subtype q).symm.trans (character_push_congr q e.symm))

variable [IsAlgClosed k]

theorem of_glues (hn : ¬Group.IsNilpotent G) (hg : Brauer.Glues q) :
    Supported q.ker d := by
  obtain ⟨B,hZ,hne,hB,prop⟩ := hg
  let u := q.comp B.subtype
  have hu : Function.Surjective u := by
    intro x
    obtain ⟨y,hy,e⟩ := show x ∈ B.map q by rw [hB]; trivial
    exact ⟨⟨y,hy⟩,e⟩
  let b := fun V : Artin k Q => d ((V.pull u).pushSub)
  have hb : IsAdditive b := (hd.compPush B.subtype).compPull u
  suffices d = (fun A => b (A.push q)) by
    rw [this]
    exact hb.supported_push q
  refine eq_of_proper hn hd (hb.compPush q)
    (prop _ ((h.sub_push hb).propagates (hd.sub (hb.compPush q))) ?_)
  intro W
  apply sub_eq_zero.mpr
  exact ((h B hZ hne).projects u (hd.compPush B.subtype) hu W).trans
    (hb.congr (W.character_push_push B.subtype q).symm)

theorem of_central (hn : ¬Group.IsNilpotent G) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center G) :
    Supported q.ker d := by
  let b := fun V : Artin k Q => d (V.pull q)
  have hb : IsAdditive b := hd.compPull q
  suffices d = (fun A => b (A.push q)) by
    rw [this]
    exact hb.supported_push q
  refine eq_of_proper hn hd (hb.compPush q) ?_
  intro H hZ hne W
  apply sub_eq_zero.mpr
  refine ((h H hZ hne).projects_range _ (hd.compPush H.subtype) W).trans ?_
  let u := q.comp H.subtype
  let V := W.push u.rangeRestrict
  have hker : q.ker ≤ u.rangeRestrict.ker.map H.subtype := by
    rw [MonoidHom.ker_rangeRestrict]
    exact fun g hg => ⟨⟨g,hZ (hk hg)⟩,hg,rfl⟩
  have sq : ((V.pull u.rangeRestrict).push H.subtype).character =
      ((V.push u.range.subtype).pull q).character :=
    V.character_inflation H.subtype u.range.subtype u.rangeRestrict q
      continuous_of_discreteTopology _ continuous_of_discreteTopology _ _
      (fun _ _ => isOpen_discrete _) _ (fun _ _ => isOpen_discrete _)
      u.rangeRestrict_surjective hq rfl hker
  exact (hd.congr sq).trans (hb.congr ((W.character_push_push u.rangeRestrict u.range.subtype).trans
    (W.character_push_push H.subtype q).symm))

end LocalSupport

end Artin

end OAI.NumberTheory.Transcendence
