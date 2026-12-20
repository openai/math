module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Sky
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.World

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open NumberField Filter Spectrum
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Scene} {α β : Type}
variable {p : Nat.Primes}

variable {P : Setup K S} {I J : Type}

namespace Fieldwork


lemma highSub [PrismAPI] [WAPI] [IsGalois ℚ K] [DeskTheory.Laws P]
    (pnt : PNT.Basic)
    {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fintype I] [Fintype J]
    (x : Desk P α) (ι : L →+* K) (e : I → Entry L) (sep : Separate e)
    (f : α → J → 𝓞 L)
    (tag : ∀ i j, x.SubTagged ι (e i) fun a => f a j) :
    mu e * x.H f ≤ x.ht := by
  classical
  let := ι.toAlgebra
  let R : Gal(K/ℚ) →* Gal(L/ℚ) := AlgEquiv.restrictNormalHom L
  have onto : Function.Surjective R := AlgEquiv.restrictNormalHom_surjective K
  choose s hs using fun x => onto x
  let E (k : I × R.ker) : Entry K :=
    ⟨s (e k.1).color * k.2.val,(e k.1).band,(e k.1).order⟩
  have law (k) : R (E k).color = (e k.1).color := by
    dsimp [E]
    rw [map_mul,hs, show R k.2.val = 1 from k.2.property,mul_one]
  have sepE : Separate E := by
    rintro ⟨i,a⟩ ⟨j,b⟩ ne eqn
    have ij : i ≠ j := by
      rintro rfl
      exact ne (Prod.ext rfl (Subtype.ext (mul_left_cancel eqn)))
    exact sep ij ((law _).symm.trans ((congrArg R eqn).trans (law _)))
  let := Fintype.ofFinite R.ker
  have W : wt K * Fintype.card R.ker = wt L := by
    have card := Subgroup.card_eq_card_quotient_mul_card_subgroup R.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective R onto).toEquiv,
      IsGalois.card_aut_eq_finrank,IsGalois.card_aut_eq_finrank,Nat.card_eq_fintype_card] at card
    have nne : (Fintype.card R.ker:ℝ) ≠ 0 := by positivity
    rw [wt, wt, card, Nat.cast_mul,mul_inv,mul_assoc,inv_mul_cancel₀ nne,mul_one]
  have μ : mu E = mu e := by
    simp only [mu,Fintype.sum_prod_type,E,Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
    rw [← Finset.mul_sum,← mul_assoc,W]
  let g (z : J → 𝓞 L) := RingOfIntegers.mapRingHom ι ∘ z
  have inj : Function.Injective g := by
    intro a b h
    funext j
    exact Subtype.ext (ι.injective (congrArg (fun z => (z j:K)) h))
  rw [← μ,Desk.H, ← x.ctx.ent_comp_eq inj]
  apply high pnt sepE
  have := x.finite
  intro k j v F b hb
  let v' := v.2.comp (E k).color.toAlgHom.toRingHom
  refine World.Tag.map (f := fun a => f a j) ?_ ι v' rfl
  have eqn : v'.comp ι = (v.2.comp ι).comp (e k.1).color.toAlgHom.toRingHom := by
    apply RingHom.ext
    intro z
    rw [← law k]
    exact congrArg v.2 ((E k).color.restrictNormal_commutes L z).symm
  rw [eqn]
  exact tag k.1 j v F b hb

end Fieldwork

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
