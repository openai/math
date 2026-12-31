module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Field
public import OAI.NumberTheory.Langlands.LatticeModifications.EdgeMap
import OAI.NumberTheory.Langlands.HasRankExact

/-!
# Bow spans and splitting off a rank two quotient
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG

variable {p n : ℕ} [Fact p.Prime]
  {A B : Type} [CommRing A] [CommRing B]
  [ZeroCast B p] [PerfectRing B p]
  {L M : Lat p n A}

local notation "V" => Lat.Vec p n
local notation "W" => WittVector p
local notation "π" => WittVector.constantCoeff (p := p) (R := A)
local notation "Te" => WittVector.teichmuller p

/-- Generated supplement. -/
structure Bow (L M : Lat p n A) (v w : V A) : Prop where
  down : Lat.Down 2 L M
  left : v ∈ L.sub
  right : w ∈ L.sub
  spans : ∀ N : Lat.Sub p n A, M.sub ≤ N → v ∈ N → w ∈ N → L.sub ≤ N

namespace Bow

variable {v w : Lat.Vec p n A}

lemma swap (h : Bow L M v w) : Bow L M w v :=
  ⟨h.down,h.right,h.left,fun N hm hw hv => h.spans N hm hv hw⟩

lemma add (h : Bow L M v w) (c : W A) : Bow L M (v + c • w) w :=
  ⟨h.down,L.sub.add_mem h.left (L.sub.smul_mem c h.right), h.right,fun N hm hv hw =>
    h.spans N hm (by simpa using N.sub_mem hv (N.smul_mem c hw)) hw⟩

lemma map (h : Bow L M v w) (φ : A →+* B) :
    Bow (L.map φ) (M.map φ) (Lat.mapVec φ v) (Lat.mapVec φ w) := by
  refine ⟨Lat.Down.map h.down φ, Submodule.subset_span ⟨_,h.left,rfl⟩,
    Submodule.subset_span ⟨_,h.right,rfl⟩, fun N hm hv hw => ?_⟩
  rw [Lat.map_sub, spanMap_le] at hm ⊢
  exact h.spans _ hm hv hw

variable [ZeroCast A p] [PerfectRing A p]

lemma quot_zero (h : Bow L M v w) (x) : L.quot M x = 0 ↔ x.val ∈ M.sub :=
  stepQuot_eq_zero (leg_p p A) h.down.smul_mem x

lemma plane (h : Bow L M v w) :
    ∃ f : L.sub →ₛₗ[π] (A × A), f ⟨v,h.left⟩ = (1,0) ∧ f ⟨w,h.right⟩ = (0,1) ∧
      ∀ x, f x = 0 ↔ x.val ∈ M.sub := by
  let i : (A × A) →ₗ[A] L.Quot M :=
    (LinearMap.toSpanSingleton A _ (L.quot M ⟨v,h.left⟩)).coprod
      (LinearMap.toSpanSingleton A _ (L.quot M ⟨w,h.right⟩))
  have e : i (1,0) = L.quot M ⟨v,h.left⟩ := by simp [i]
  have e' : i (0,1) = L.quot M ⟨w,h.right⟩ := by simp [i]
  have surj : Function.Surjective i := by
    let P := i.range.comap (L.quot M)
    have hs : L.sub ≤ P.map L.sub.subtype := by
      refine h.spans _ ?_ ⟨⟨v,h.left⟩,⟨_,e⟩,rfl⟩ ⟨⟨w,h.right⟩,⟨_,e'⟩,rfl⟩
      intro z hz
      refine ⟨⟨z,h.down.le hz⟩, ⟨0,?_⟩, rfl⟩
      rw [map_zero]; exact ((h.quot_zero _).mpr hz).symm
    intro y
    obtain ⟨x,rfl⟩ := L.surjective_quot M y
    obtain ⟨z,hz,hzx⟩ := hs x.property
    obtain rfl : z = x := Subtype.ext hzx
    exact hz
  have rank : HasRank A (A × A) 2 := (HasRank.self A).prod (HasRank.self A)
  let g := LinearEquiv.ofBijective i ⟨rank.injective_of_surjective h.down.hasRank surj, surj⟩
  refine ⟨g.symm.toLinearMap.comp (L.quot M), ?_, ?_, ?_⟩
  · exact g.symm_apply_eq.mpr e.symm
  · exact g.symm_apply_eq.mpr e'.symm
  · intro x
    change g.symm _ = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, h.quot_zero]

lemma left_not [Nontrivial A] (h : Bow L M v w) : v ∉ M.sub := by
  intro hv
  obtain ⟨f,e,-,hf⟩ := h.plane
  exact one_ne_zero (congrArg Prod.fst (e.symm.trans ((hf _).mpr hv)))

private lemma low (f : L.sub →ₛₗ[π] A) (x) (hx : f x = 1) :
    ∃ N, Lat.Down 1 L N ∧ ∀ z, f z = 0 ↔ z.val ∈ N.sub := by
  let g := L.isBC_red.lift f
  have e (z) : g (L.red z) = f z := L.isBC_red.lift_apply f _
  have surj (a : A) : ∃ y, g y = a :=
    ⟨a • L.red x, by rw [map_smul, e, hx, smul_eq_mul, mul_one]⟩
  let q : QuotientPoint A L.Red 1 :=
    ⟨g.ker, (HasRank.self A).equiv (g.quotKerEquivOfSurjective surj).symm⟩
  refine ⟨_, Lat.down_modify q, fun z => ?_⟩
  rw [Lat.mem_modify, ← e]
  exact Iff.rfl

lemma mid (h : Bow L M v w) :
    ∃ N, Lat.Down 1 L N ∧ Lat.Down 1 N M ∧ v ∈ N.sub := by
  obtain ⟨f,e,e',hf⟩ := h.plane
  obtain ⟨N,hd,hN⟩ := low ((LinearMap.snd A A A).comp f) _ (congrArg Prod.snd e')
  change ∀ z, (f z).2 = 0 ↔ _ at hN
  have hv : v ∈ N.sub := (hN _).mp (congrArg Prod.snd e)
  obtain ⟨P,hp,hP⟩ := low (L := N)
    (((LinearMap.fst A A A).comp f).comp (Submodule.inclusion hd.le))
    ⟨v,hv⟩ (congrArg Prod.fst e)
  change ∀ z : N.sub, (f ⟨z.val,hd.le z.property⟩).1 = 0 ↔ _ at hP
  have : P = M := by
    apply le_antisymm
    · intro z hz
      have hzn := hp.le hz
      exact (hf ⟨z,hd.le hzn⟩).mp (Prod.ext ((hP ⟨z,hzn⟩).mpr hz) ((hN _).mpr hzn))
    · intro z hz
      have ez := (hf ⟨z,h.down.le hz⟩).mpr hz
      exact (hP ⟨z,(hN _).mp (congrArg Prod.snd ez)⟩).mp (congrArg Prod.fst ez)
  subst P
  exact ⟨N,hd,hp,hv⟩

end Bow

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
