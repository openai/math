module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel.KLabel
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel.KMotion
public import OAI.NumberTheory.Langlands.LocalReciprocity.Reciprocity
public import OAI.RepresentationTheory.Langlands.SCusp.SelfTwist
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.Param.Artin
import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.BZ.RankOne
import OAI.NumberTheory.Langlands.ParamRoots

/-!
# Local kernel input from the dictionary
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel

open Langlands RepresentationTheory.Langlands

open _root_.NumberField Langlands.BZ

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [FullLocal K] [HasCoeff K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : FinPlace F} {P : Prolong K ι v}

open Langlands.URep Class Langlands.FiniteRS

variable [PairTheory]

section degree
variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]

lemma pair_empty (σ τ : UPCusp L) (h : σ.rank ≠ τ.rank) : pairL σ.toIrr τ.toIrr = 1 := by
  have e : {a | IsUSCRoot σ τ a} = ∅ := Set.eq_empty_iff_forall_notMem.mpr <| by
    rintro _ ⟨_,_,eq⟩
    have p := congrArg Irr.rank eq
    exact h p
  rw [pairL, PairRoots.usc, uscRoots, e]
  simp

lemma conductor_eq (op : Operations L) (σ : UPCusp L) (hr : 1 < σ.rank)
    {ψ : AddCharacter L} (hψ : ψ ≠ 1) :
    SCusp.conductor ψ σ =
      pairConductor σ.toIrr (.ofChar 1) + ψ.conductor * σ.rank := by
  let τ := UPCusp.triv L
  have h := (@PairFactors.degree L _ inferInstance _ _ _ hψ σ.toIrr τ.toIrr).monDegree_eq (one_lt_resCard L)
  rw [pairEpsilon,pair_empty σ τ hr.ne',← op.dual,← op.dual,
      pair_empty σ.dual τ.dual hr.ne', mul_one,map_one,div_one] at h
  rw [SCusp.conductor,h,Irr.ofChar_one,show τ.rank = 1 from rfl,Int.ofNat_one,mul_one]
  rfl

end degree

variable [FullLocalBasic K]

lemma charge_artin (x : Class P.W) (hx : x.Simple) (hk : ¬ Kills x (place P).N) :
    charge x = (x.toParam.sp 0).artin := by
  let N := WeilDegree.inertia P.W
  have h0 : x.rep.fixedDim N = 0 := by
    by_contra ne
    apply hk
    intro g hg
    exact kills_of_pos N hx (Nat.pos_of_ne_zero ne) _ ((place P).inertia hg)
  rw [charge, Param.artin_sp_zero, Class.dim_toParam, Param.fixedDim, Param.swan,
    x.rep_toParam.fixedDim, h0, x.rep_toParam.swan,Nat.cast_zero,sub_zero]

variable {M : UPCusp v.Comp → Param P.W} (h : Labels P M)
include h

lemma charge_eq {x : Class P.W} {σ} (hx : x.Simple) (hk : ¬ Kills x (place P).N)
    (he : M σ = x.toParam) :
    charge x = (pairConductor σ.toIrr (.ofChar 1) : ℝ) := by
  rw [charge_artin x hx hk,← he,h.artin]

lemma kill_line (y : Class P.W) (hd : y.dim = 1) : Kills y (place P).N := by
  obtain ⟨σ,he⟩ := h.onto y (simple_of_dim_one hd)
  intro g hg
  have ec : y.toParam.char g = y.toParam.det g := by
    obtain ⟨a,ha⟩ := Multiset.card_eq_one.mp <|
      ((y.toParam.card_roots g).trans y.dim_toParam).trans hd
    rw [← Param.prod_roots, ← Param.sum_roots, ha,
      Multiset.prod_singleton,Multiset.sum_singleton]
  rw [hd,Nat.cast_one, ← y.char_toParam, ec, ← he,h.det,
    (show P.proj g = 1 from hg),map_one,map_one]
  rfl

lemma nontwist {x : Class P.W} (hk : ¬ Kills x (place P).N)
    (y : Class P.W) (hd : y.dim = 1) : ¬ Kills (y*x) (place P).N := by
  intro hb
  apply hk
  intro g hg
  have eq := hb g hg
  rwa [char_mul, Pi.mul_apply, kill_line h y hd g hg, dim_mul, hd,
       one_mul, Nat.cast_one,one_mul] at eq

lemma twist_line {x : Class P.W} {σ} (he : M σ = x.toParam)
    (χ : LocalChar v.Comp) (hχ : χ.IsUnitary) :
    ∃ y : Class P.W, y.dim = 1 ∧ M (σ.twist χ) = (y*x).toParam ∧
      y.toParam = χ.toParam.comp P.proj := by
  have hu : χ.toParam.Unitary :=
    (Param.unitary_lineUnit _).mpr fun _ => hχ _
  obtain ⟨y,hy⟩ := (Param.unitary_iff_exists _).mp (hu.comp P.proj)
  refine ⟨y,?_,?_,hy⟩
  · rw [← y.dim_toParam,hy,Param.dim_comp,LocalChar.dim_toParam]
  · rw [h.twist σ χ hχ, toParam_mul,hy,he,mul_comm]

public theorem input [SCusp.SelfTwist] [LocalReciprocity] (op : Operations v.Comp) :
    Input (place P) where
  line := kill_line h
  integral x hx hk := by
    obtain ⟨σ,he⟩ := h.onto x hx
    exact ⟨_, charge_eq h hx hk he⟩
  self := by
    change ∀ (x : Class P.W) (n : ℕ), x.Simple → ¬ Kills x (place P).N → 1 < x.dim →
      charge x = n * x.dim → (∀ y : Class P.W, y.dim = 1 → charge x ≤ charge (y*x)) →
        ∃ y : Class P.W, y.dim = 1 ∧ y ≠ 1 ∧ y*x = x
    intro x n hx hk hr hn hmin
    obtain ⟨σ,he⟩ := h.onto x hx
    have d : σ.rank = x.dim := by rw [← h.dim σ le_top, he, x.dim_toParam]
    have hs : 1 < σ.rank := d.symm ▸ hr
    let ψ := stdCharacter v.Comp
    have hψ : ψ ≠ 1 := stdCharacter_ne_one _
    have hdvd : (σ.rank : ℤ) ∣ SCusp.conductor ψ σ := by
      rw [conductor_eq op σ hs hψ, d]
      refine dvd_add ?_ (dvd_mul_left ..)
      rw [charge_eq h hx hk he] at hn
      have : pairConductor σ.toIrr (.ofChar 1) = (n : ℤ) * x.dim := by
        exact_mod_cast hn
      rw [this]
      exact dvd_mul_left ..
    obtain ⟨χ,hχ,_,ne,e⟩ := SCusp.SelfTwist.self_twist hψ σ hs hdvd (by
      intro χ hχ
      rw [conductor_eq op σ hs hψ, conductor_eq op (σ.twist χ) hs hψ, UPCusp.rank_twist]
      apply add_le_add_left
      obtain ⟨y,hy,ey,_⟩ := twist_line h he χ hχ
      specialize hmin y hy
      rw [charge_eq h hx hk he,
        charge_eq h (twist_simple hx hy) (nontwist h hk y hy) ey] at hmin
      exact_mod_cast hmin)
    obtain ⟨y,hy,ey,cy⟩ := twist_line h he χ hχ
    rw [e,he] at ey
    refine ⟨y,hy,?_,toParam_injective ey.symm⟩
    intro e
    rw [e,toParam_one] at cy
    apply ne
    ext a
    obtain ⟨w,rfl⟩ := (LocalReciprocity.isTopAb_classGeom _).surjective a
    obtain ⟨g,rfl⟩ := P.proj_surjective w
    have t := congrArg (fun p => p.char g) cy.symm
    rw [Param.char_comp,LocalChar.char_toParam,Param.char_one] at t
    exact t

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel
