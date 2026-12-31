module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.WeilTrace
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal

import OAI.NumberTheory.Langlands.Param.FixedParam
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.UnramifiedBasic
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.Newton

/-! # Satake via Weil traces -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Extensions

open GlobalLanglandsGroup _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)} {P Q : Param (ZF K e)}

open WeilDegree

/-- Weil part for a finite local parameter whose trace is independent of SU2. -/
class InflateRule : Prop where
  trace {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W] (R : Param (W × SU2))
    (h : ∀ x y, R.char (x,y) = R.char (x,1)) (x) :
    R.weilPart.char x = R.char (x,1)

lemma unram_char {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
    {R : Param (W × SU2)} (hR : R.Unramified)
    (x y : W × SU2) (h : deg x.1 = deg y.1) :
    R.char x = R.char y := by
  have hm : x * y⁻¹ ∈ (inertia W).prod (⊤ : Subgroup SU2) :=
    ⟨(mem_inertia _).mpr (by simp [h]),trivial⟩
  simpa using Param.TrivialOn.char_mul hR hm y

lemma eq_of_pos_power {s t : Multiset ℂ} (hs : 0 ∉ s) (ht : 0 ∉ t)
    (h : ∀ n : ℕ, 0 < n → s.powerSum n = t.powerSum n) : s = t := by
  classical
  have e : s + Multiset.replicate t.card 0 = t + Multiset.replicate s.card 0 := by
    apply Multiset.eq_of_powerSum_eq _ _ (by simp [add_comm])
    intro n hn _
    rw [Multiset.add_powerSum, Multiset.add_powerSum, h n hn]
    simp [Multiset.powerSum,hn.ne']
  have ee := congrArg (Multiset.count 0) e
  simp [Multiset.count_eq_zero.mpr hs,Multiset.count_eq_zero.mpr ht] at ee
  rw [ee] at e
  exact add_right_cancel e

variable {v : FinPlace F}

lemma unram_left (hX : (X.loc v).Unramified) (g : LocalWeil v.Comp)
    (n : ℕ) (hg : deg g = -(n : ℤ)) :
    (X.gFrobRoots v).powerSum n = (X.loc v).char (LocalWeil.toGalois _ g) := by
  rw [FRep.gFrobRoots,FRep.powerSum_roots,FinPlace.gFrob, ← map_pow]
  change (X.loc v).char _ = _
  have he := hX.eq_of_degree (g := AbsGal.gFrob _ ^ n) (g' := LocalWeil.toGalois _ g) (by
    apply Multiplicative.toAdd.injective
    rw [LocalWeil.degree_toGalois, ← LocalWeil.deg_eq,hg]
    simp)
  simp only [FRep.char,he]

variable [InflateRule]

lemma unram_right (hP : (P.locFin v).Unramified) (g : LocalWeil v.Comp)
    (n : ℕ) (hg : deg g = -(n : ℤ)) :
    (P.gFrobRoots v).powerSum n = (P.locFin v).weilPart.char g := by
  rw [Param.gFrobRoots,Param.powerSum_roots,gFrob_eq,← map_pow,
    InflateRule.trace _ (fun _ _ => unram_char hP _ _ rfl)]
  exact unram_char hP _ _ (by simp [hg])

lemma weilTrace_iff (hX : (X.loc v).Unramified) (hP : (P.locFin v).Unramified) :
    WeilTrace ι X P v ↔ P.gFrobRoots v = (X.gFrobRoots v).map ι := by
  constructor
  · intro h
    refine eq_of_pos_power (P.zero_notMem_roots _) ?_ ?_
    · simp [FRep.gFrobRoots]
    · intro n hn
      obtain ⟨g,hg⟩ := deg_surjective (W := LocalWeil v.Comp) (-(n : ℤ))
      rw [unram_right hP g n hg,Multiset.powerSum_map,unram_left hX g n hg,h g (by omega)]
  · intro h g hg
    let n := (-deg g).toNat
    have hn : deg g = -(n : ℤ) := by omega
    rw [← unram_right hP g n hn, ← unram_left hX g n hn,h,Multiset.powerSum_map]


lemma satake_iff_weilTrace [LocSM1 K] (hX : X.FinitelyRamified) :
    Satake ι X P ↔ ∀ᶠ v in cofinite, WeilTrace ι X P v := by
  apply eventually_congr
  filter_upwards [hX,LocSM1.unram P] with v hv hv' using (weilTrace_iff hv hv').symm

end OAI.NumberTheory.Langlands.GaloisReciprocity
