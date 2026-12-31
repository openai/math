module

public import OAI.NumberTheory.Langlands.FRep.Chi
public import OAI.NumberTheory.Langlands.GlobalMap
public import OAI.NumberTheory.Langlands.FRep.Strict
public import OAI.NumberTheory.Langlands.FRep.Geometric
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.Invariants
import OAI.NumberTheory.Langlands.PlacesBasic
import OAI.NumberTheory.Langlands.FinPlace.OverPrime

/-!
# Geometric extension criterion and exact sequence with conditions

* Local: at p, using `[BK.Geo]` for the de Rham admissibility
  input; away from p if unramified.
* Global: for geometric X, `geomExt` is precisely the space of
  classes representing geometric extensions. Likewise `selmer T`
  for T including primes above p and all ramified primes of X is
  given by geometric extensions good outside T.
* Both types of conditions are reflected along injections; apply
  `FRep.Strict` to the resulting `ReflectsH1` properties.
  In particular we get the additivity needed for the mixed argument.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

/-- De Rham admissibility input and monotonicity for Selmer arguments. -/
class BK.Geo [PeriodRings] : Prop extends BK.Mono where
  sub {p : ℕ} [Fact p.Prime]
      {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      {X Y : FRep (QpBar p) (AbsGal K)}
      (h : (resChar K).val = p)
      (i : X.Hom Y) (hi : Function.Injective i) (hY : Y.LocalGeometric) :
    X.DRAdmissible (pGal K p h)
  ext_iff {p : ℕ} [Fact p.Prime]
      {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      {X : FRep (QpBar p) (AbsGal K)}
      (h : (resChar K).val = p) (hX : X.LocalGeometric) (c : X.Z1) :
    X.mkH1 c ∈ X.pCondition (pGal K p h) .g ↔ c.extension.DRAdmissible (pGal K p h)

namespace FRep

variable [PeriodRings] {p : ℕ} [Fact p.Prime]

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {X : FRep (QpBar p) (AbsGal K)}

lemma Z1.mkH1_mem_local_g [BK.Geo] (c : X.Z1) (hX : X.LocalGeometric) :
    X.mkH1 c ∈ X.localCondition p .g ↔ c.extension.LocalGeometric := by
  have hc := c.extension_isContinuous hX.isContinuous
  by_cases h : (resChar K).val = p
  · rw [localCondition_at _ h, BK.Geo.ext_iff h hX]
    exact ⟨fun hd => ⟨hc,fun _ => hd⟩, fun hd => hd.dRAdmissible h⟩
  · rw [localCondition_away _ h, awayCondition_g]
    exact ⟨fun _ => ⟨hc, fun e => (h e).elim⟩, fun _ => True.intro⟩

variable {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    [Algebra ℚ_[p] E] {V : FRep E (AbsGal K)}

lemma Z1.mkH1_mem_local_f_iff_zero (c : V.Z1) (h : (resChar K).val ≠ p) (hu : V.Unramified) :
    V.mkH1 c ∈ V.localCondition p .f ↔ ∀ g ∈ AbsGal.inertia K, c g = 0 := by
  rw [localCondition_away _ h, awayCondition_f, mkH1_mem_unramH1]
  constructor
  · rintro ⟨x,hx⟩ g hg
    rw [hx g hg, hu g hg, Module.End.one_apply, sub_self]
  · exact fun hc => ⟨0, fun g hg => by rw [hc g hg, map_zero, sub_self]⟩

lemma Z1.mkH1_mem_local_f_away (c : V.Z1) (h : (resChar K).val ≠ p) (hu : V.Unramified) :
    V.mkH1 c ∈ V.localCondition p .f ↔ c.extension.Unramified := by
  rw [c.mkH1_mem_local_f_iff_zero h hu]
  constructor
  · intro hc g hg
    refine LinearMap.ext fun z => ?_
    rw [extension_action, hu g hg, hc g hg, smul_zero, add_zero]
    rfl
  · intro hc g hg
    have e := DFunLike.congr_fun (hc g hg) (0,1)
    have e' : V.ρ g 0 + (1 : E) • c g = 0 := congrArg Prod.fst e
    simpa using e'

end

variable {F : Type} [Field F] [NumberField F]
    {X Y Z : FRep (QpBar p) (AbsGal F)}

open Filter

def GoodOff (X : FRep (QpBar p) (AbsGal F)) (T : Finset (FinPlace F)) : Prop :=
  ∀ v ∉ T, X.Good v

omit [PeriodRings] in
lemma GoodOff.finitelyRamified {T} (h : X.GoodOff T) : X.FinitelyRamified := by
  have he : ∀ᶠ v in cofinite, v ∉ T := by simp [Filter.eventually_cofinite]
  exact he.mono fun v hv => (h v hv).2

lemma Geometric.eventually_goodOff (hX : X.Geometric) :
    ∀ᶠ T in atTop, X.GoodOff T := by
  let U := FinPlace.placesOver F ⟨p, Fact.out⟩
  let S : Finset (FinPlace F) := (show Set.Finite _ from hX.finitelyRamified).toFinset
  filter_upwards [eventually_ge_atTop U, eventually_ge_atTop S] with T hu hs v hv
  constructor
  · intro he
    exact hv (hu ((v.mem_placesOver _).mpr (Subtype.ext he)))
  · by_contra hn
    exact hv (hs (Set.Finite.mem_toFinset _ |>.mpr hn))

variable {T : Finset (FinPlace F)}

lemma Z1.loc_mem_local_f (c : X.Z1) {v} (h : X.Good v) :
    X.locH1 v (X.mkH1 c) ∈ (X.loc v).localCondition p .f ↔ c.extension.Good v := by
  have hv : (resChar v.Comp).val ≠ p := by rw [v.resChar_comp]; exact h.1
  rw [locH1_mkH1, Z1.mkH1_mem_local_f_away _ hv h.2]
  exact (and_iff_right h.1).symm

variable [BK.Geo]

lemma Z1.loc_mem_local_g (c : X.Z1) (v) (hX : X.Geometric) :
    X.locH1 v (X.mkH1 c) ∈ (X.loc v).localCondition p .g ↔
      (c.extension.loc v).LocalGeometric :=
  (X.locZ1 v c).mkH1_mem_local_g (hX.loc v)

/-- Geometric extension criterion with bounded bad places. -/
lemma Z1.mkH1_mem_selmer (c : X.Z1) (hX : X.Geometric) (gX : X.GoodOff T) :
    X.mkH1 c ∈ X.selmer T ↔ c.extension.Geometric ∧ c.extension.GoodOff T := by
  rw [mem_selmer]
  constructor
  · intro hc
    have hg : c.extension.GoodOff T := by
      intro v hv
      have h := hc v
      rw [BK.gOn_notMem hv, c.loc_mem_local_f (gX v hv)] at h
      exact h
    refine ⟨⟨c.extension_isContinuous hX.isContinuous, hg.finitelyRamified, fun v => ?_⟩, hg⟩
    have hb : BK.gOn T v ≤ .g := by
      unfold BK.gOn
      split
      · exact le_rfl
      · exact (by decide : BK.f ≤ .g)
    exact (c.loc_mem_local_g v hX).mp ((X.loc v).localCondition_mono p hb (hc v))
  · rintro ⟨hc,hg⟩ v
    by_cases hv : v ∈ T
    · rw [BK.gOn_mem hv, c.loc_mem_local_g v hX]
      exact hc.loc v
    · rw [BK.gOn_notMem hv, c.loc_mem_local_f (gX v hv)]
      exact hg v hv

/-- Geometric extension criterion. -/
lemma Z1.mkH1_mem_geomExt (c : X.Z1) (hX : X.Geometric) :
    X.mkH1 c ∈ X.geomExt ↔ c.extension.Geometric := by
  rw [mem_geomExt]
  constructor
  · rintro ⟨S,hS⟩
    obtain ⟨T,gX,hT⟩ := (hX.eventually_goodOff.and (eventually_ge_atTop S)).exists
    exact ((c.mkH1_mem_selmer hX gX).mp (X.selmer_mono hT hS)).1
  · intro hc
    obtain ⟨T,gX,gc⟩ := (hX.eventually_goodOff.and hc.eventually_goodOff).exists
    exact ⟨T,(c.mkH1_mem_selmer hX gX).mpr ⟨hc,gc⟩⟩

omit [PeriodRings] [BK.Geo] in
lemma GoodOff.of_injective (gY : Y.GoodOff T) {i : X.Hom Y} (hi : Function.Injective i) :
    X.GoodOff T := by
  intro v hv
  refine ⟨(gY v hv).1, fun g hg => LinearMap.ext fun x => hi ?_⟩
  exact (i.isIntertwining _ _ _ _).trans (DFunLike.congr_fun ((gY v hv).2 g hg) (i x))

private lemma geo_sub (hY : Y.Geometric) {i : X.Hom Y} (hi : Function.Injective i) :
    X.Geometric := by
  obtain ⟨T,gY⟩ := hY.eventually_goodOff.exists
  have hc := hY.isContinuous.of_injective i hi
  refine ⟨hc,(gY.of_injective hi).finitelyRamified, fun v => ⟨?_,fun h => ?_⟩⟩
  · exact hc.comp _ v.loc.galMap.continuous
  · exact BK.Geo.sub h ⟨i.toLinearMap, fun _ => i.2 _⟩ hi (hY.loc v)

variable {i : X.Hom Y} {j : Y.Hom Z}

lemma reflects_selmer (hY : Y.Geometric) (gY : Y.GoodOff T) (hi : Function.Injective i) :
    ReflectsH1 (fun W => W.selmer T) i := by
  intro a
  induction a using H1.inductionOn with
  | mk c =>
    rw [i.pushH1_mkH1, Z1.mkH1_mem_selmer _ hY gY,
      c.mkH1_mem_selmer (geo_sub hY hi) (gY.of_injective hi)]
    have he := c.injective_extensionMap hi
    exact fun h => ⟨geo_sub h.1 he, h.2.of_injective he⟩

lemma reflects_geomExt (hY : Y.Geometric) (hi : Function.Injective i) :
    ReflectsH1 geomExt i := by
  intro a
  induction a using H1.inductionOn with
  | mk c =>
    rw [i.pushH1_mkH1, Z1.mkH1_mem_geomExt _ hY, c.mkH1_mem_geomExt (geo_sub hY hi)]
    exact fun h => geo_sub h (c.injective_extensionMap hi)

namespace ShortExact

variable (h : ShortExact i j) (hY : Y.Geometric)

include h hY

lemma pushH0_surjective (he : X.geomExt = ⊥) : Function.Surjective j.pushH0 :=
  (reflects_geomExt hY h.injective).pushH0_surjective h hY.isContinuous he

lemma geomExt_eq_bot (he : X.geomExt = ⊥) (he' : Z.geomExt = ⊥) : Y.geomExt = ⊥ :=
  (reflects_geomExt hY h.injective).eq_bot h hY.isContinuous geomExt_functorial he he'

/-- Additivity input for removing nonnegative weights.
Follows here from the initial exact sequence with conditions. -/
lemma selmerChi_add (gY : Y.GoodOff T) (he : Z.selmer T = ⊥)
    [FiniteDimensional (QpBar p) (X.selmer T)]
    [FiniteDimensional (QpBar p) (Y.selmer T)] :
    Y.selmerChi T = X.selmerChi T + Z.selmerChi T := by
  unfold selmerChi h0
  rw [homDim_one, homDim_one, homDim_one]
  have : Subsingleton (Z.selmer T) := by rw [he]; infer_instance
  exact (reflects_selmer hY gY h.injective).euler_add h hY.isContinuous (selmer_functorial T)
    (fun _ => ⟨0, Subsingleton.elim _ _⟩)

end ShortExact
end FRep
end OAI.NumberTheory.Langlands
