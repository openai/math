module

public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.LocalWD.Comparison.Aligned
public import OAI.NumberTheory.Langlands.CrisChangeAPI
public import OAI.NumberTheory.Langlands.CrisAPI
public import OAI.NumberTheory.Langlands.ExteriorAPI
public import OAI.NumberTheory.Langlands.CoinvAPI
public import OAI.NumberTheory.Langlands.LocalWD.P.Model
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.MonodromyAPI
public import OAI.NumberTheory.Langlands.LocalWeil.MapDegree
import OAI.NumberTheory.Langlands.CycloFrob
import OAI.NumberTheory.Langlands.FRep.Polynomial
import OAI.NumberTheory.Langlands.LocalWD.Away.GeoTheory
import OAI.NumberTheory.Langlands.AwayRestriction
import OAI.NumberTheory.Langlands.AwayIndependence
import OAI.NumberTheory.Langlands.LocalWD.Admissible
import OAI.NumberTheory.Langlands.LocalWD.P.Compatibility
import OAI.NumberTheory.Langlands.LocalWD.P.CrisTheory
import OAI.NumberTheory.Langlands.LocalWD.Transport
import OAI.NumberTheory.Langlands.LocalWD.ExteriorProof
import OAI.NumberTheory.Langlands.WD.Scalar

/-!
# Certification of the chosen local WD realization

Under the period ring and p-adic monodromy assumptions. Also derive
the core WD theory (assuming geometric closure properties).
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD.Canonical

open ArithmeticGeometry.Langlands

open Local LocalWeil Comparison

variable [PeriodRings] [PeriodRingFacts]
  {K L : Type}
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal K)}

section Away

open Away WeilDegree

variable (h : (resChar K).val ≠ p)
local notation "s" => tower K p

section
omit [PeriodRings] [PeriodRingFacts]

private lemma small : ‖(s).x‖ < 1 := (tower_x K p).symm ▸ norm_uniformizer_lt_one K

include h

private lemma chi (w : LocalWeil K) :
    incl (cyclo K p (toGalois K w)).val = normChar _ _ w := by
  change algebraMap ℚ_[p] _ (cycloQ K p _) = _
  rw [cycloQ_of_degree h (deg w) (degree_toGalois w), map_zpow₀, map_natCast, normChar_apply]
  rfl

private lemma parameterOK : IsParameter (parameter s) :=
  Away.isParameter _ small (chi h)

end

include h

private lemma awayCore :
    Core (comparison (parameterOK h) (toGalois K).toMonoidHom) :=
  Away.core s (parameterOK h) h small (chi h) (extract_away h _)

private lemma realizes (hX : X.IsContinuous)
    (t : KummerSystem K p) (ht : ‖t.x‖ < 1) :
    Realizes (parameter t) (X.comp (toGalois K).toMonoidHom) X.localWD := by
  have r := Away.realizes s (parameterOK h) h small (chi h) (extract_away h _) hX
  obtain ⟨_,hrt⟩ := Away.exists_deligne t ht (chi h) h hX
  exact r.reparameterize (parameterOK h) (Away.isParameter t ht (chi h)).1 hrt
    (fun _ hu => X.localWD.iso_scale hu)

private lemma deligne : Deligne K p :=
  Away.deligne s (parameterOK h) h small (chi h) (extract_away h _)

/-- Away-fiber verification: functorial comparison for our tower,
and Deligne's formula with arbitrary choice. -/
public theorem certify_deligne :
    (∃ hc : IsParameter (parameter s), Nonempty
      ((comparison hc (toGalois K).toMonoidHom).Compatible
        (extract K p) (fun X => X.IsContinuous))) ∧
    (∀ (X : FRep (QpBar p) (AbsGal K)), X.IsContinuous →
      ∀ t : KummerSystem K p, ‖t.x‖ < 1 →
        Realizes (parameter t) (X.comp (toGalois K).toMonoidHom) X.localWD) :=
  ⟨⟨parameterOK h, ⟨compatible _ (extract_away h _) fun _ hX =>
      ⟨_, (realizes h hX _ small).frame (parameterOK h)⟩⟩⟩,
    fun _ hX => realizes h hX⟩

end Away

public theorem getCoinv : LocalWDCoinvAPI := LocalWD.coinv fun _ _ _ _ _ _ => deligne

variable [PeriodMonodromy]

private lemma pCore (h : (resChar K).val = p) :
    Core (P.C (isometry_pClosure K p h)) where
  actual := extract_p h _
  admits hX := P.admissible (isometry_pClosure K p h) (hX.dRAdmissible h)
  π := rfl
  small := Filter.tendsto_id
  line := P.line _
  transport := P.transport _

/-- Verification at p: functorial uniform comparison frames. -/
public theorem certify_fontaine (h : (resChar K).val = p) :
    ∃ hr : P.Rigid (pClosure K p h), Nonempty
      ((P.comparison _ hr).Compatible (extract K p) FRep.LocalGeometric) :=
  ⟨_, ⟨(pCore h).compatible⟩⟩

/-- Comparison also available with arbitrary choices of algebraic closures. -/
public theorem p_frame (hX : X.LocalGeometric) {j : ClosureHom ℚ_[p] K} (hj : Isometry j.base) :
    (P.model hj).comparison.HasFrame X X.localWD :=
  P.change _ hj ((pCore (P.prime_eq hj)).has hX)

public theorem getCris : LocalWDCrisAPI where
  localWDCris hX _ hj := P.crisAt hj (p_frame hX hj)

variable (K p) in
private lemma core :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra (QpBar p) S)
      (C : Comparison (QpBar p) (AbsGal K) (LocalWeil K) S), Core C := by
  by_cases e : (resChar K).val = p
  · exact ⟨_, _, _, _, pCore e⟩
  · exact ⟨_, _, _, _, awayCore e⟩

public theorem getChange : LocalWDChangeAPI where
  localWDChange {K _ _ _ p _ _ _} hX hY := by
    obtain ⟨_, _, _, C, B⟩ := core K p
    exact changeAt (B.has hX) (B.has hY) B.small (by intro; rw [B.π]; rfl)
      (fun _ hj => ⟨P.rigid hj, p_frame hX hj, p_frame hY hj⟩)

variable (p) in
/-- For any restriction situation we can align the comparisons. -/
public theorem aligned (f : ClosureHom K L) (hf : Isometry f.base) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra (QpBar p) S)
      (C : Comparison (QpBar p) (AbsGal K) (LocalWeil K) S)
      (C' : Comparison (QpBar p) (AbsGal L) (LocalWeil L) S),
      C.π = (toGalois K).toMonoidHom ∧
      Nonempty (C.Aligned C' f.galMap.toMonoidHom (map f hf.continuous).toMonoidHom) ∧
      (∀ X, FRep.LocalGeometric X → C.HasFrame X X.localWD) ∧
      (∀ Y, FRep.LocalGeometric Y → C'.HasFrame Y Y.localWD) := by
  by_cases e : (resChar K).val = p
  · let hj := isometry_pClosure K p e
    have hj' : Isometry (f.comp (pClosure K p e)).base := hf.comp hj
    exact ⟨_, _, _, P.C hj, P.C hj', rfl, P.aligned hj hf hj',
      fun _ h => p_frame h hj, fun _ h => p_frame h hj'⟩
  have norm (x : K) : ‖f.base x‖ = ‖x‖ := by simpa using hf.dist_eq x 0
  have eq : resChar L = resChar K := by
    rw [resChar_eq_iff, ← map_natCast f.base, norm, ← resChar_eq_iff]
  have e' : (resChar L).val ≠ p := eq.symm ▸ e
  let t := (tower K p).map f
  have ht : ‖t.x‖ < 1 := (norm _).trans_lt small
  have hc := Away.isParameter t ht (chi e')
  let align := Away.aligned _ f _ (compatible_map f hf.continuous)
    (isOpenEmbedding_map _ _).isOpenMap (toGalois_map _ _) (parameterOK e) hc
  exact ⟨_, _, _, _, _, rfl, ⟨align⟩, fun _ => (awayCore e).has,
    fun _ h => (realizes e' h.1 t ht).frame hc⟩

variable [GeoAPI]

private lemma restriction : Restriction K p := by
  intro L _ _ _ X hX f hf j hj e
  have ej : j = (map f hf.continuous).toMonoidHom :=
    MonoidHom.ext fun w => injective_toGalois K ((e w).trans (toGalois_map _ _ w).symm)
  subst j
  obtain ⟨_, _, _, _, _, _, ⟨a⟩, h, h'⟩ := aligned p f hf
  exact (h' _ ((FRep.localGeometric_galRes_iff f hf).mpr hX)).iso
    (a.hasFrame hj (h _ hX))

public theorem getTheory : LocalWDTheory where
  toLocalWDAt K _ _ _ p _ := by
    obtain ⟨_, _, _, _, B⟩ := core K p
    exact B.theory restriction deligne

public theorem getExterior : LocalWDExteriorAPI where
  localWD_exterior {p _ K _ _ _ _} hX n := by
    obtain ⟨_, _, _, _, B⟩ := core K p
    exact B.exterior hX n (hX.tensorGenerated (.exterior .self n))

end OAI.NumberTheory.Langlands.LocalWD.Canonical
