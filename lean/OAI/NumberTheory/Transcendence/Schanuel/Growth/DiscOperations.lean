module

public import OAI.NumberTheory.Transcendence.Schanuel.Growth.PushPull
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.DiscInterpolation
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.ContinuousRepresentatives

/-!
# Order operations on discs

Joins and pullbacks preserve subdiscs. Meets and pushforwards preserve
superdiscs. Constant length gives the corresponding closure results for discs.
-/

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Growth

open Metric Filter CAT
open scoped Alphabet

open Circuit

variable {ι : Type*}

variable {B : ScaledFamily ι} [StateSpace.Facts] {X Y : ι → Type}
variable [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
variable [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]

section

variable {A : StateSpace} {S T : Type} [AddCommGroup T] [Alphabet T]

private def warm (f : S → T) (p : A S) : A T :=
  StateSpace.gradeQuotient (mixQuot f) (Circuit.pack p (A.anchor T 1))

private theorem warm_continuous (f : S → T) : Continuous (warm (A := A) f) :=
  (gradeQuotient_continuous (mixQuot f)).comp
    (continuous_pack.comp (continuous_id.prodMk continuous_const))

private theorem warm_caps [AddCommGroup S] (f : S → T) {p : A S} (h : StateSpace.Caps 0 1 p) :
    StateSpace.Caps 0 1 (warm f p) :=
  have ha : StateSpace.Caps 0 1 (A.anchor T 1) := StateSpace.caps_anchor _ zero_le_one le_rfl
  ⟨zero_le_one, StateSpace.Lower.gradeQuotient (StateSpace.Lower.pack h.lower ha.lower) _, StateSpace.upper_gradeQuotient_mix _ _ ha.upper⟩

end

section Vary

variable {K : Type*} [PseudoMetricSpace K]

omit [StateSpace.Facts] [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] in
/-- Parameterized family of quasi-maps that are Near for close parameters. -/
structure _root_.OAI.Analysis.Scale.LocallyClose (s : Scale ι) (f : ∀ i, K → X i → Y i) : Prop where
  quasi (z : ι → K) : s.QuasiAdditive (fun i => f i (z i))
  small : ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧
    ∀ z w : ι → K, (∀ i, dist (z i) (w i) < δ i) →
      s.Near (fun i => f i (z i)) (fun i => f i (w i))

variable {f : ∀ i, K → X i → Y i}

omit [StateSpace.Facts] [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)] in
theorem _root_.OAI.Analysis.Scale.LocallyClose.mix {s : Scale ι} (hf : s.LocallyClose f) :
    s.LocallyClose (fun i z t => mixQuot (f i z) t) where
  quasi z := (hf.quasi z).mix.quasi
  small := by
    obtain ⟨δ,hδ,e⟩ := hf.small
    exact ⟨δ,hδ, fun z w h =>
      (((e z w h).comp_right (fun _ => Prod.fst)).add (.refl (fun _ => Prod.snd))).pair
        (.refl (fun _ => Prod.fst))⟩

variable [CompactSpace K] {x : (ι → K) → LimitState B X} {y : (ι → K) → LimitState B Y}

theorem HasContinuousRep.relabel_vary (hx : HasContinuousRep x) {e : ∀ i, K → X i ≃ Y i}
    (he : B.LocallyClose (fun i z t => e i z t)) :
    HasContinuousRep (fun z => (x z).relabel (fun i => e i (z i))) := by
  obtain ⟨δ,hδ,sm⟩ := he.small
  obtain ⟨p,hp,hc,hs⟩ := hx
  refine .of_patch hδ (fun i w z => warm (e i w) (p i z))
    (fun i _ => (warm_continuous _).comp (hp i))
    (fun i _ z => warm_caps _ (hc i z)) ?_
  intro w z h
  rw [LimitState.relabel_near (he.quasi z) (sm z w h)]
  exact (hs z).transit (.of_forall fun i => hc i _) (he.quasi w)

theorem HasContinuousRep.graphQuotient_vary (hx : HasContinuousRep x) (hy : HasContinuousRep y) (hf : B.LocallyClose f) :
    HasContinuousRep (fun z => LimitState.graphQuotient (fun i => f i (z i)) (x z) (y z)) := by
  simp_rw [LimitState.graphQuotient_def]
  exact ((hx.pack hy).relabel_vary hf.mix).gradeQuotient .refl

theorem HasContinuousRep.graphKernel_vary (hx : HasContinuousRep x) (hy : HasContinuousRep y) (hf : B.LocallyClose f) :
    HasContinuousRep (fun z => LimitState.graphKernel (fun i => f i (z i)) (x z) (y z)) := by
  simp_rw [LimitState.graphKernel_def]
  exact ((hx.pack hy).relabel_vary hf.mix).gradeKernel .refl

theorem HasContinuousRep.forward_vary (hx : HasContinuousRep x) (hf : B.LocallyClose f) :
    HasContinuousRep (fun z => (x z).forward (fun i => f i (z i)) 1) := by
  simp_rw [LimitState.forward_def]
  exact hx.graphQuotient_vary (.const (LimitState.band_anchor B Y zero_le_one le_rfl)) hf

theorem HasContinuousRep.back_vary (hy : HasContinuousRep y) (hf : B.LocallyClose f) :
    HasContinuousRep (fun z => (y z).back (fun i => f i (z i)) 0) := by
  simp_rw [LimitState.back_def]
  exact HasContinuousRep.graphKernel_vary (.const (LimitState.band_anchor B X le_rfl zero_le_one)) hy hf

end Vary

variable {f : ∀ i, X i → Y i} {e : ∀ i, X i ≃ Y i}

section

variable {K : Type*} [TopologicalSpace K]
variable {x : (ι → K) → LimitState B X} {y : (ι → K) → LimitState B Y}

theorem HasContinuousRep.relabel (hx : HasContinuousRep x) (he : B.QuasiAdditiveEquiv e) :
    HasContinuousRep (fun z => (x z).relabel e) :=
  let ⟨p, hp, hc, hs⟩ := hx
  ⟨fun i z => warm (e i) (p i z), fun i => (warm_continuous _).comp (hp i),
   fun i z => warm_caps _ (hc i z), fun z => (hs z).transit (.of_forall fun i => hc i _) he⟩

theorem HasContinuousRep.graphQuotient (hx : HasContinuousRep x) (hy : HasContinuousRep y) (hf : B.QuasiAdditive f) :
    HasContinuousRep (fun z => LimitState.graphQuotient f (x z) (y z)) := by
  simp_rw [LimitState.graphQuotient_def]
  exact ((hx.pack hy).relabel hf.mix).gradeQuotient .refl

theorem HasContinuousRep.graphKernel (hx : HasContinuousRep x) (hy : HasContinuousRep y) (hf : B.QuasiAdditive f) :
    HasContinuousRep (fun z => LimitState.graphKernel f (x z) (y z)) := by
  simp_rw [LimitState.graphKernel_def]
  exact ((hx.pack hy).relabel hf.mix).gradeKernel .refl

theorem HasContinuousRep.forward (hx : HasContinuousRep x) (hf : B.QuasiAdditive f) :
    HasContinuousRep (fun z => (x z).forward f 1) := by
  simp_rw [LimitState.forward_def]
  exact hx.graphQuotient (.const (LimitState.band_anchor B Y zero_le_one le_rfl)) hf

theorem HasContinuousRep.back (hy : HasContinuousRep y) (hf : B.QuasiAdditive f) :
    HasContinuousRep (fun z => (y z).back f 0) := by
  simp_rw [LimitState.back_def]
  exact HasContinuousRep.graphKernel (.const (LimitState.band_anchor B X le_rfl zero_le_one)) hy hf

end

variable {x : (ι → ClosedUnitDisc) → LimitState B X} {y : (ι → ClosedUnitDisc) → LimitState B Y}

theorem HasContinuousRep.discExtension_relabel (hx : HasContinuousRep x) (he : B.QuasiAdditiveEquiv e) (z) :
    discExtension (fun z => (x z).relabel e) z = (discExtension x z).relabel e :=
  let hy := hx.relabel he
  ((LimitState.relabel_eq_iff he).mpr
    ⟨hx.map_discExtension hy (fun _ => LimitState.map_relabel he _) z,
     hy.map_discExtension hx (fun _ => LimitState.map_relabel_symm he _) z⟩).symm

theorem Disc.relabel (hx : Disc x) (he : B.QuasiAdditiveEquiv e) :
    Disc (fun z => (x z).relabel e) :=
  (hx.hasContinuousRep.relabel he).disc_discExtension.congr
    (fun z => by rw [hx.hasContinuousRep.discExtension_relabel he, hx.discExtension_eq])

theorem SubDisc.congr (hx : SubDisc x) {x'} (e : ∀ z, x z = x' z) : SubDisc x' :=
  (funext e : x = x') ▸ hx

theorem SuperDisc.congr (hx : SuperDisc x) {x'} (e : ∀ z, x z = x' z) : SuperDisc x' :=
  (funext e : x = x') ▸ hx

theorem SuperDisc.relabel (hx : SuperDisc x) (he : B.QuasiAdditiveEquiv e) :
    SuperDisc (fun z => (x z).relabel e) where
  hasContinuousRep := hx.hasContinuousRep.relabel he
  ge z := by rw [hx.hasContinuousRep.discExtension_relabel he]; exact LimitState.relabel_mono he (hx.ge z)

theorem SuperDisc.graphQuotient (hx : SuperDisc x) (hy : SuperDisc y) (hf : B.QuasiAdditive f) :
    SuperDisc (fun z => LimitState.graphQuotient f (x z) (y z)) := by
  simp_rw [LimitState.graphQuotient_def]
  exact ((hx.pack hy).relabel hf.mix).gradeQuotient .refl

theorem SuperDisc.forward (h : SuperDisc x) (hf : B.QuasiAdditive f) :
    SuperDisc (fun z => (x z).forward f 1) := by
  simp_rw [LimitState.forward_def]
  exact h.graphQuotient (Disc.const (LimitState.band_anchor B Y zero_le_one le_rfl)).superDisc hf

theorem Disc.forward (h : Disc x) (hf : B.QuasiAdditive f) {a : RealGerm B.U}
    (hl : ∀ z, ((x z).forward f 1).length = a) :
    Disc (fun z => (x z).forward f 1) :=
  (h.superDisc.forward hf).disc hl

theorem SubDisc.relabel (hx : SubDisc x) (he : B.QuasiAdditiveEquiv e) :
    SubDisc (fun z => (x z).relabel e) where
  hasContinuousRep := hx.hasContinuousRep.relabel he
  le z := by rw [hx.hasContinuousRep.discExtension_relabel he]; exact LimitState.relabel_mono he (hx.le z)

theorem SubDisc.graphKernel (hx : SubDisc x) (hy : SubDisc y) (hf : B.QuasiAdditive f) :
    SubDisc (fun z => LimitState.graphKernel f (x z) (y z)) := by
  simp_rw [LimitState.graphKernel_def]
  exact ((hx.pack hy).relabel hf.mix).gradeKernel .refl

theorem SubDisc.back (h : SubDisc y) (hf : B.QuasiAdditive f) :
    SubDisc (fun z => (y z).back f 0) := by
  simp_rw [LimitState.back_def]
  exact (Disc.const (LimitState.band_anchor B X le_rfl zero_le_one)).subDisc.graphKernel h hf

theorem Disc.back (h : Disc y) (hf : B.QuasiAdditive f) {a : RealGerm B.U}
    (hl : ∀ z, ((y z).back f 0).length = a) :
    Disc (fun z => (y z).back f 0) :=
  (h.subDisc.back hf).disc hl

theorem LimitState.discContraction_forward (hf : B.QuasiAdditive f) :
    DiscContraction (LimitState.forward f 1 : LimitState B X → LimitState B Y) where
  toIntervalContraction := LimitState.intervalContraction_forward hf _
  disks hx := .inr (hx.superDisc.forward hf)

theorem LimitState.discContraction_back (hf : B.QuasiAdditive f) :
    DiscContraction (LimitState.back f 0 : LimitState B Y → LimitState B X) where
  toIntervalContraction := LimitState.intervalContraction_back hf _
  disks hx := .inl (hx.subDisc.back hf)
