module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ArDeck
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Examples
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Transport
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Outputs
public import OAI.NumberTheory.Transcendence.Curves.Cobar.FieldSpec
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Translation
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Normalization
import OAI.NumberTheory.Transcendence.Curves.PeriodBasic

/-! # Proofs of the packet-level results from existence of examples -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open Matrix Groups MumfordTate

class PacketDeck : Prop extends ArDeck, NoMix, GaloisTheory, FrickeTheory, Rankin.LValues where
  bot : (ArchGeometric ⊥).IsHGeneric id
  geom : HGeometric.IsHGeneric id
  polar {a : Type} [DecidableEq a] [Fintype a] {V : RSys ⊥ HT a} {w : ℤ} :
    ArchGeometric ⊥ V → V.PureWeight id w → ∃ i t, V.Polarizable i t

variable {O : Orbit} {m : ℕ}
variable {p q : Packet O m} {H : HomologyData O m}

namespace Packet

lemma Lift.isGood [ArchTheory] (L : p.Lift) : p.Good := by
  rw [Good, ← L.E_hodge]
  exact L.E_nori.geometric

lemma IsIso.transport {F} (h : p.IsIso q F) (L : p.Lift) :
    ∃ K : q.Lift, L.E.Isomorphic K.E := by
  obtain ⟨W,hw,e⟩ := RSys.transport_on_kernel (V := L.V) (h := hodgeGauge qbarMap)
    (F := F) (U := q.V) (L.hodge.symm ▸ h.hom)
  obtain ⟨s,hc,hs⟩ := RSys.transport_extension hw h.shift L.centered
  have he := hs.isomorphic (mbij_gl _)
  exact ⟨⟨W,s,e,hc,tensorClosed_nOne.iso L.old (hw.isomorphic (mbij_gl F)),
    tensorClosed_isNoriSys.iso L.nori he⟩,he⟩

/-- A packet with lift, from an affine presentation in arithmetic systems. -/
lemma of_affine [ArDeck] {u : O.Ax → ℂ} {t : Gauge ratInC → O.Ax → ℂ}
    (real : O.c.val *ᵥ u = starRingEnd ℂ ∘ u)
    (c : ∀ i, t (hg i) = u - (H.V.T (hg i)).val *ᵥ u)
    (n : ar (H.V.affineExtension u t))
    (mns : ∃ A : GL O ℂ, IsRationalPoint qbar A ∧
      A.val *ᵥ (u ∘ Sum.inr) = (tau ^ wt m) • (O.L m)) :
    ∃ (p : Packet O m) (L : p.Lift),
      p.u = u ∧ p.VQ = arH H.V ∧
      L.E = ASys.geom (H.V.affineExtension u t) := by
  let p : Packet O m := ⟨(arH H.V).restrict qbar id,u,H.W.pureWeight,real,mns⟩
  let L : p.Lift := {
    V := H.V.geom
    t := t ∘ resQ
    hodge := hodge_geom
    centered i := by
      change t (resQ (qbarHodgeGauge i)) = u - (H.V.T (resQ (qbarHodgeGauge i))).val *ᵥ u
      rw [ArDeck.res, c i]
    old := H.one
    nori := n.geom }
  exact ⟨p,L,rfl,rfl,rfl⟩

end Packet

namespace Examples

variable [PacketDeck] (h : Examples)
include h

lemma seed (O : Orbit) (m : ℕ) :
    ∃ (p : Packet O m) (L : p.Lift), p.Seed (ArchGeometric ⊥) HGeometric ∧
      RegPathTest.Generate L.E := by
  obtain ⟨H,hw,x,hx,⟨e⟩⟩ := h O m
  obtain ⟨p,L,hu,hv,hE⟩ := Packet.of_affine
    e.real e.centered e.nori (e.calibration.broad hx)
  refine ⟨p,L,⟨?_,L.isGood,?_,hv.symm ▸ hw⟩,hE.symm ▸ e.path⟩
  · rw [Packet.EQ, hu, hv, arH, ← RSys.restrict_affineExtension ⊥ e.centered]
    exact geom_arH e.nori
  · rw [hv]
    exact PacketDeck.polar H.geometric H.W.pureWeight

lemma env : Environment (ArchGeometric ⊥) HGeometric where
  noMix := inferInstance
  galois := inferInstance
  lValues := inferInstance
  seeds O m := by
    obtain ⟨p,_,hp,-⟩ := h.seed O m
    exact ⟨p,hp⟩
  arith := PacketDeck.bot
  geom := PacketDeck.geom

lemma path (hp : p.Good) : ∃ L : p.Lift, RegPathTest.Generate L.E := by
  obtain ⟨_,L,hp',hL⟩ := h.seed O m
  obtain ⟨_,e⟩ := h.env.compare hp'.geom hp
  obtain ⟨K,i⟩ := e.transport L
  exact ⟨K,RegPathTest.tensorClosed_generate.iso hL i⟩

end Examples

theorem Packets.assemblyStep [PacketDeck] (h : Examples) : Packets where
  exists_good O m := by
    obtain ⟨p,L,-⟩ := h.seed O m
    exact ⟨p,L.isGood⟩
  criterion _ := ⟨fun hp => ⟨(h.path hp).choose⟩, fun hn => hn.some.isGood⟩
  compare hp hq := by
    obtain ⟨_,e⟩ := h.env.compare hp hq
    exact ⟨_,e.extension⟩

open Curves

lemma regPath_field [Cobar.CurveFrameField] :
    RegPathTest.Generate.periodField ≤ periodField := by
  rw [RSys.Pred.periodField_generate, RSys.Pred.periodField_le_iff]
  intro a _ _ X h
  rw [matrixField_le_iff]
  cases h with
  | tate =>
    intro _ _
    change tau ∈ _
    exact log_mem_periodField (by rw [tau, Complex.exp_two_pi_mul_I]; exact one_mem _)
  | curve hc _ r => exact Cobar.CurveFrameField.one hc r
  | path hc _ _ _ r => exact Cobar.CurveFrameField.path hc r

lemma baseField_cut (m : ℕ) (D) (h : RSys.IsVelocityCut HGeometric (wt m) D) :
    baseField ≤ D.constField := by
  obtain ⟨E,hE⟩ := h
  have he : WeightVelocity HGeometric (wt m) E D := hE
  exact sup_le (he.short_le (wt_lt m)) (he.shaped_le (wt_odd m))

variable [PacketDeck]

lemma pure_baseField {a : Type} [DecidableEq a] [Fintype a] {X : HSys a} {w}
    (h : HGeometric X) (hp : X.PureWeight id w) :
    matrixField qbar X.P ≤ baseField := by
  have s : ShortSystem HGeometric X := ⟨h,w-2,hp.W_eq_bot (by omega), by
    rw [sub_add_cancel]
    exact hp.W_eq_top_of_exhaustive (PacketDeck.geom.exhausts h)⟩
  exact le_sup_of_le_left (RSys.Pred.matrixField_le_periodField s)

lemma baseField_tau : tau ∈ baseField :=
  matrixField_le_iff.mp (pure_baseField geometric_hTate
    (archTate_tateAction qbar).pureWeight) () ()

lemma Packet.Good.baseField_V (h : p.Good) :
    matrixField qbar p.V.P ≤ baseField :=
  pure_baseField (.subquotient h (.of_mono (p.V.hom_affIncl ..) injective_affIncl))
    p.pureWeight

theorem Consequences.assemblyStep [Cobar.CurveFrameField] (h : Examples) : Consequences where
  curve hp := by
    obtain ⟨L,hL⟩ := h.path hp
    rw [← L.E_hodge]
    exact (RSys.Pred.matrixField_le_periodField hL).trans regPath_field
  independent := h.env.independent baseField_cut baseField_tau
  translation := by
    intro c hc _ _ _ i hi _ _ _ _ hX _ hY
    exact h.env.translations baseField_cut (fun j => hc (i j)) (Subtype.val_injective.comp hi)
      (fun _ => (hc _).baseField_V) hX hY

end OAI.NumberTheory.Transcendence.MixedTate.Modular
