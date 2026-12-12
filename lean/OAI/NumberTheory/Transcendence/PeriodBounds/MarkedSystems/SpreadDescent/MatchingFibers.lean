module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.EtaleFrameRule
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Sub
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Dual
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Tens
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Sum
public import OAI.NumberTheory.Transcendence.Groups.RSys.Gen
import OAI.NumberTheory.Transcendence.Groups.Hodge.Encoding
import OAI.NumberTheory.Transcendence.Groups.RSys.Graph
import OAI.NumberTheory.Transcendence.Deep.Artin.BETOps

/-!
# Matching slots

Mechanism for transporting subobjects of Gauge systems to sub-MHS
at a different embedding.

Uses/adapts earlier work throughout, especially
IteratedPeriods.EtaleFrameRule and PeriodRelations.FiniteMeasurement.PeriodComparison (slots),
Groups.RSys.Transport (transfer),
OAI.NumberTheory.Transcendence/Narrow/ValidOps (operations).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open AlgebraicGeometry Matrix Groups RSys Arith.Local Cell OAI.NumberTheory.Transcendence.MumfordTate
open OAI.NumberTheory.Transcendence.IteratedPeriods (EtaleFrameRuleFacts twistGauge targetHodgeGauge etaleGauge)

variable {k : Type} [Field k] {s t : k →+* ℂ} {p : ℕ} [Fact p.Prime]
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

/-- `X` system at embedding `s`, `M` at `σ ∘ s` (intended).
`b` comparison jump on de Rham, `u` p-adic comparison:
both transporting Betti coordinates at `s` to those at `σ ∘ s`.
Identities controlling subobject transport. -/
structure GLinkAt (σ : GalC) (X : GSys s n) (M : MHS n) (u : GL n ℚ_[p])
    (b : GL n ℂ) : Prop where
  jump (τ : GalC) : X.T (twistGauge s σ τ) = b⁻¹ * twist τ b
  hod (z : HT) : X.T (targetHodgeGauge s σ z) = b⁻¹ * M.action z * b
  et : X.T (etaleGauge s σ ⟨p, Fact.out⟩) =
    b⁻¹ * GeneralLinearGroup.map (stdEmb p) u

def GLink (σ : GalC) (X : GSys s n) (M : MHS n) (u : GL n ℚ_[p]) : Prop :=
  ∃ b, GLinkAt σ X M u b

variable {σ : GalC} {X : GSys s n} {M : MHS n} {u : GL n ℚ_[p]} {b : GL n ℂ}
  {L : Submodule ℂ (n → ℂ)}

lemma GLinkAt.transfer_sub (H : GLinkAt σ X M u b) (h : X.IsSub L) :
    M.IsSub (glSub b L) ∧
    glSub (GeneralLinearGroup.map (stdEmb p) u) L = glSub b L := by
  -- Groups.RSys.Transport:subspace
  have hx (g) (d : GL n ℂ) (hd : X.T g = b⁻¹ * d) : glSub d L = glSub b L := by
    rw [← (glSub b).symm_apply_eq, glSub_symm, ← glSub_mul, ← hd]
    exact (h.stable _).glSub_eq
  refine ⟨MHS.isSub_iff.mpr ⟨?_, fun z => ?_⟩, hx _ _ H.et⟩
  · refine definedOver_iff_twistSub.mpr fun τ hτ => ?_
    rw [twistSub_glSub, h.defined.twistSub_eq hτ]
    exact hx _ _ (H.jump τ)
  · rw [matStable_iff_glSub, ← glSub_mul]
    exact hx _ _ ((H.hod z).trans (mul_assoc ..))

lemma GLink.transfer_sub (H : GLink σ X M u) (h : X.IsSub L) :
    M.IsSub (glSub (GeneralLinearGroup.map (stdEmb p) u) L) := by
  obtain ⟨b,H⟩ := H
  obtain ⟨s,e⟩ := H.transfer_sub h
  exact e.symm ▸ s

variable {Y : GSys s m} {N : MHS m} {v : GL m ℚ_[p]} {c : GL m ℂ}

lemma GLinkAt.sum (h : GLinkAt σ X M u b) (h' : GLinkAt σ Y N v c) :
    GLinkAt σ (X.sum Y) (M.sum N) (glSum (u,v)) (glSum (b,c)) where
  jump τ := by
    rw [sum_T, h.jump, h'.jump, twist_glSum, ← map_inv, ← map_mul]
    rfl
  hod z := by
    rw [sum_T, h.hod, h'.hod, MHS.sum_action, ← map_inv, ← map_mul, ← map_mul]
    rfl
  et := by
    rw [sum_T, h.et, h'.et, map_glSum, ← map_inv, ← map_mul]
    rfl

lemma GLink.sum (h : GLink σ X M u) (h' : GLink σ Y N v) :
    GLink σ (X.sum Y) (M.sum N) (glSum (u,v)) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,h'⟩ := h'
  exact ⟨_, h.sum h'⟩

lemma GLinkAt.tens (h : GLinkAt σ X M u b) (h' : GLinkAt σ Y N v c) :
    GLinkAt σ (X.tens Y) (M.tens N) (glTens (u,v)) (glTens (b,c)) where
  jump τ := by
    rw [tens_T, h.jump, h'.jump, twist_glTens, ← map_inv, ← map_mul]
    rfl
  hod z := by
    rw [tens_T, h.hod, h'.hod, MHS.tens_action, ← map_inv, ← map_mul, ← map_mul]
    rfl
  et := by
    rw [tens_T, h.et, h'.et, map_glTens, ← map_inv, ← map_mul]
    rfl

lemma GLink.tens (h : GLink σ X M u) (h' : GLink σ Y N v) :
    GLink σ (X.tens Y) (M.tens N) (glTens (u,v)) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,h'⟩ := h'
  exact ⟨_, h.tens h'⟩

lemma GLinkAt.dual (h : GLinkAt σ X M u b) :
    GLinkAt σ X.dual M.dual (glDual u) (glDual b) where
  jump τ := by
    rw [dual_T, h.jump, twist_glDual, ← map_inv, ← map_mul]
  hod z := by
    rw [dual_T, h.hod, MHS.dual_action, ← map_inv, ← map_mul, ← map_mul]
  et := by
    rw [dual_T, h.et, map_glDual, ← map_inv, ← map_mul]

lemma GLink.dual (h : GLink σ X M u) :
    GLink σ X.dual M.dual (glDual u) := by
  obtain ⟨_,h⟩ := h
  exact ⟨_, h.dual⟩

lemma GLink.transfer_hom (h : GLink σ X M u) (h' : GLink σ Y N v)
    {f : Matrix m n ℂ} (hf : X.IsHom Y f) :
    M.IsHom N ((GeneralLinearGroup.map (stdEmb p) v).val *
      f * ((GeneralLinearGroup.map (stdEmb p) u)⁻¹).val) := by
  -- As in MumfordTate.G.SubTransport:matchedHom_of_sum
  have hs := (h.sum h').transfer_sub (isSub_matGraph_iff.mpr hf)
  rw [map_glSum, glSub_matGraph] at hs
  rw [← MHS.sys_isHom, ← isSub_matGraph_iff, ← MHS.sum_sys, MHS.sys_isSub]
  exact hs

/-! ## Cell cohomology -/

open OAI.NumberTheory.Transcendence.IteratedPeriods OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement

variable [IsAlgClosed k] [ArtinKit]
  {C : Cell (SchFT k)} {i : ℤ}

lemma relay_eq (h : ∀ x, σ (s x) = t x)
    {a : C.BBasis s i n} {a' : C.BBasis t i n}
    (he : Expresses u.val (C.BET (Sp.pt s) p i ∘ a) (C.BET (Sp.pt t) p i ∘ a')) :
    relay ⟨p, Fact.out⟩ h a a' = u := by
  -- cf. relay_eq_etTrans
  refine Units.ext <| (expresses_std ⟨p, Fact.out⟩ h a a').unique ?_
    (a'.formsBasis.map_bc ((C.isCart_bc _).isBC_etLift ..)).linearIndependent
  simp_rw [Along.etLift_apply, Along.BET_pullB]
  exact he.map ((C.bc (Sp.map t)).pullET p i)

variable [EtaleFrameRuleFacts] [FrameMixed]

lemma GLinkAt.frames (h : ∀ x, σ (s x) = t x)
    {r : C.Frames s i n} {r' : C.Frames t i n}
    (hd : r.d = r'.d)
    (he : Expresses u.val (C.BET (Sp.pt s) p i ∘ r.b) (C.BET (Sp.pt t) p i ∘ r'.b)) :
    GLinkAt σ (C.gsys s i r.b) r'.mhs u (r'.period⁻¹ * twist σ r.period) where
  jump τ := EtaleFrameRuleFacts.twistGauge_gl h hd τ
  hod z := EtaleFrameRuleFacts.targetHodgeGauge_gl h hd z
  et := by rw [← relay_eq h he]; exact EtaleFrameRuleFacts.etaleGauge_gl h hd _

lemma GLink.frame (h : ∀ x, σ (s x) = t x)
    {a : C.BBasis s i n} {r' : C.Frames t i n}
    (he : Expresses u.val (C.BET (Sp.pt s) p i ∘ a) (C.BET (Sp.pt t) p i ∘ r'.b)) :
    GLink σ (C.gsys s i a) r'.mhs u :=
  ⟨_, GLinkAt.frames h (r := ⟨a, r'.d⟩) (r' := r') rfl he⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
