module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Port.Armada
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Target
public import OAI.NumberTheory.Langlands.WeightMonodromy.Helpers
import OAI.NumberTheory.Langlands.LengthScale
import OAI.NumberTheory.Langlands.VisibleCp
import OAI.NumberTheory.Langlands.WeightSum

/-!
# A staffed port

Install the sparse service and the sights together.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open Whirl Sight Sparse Restr Real Incidence

namespace Port

variable {p : ℕ} [Fact p.Prime] {K₀ K : GField} {ε δ L : ℝ} {m z : ℕ}
variable (P : Port p K₀ K ε δ L m)

def site : Sparse.Station P.r.A :=
  ⟨H m, Pi.single none (H m), 0⟩

lemma width_eq : width P.site.x = H m := by simp [site, width, Pi.single_apply]

lemma wide : 0 < width P.site.x := by rw [P.width_eq]; exact P.permit_m.H_pos

lemma ok : P.site.Ok P.r.world P.v :=
  ⟨P.permit_m.H_pos.le, P.width_eq, by rw [World.hub, P.free]; rfl⟩

lemma size : Sparse.Size (T m) P.site.H (exp (T m)) :=
  ⟨le_rfl, P.permit_m.H_exp, P.permit_m.T_H.trans P.permit_m.H_exp, le_rfl⟩

/-- Local slab scale. -/
def W : PosReal := ⟨P.r.height P.v, P.r.height_pos P.v⟩

abbrev weight := P.r.world.n P.v
abbrev base := P.r.base P.v

lemma weight_pos : 0 < P.weight := P.v.val.toPlace.weight_pos

lemma W_ge : 1 ≤ P.W.val :=
  (one_le_inv₀ P.weight_pos).mpr P.v.val.toPlace.weight_le_one

lemma base_le (w : PosReal) : P.base ≤ P.base + w :=
  le_add_of_nonneg_right w.property.le

variable [EN.Env]

structure Counter (Ω : Type) [Finite Ω] [Nonempty Ω] (rate : ℝ) where
  c : ℝ
  D : Restr.Result Ω P.r c rate
  sparse : AlwaysSparse D.panel
  wild : D.Wild
  service : Service P.r D.diagram (T m) P.bad P.v
  cab : Cabinet Ω p rate
  room : Chamber D.panel (D.diagram.loc P.v) P.site.x cab.signals (sail K) cab.bank

/-- At large enough ports sparse layouts can coexist with good sights. -/
theorem counters (ht : Sight.Target) (hs : Sparse.Theorem) :
    ∃ c : ℝ, ∀ {p : ℕ} [Fact p.Prime] {K₀ K ε δ L m} (P : Port p K₀ K ε δ L m),
      c ≤ T m →
      ∀ (Ω : Type) [Finite Ω] [Nonempty Ω] (rate : ℝ), 0 < rate → Nonempty (P.Counter Ω rate) := by
  obtain ⟨d, _, ht⟩ := ht
  obtain ⟨e, _, hs⟩ := hs
  refine ⟨max d e, ?_⟩
  intro p _ K₀ K ε δ L m P hc Ω _ _ rate hr
  obtain ⟨D,hw,hp,h⟩ := ht P.r P.setup.request p P.v P.prime P.free
    (sail K) (K.localCp (localPlace p))
    (fun x => by rw [P.visible]; exact K.norm_localCp ..)
    (fun g x => by rw [P.incl]; exact K.localCp_localProj ..)
    Ω rate hr
  obtain ⟨cab,⟨room⟩⟩ := h _ P.wide
  obtain ⟨hd,he⟩ := max_le_iff.mp hc
  exact ⟨⟨d,D,hp,hw,hs he P.setup D.valid D.bounded hd (hw _),cab,room⟩⟩

namespace Counter

variable {P} {Ω : Type} [Finite Ω] [Nonempty Ω] {rate : ℝ} (C : P.Counter Ω rate)

abbrev loc := C.D.diagram.loc P.v

lemma works {S} (hz : Permit p L m z) (h : P.Buoy z S) :
    Works P.r C.D.diagram P.bad P.v (T m) (exp (T m)) P.le le_rfl P.site (P.arm z S) := by
  obtain ⟨_,s⟩ := h.sheet
  exact C.service P.le le_rfl P.low P.root P.ok P.size s (h.fits hz)
    (h.contact.mono hz.b_le) (saturated_refl _)

lemma packs [Sparse.PackingAPI] {S} (h : P.Buoy z S) (w : PosReal) :
    C.loc.Packs P.weight P.site (P.arm z S) P.placeOf.phaseData P.base (P.base + w) := by
  obtain ⟨_,s⟩ := h.sheet
  exact (PackingAPI.packsAll (C.D.valid.sheetBase (C.wild _)) P.ok).packs s (P.base_le _)

abbrev slab (w : PosReal) := C.loc.slab P.site.x P.base (P.base + w)

lemma len_eq (w : PosReal) :
    len C.D.C (C.slab w) = P.weight * w * width P.site.x := by
  unfold slab loc
  rw [((C.D.valid.basic P.v).slab P.wide.le).len (P.base_le w), add_sub_cancel_left]
  unfold weight
  ring

lemma len_broad : len C.D.C (C.slab P.W) = H m :=
  (C.D.valid.len_board P.v P.wide.le).trans P.width_eq

lemma len_pos (w) : 0 < len C.D.C (C.slab w) := by
  rw [C.len_eq]
  exact mul_pos (mul_pos P.weight_pos w.property) P.wide

/-- Normalize each slab to unit length. -/
abbrev panel (w) := focusAt C.D.panel _ (C.len_pos w) C.D.rate_eq

def view (w) : View (C.panel w).panel C.cab.signals C.room.lens w (C.panel w).X :=
  (C.room.plate.view P.base w).focusAt (C.len_pos w) C.D.rate_eq

lemma defect_le {w} {ι : Type} (M : Layout (C.slab w) ι) {r : ℝ}
    (h : M.defect (len C.D.C) ≤ len C.D.C (C.slab w) * r) :
    M.defect (len (C.panel w).C) ≤ r :=
  (M.defect_rescale _ (inv_pos.mpr (C.len_pos w))).trans_le
    ((inv_mul_le_iff₀ (C.len_pos w)).mpr h)

end Counter
end Port
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
