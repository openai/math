module

public import OAI.NumberTheory.Langlands.LatticeModifications.Roll.Window
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus
public import OAI.NumberTheory.Langlands.LatticeModifications.DapClip
public import OAI.NumberTheory.Langlands.LatticeModifications.Rewind

/-! # Unconditionally defined row-shadow roll for any clipping -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open DG _root_.CategoryTheory

variable {I J D T ι : Type} [SmallCategory T] {M : Machine J}

/-- Playbill with prescribed heading and full stock of seeds. -/
@[instance_reducible] def Playbill.seat (B : Playbill M D ι) (H : Hedge M) (h : Heading D ι) :
    Playbill M D ι :=
  { B with edict := { B.edict with head := h }, grove := H.grove }

namespace Clippings
variable {U : UFrame I} {S : I → Type} {p : ∀ i, S i → J}
    (c : Clippings U M p)
    (i : I)

def bud (v : c.grove.V) :=
  v.grain.retake (p i) (v.width i)

def leaf (v : c.grove.V × D) : Sheet (M.retake (p i)).N D :=
  (c.bud i v.1).sheet v.2

variable [AddCommGroup D]

/-- Seed stroke retaken to row i. -/
def stem (eff : D → Prop) {v w} (e : (c.grove.seeds eff).edge v w) :
    MX (M.retake (p i)) (c.leaf i v).box (c.leaf i w).box :=
  ((c.grove.shoot eff e).retake (p i) (v.1.width i) (w.1.width i)).mx

variable (a : Abacus (M.retake (p i)) D T)

def foil (v : c.grove.V × D) (t : T) :=
  (a.stamp.sheet D * c.leaf i v) * a.ruler.sheet t

def skim (v : c.grove.V × D) {t u} (f : t ⟶ u) :
    MX (M.retake (p i)) (c.foil i a v t).box (c.foil i a v u).box :=
  (a.ruler.reel.map f).wl _

def ink (eff : D → Prop) {v w} (e : (c.grove.seeds eff).edge v w) (t) :
    MX (M.retake (p i)) (c.foil i a v t).box (c.foil i a w t).box :=
  ((c.stem i eff e).wl a.stamp.batch).wr _

/-- Row-shadow roll of the abacus. -/
def shade (h : Heading D ι) (r : Reader (M.retake (p i)) D) :
    Roll (c.grove.seeds h.eff) T r.heart.C where
  live v t := h.Live (c.foil i a v t).tag
  obj v t := r.obj (c.foil i a v t)
  map v {_ _} f := r.map _ _ (c.skim i a v f)
  stroke e t := r.map _ _ (c.ink i a h.eff e t)

-- Avoid unfolding projection chains when comparing to a seated playbill.
set_option backward.isDefEq.lazyProjDelta false in
/-- On seeds defined in the row, the shadow gives literally the abacus. -/
def window (h : Heading D ι) (B : Playbill (M.retake (p i)) D ι) :
    Roll.Window (c.lift h.eff i) (c.shade i a h B.reader) (a.roll (B.seat (c.row i) h)) where
  live _ p := p
  iso _ _ _ := Iso.refl _
  map _ _ {_ _} _ := (Category.comp_id _).trans (Category.id_comp _).symm
  stroke e _ _ _ _ := by
    cases e <;> exact (Category.comp_id _).trans (Category.id_comp _).symm

section Retake
open Supply Filter

variable (B : Playbill M D ι) (h : Heading D ι) (a : Abacus M D T)

abbrev front :=
  (a.roll (B.seat c.flat h)).pre (c.forget h.eff)

abbrev raw (v : (c.grove.seeds h.eff).Obj) (t : T) :=
  a.plate (B.seat c.flat h) ((c.forget _).obj v) t

theorem skim_retake (v : (c.grove.seeds h.eff).Obj) {t u} (f : t ⟶ u) :
    c.skim i (a.retake (p i)) v f =
      (a.nav (B.seat c.flat h) ((c.forget _).obj v) f).retake (p i) :=
  rfl

theorem ink_retake {v w} (e : (c.grove.seeds h.eff).edge v w) (t) :
    c.ink i (a.retake (p i)) h.eff e t =
      (a.stroke (B.seat c.flat h) ((c.forget _).map e) t).retake (p i) := by
  cases e <;> rfl

def drift (u : c.Clip) : Col → ℚ :=
  u.width i - u.grain.width

theorem foil_width (v : (c.grove.seeds h.eff).Obj) (t) :
    (c.foil i (a.retake (p i)) v t).tag.width =
      (c.raw B h a v t).tag.width + c.drift i v.1 := by
  show 0 + v.1.width i + _ =
    0 + v.1.grain.width + _ + (v.1.width i - v.1.grain.width)
  rw [zero_add, zero_add, add_comm v.1.grain.width, add_assoc, add_sub_cancel, add_comm]
  rfl

variable {c}
namespace Valid
variable (k : c.Valid)
include k

theorem drift_small (u : c.Clip) :
    Tendsto (fun i => c.drift i u) U.f (nhds 0) :=
  (sub_self u.grain.width) ▸
    ((k.tendsto u.grown u.eligible).sub tendsto_const_nhds :
      Tendsto _ _ (nhds (u.grain.width - u.grain.width)))

theorem drift_good (u : c.Clip) :
    ∀ᶠ i in U.f, c.flat.st.F.supports (c.drift i u) ∧ 0 ≤ c.drift i u := by
  filter_upwards [u.eligible,k.year,k.le u.grown u.eligible] with i v e z
  exact ⟨(e.face ▸ v.width.supports : c.flat.st.F.supports (u.width i)).sub u.grown.width.supports,
    sub_nonneg.mpr z⟩

theorem lit
    (stable : ∀ x d, h.live x d → ∀ᶠ u in nhds 0,
      c.flat.st.F.supports u → 0 ≤ u → h.live (x+u) d)
    (r : ∀ i, Reader (M.retake (p i)) D)
    (v t) (l : (c.front B h a).live v t) :
    ∀ᶠ i in U.f, (c.shade i (a.retake (p i)) h (r i)).live v t := by
  let z := (c.raw B h a v t).tag
  filter_upwards [(k.drift_small v.1).eventually (stable z.width z.yaw l),
    k.drift_good v.1] with i y g
  change h.live (c.foil i _ v t).tag.width z.yaw
  rw [c.foil_width i B h a]
  exact y g.1 g.2

end Valid
end Retake
end Clippings
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
