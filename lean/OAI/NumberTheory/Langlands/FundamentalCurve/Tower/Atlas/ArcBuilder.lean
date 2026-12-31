module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveFrame
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.Page.PageTransfer
import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger.PageArc

/-!
# Characterizing product arcs by pages
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

variable [ActiveWindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

namespace Atlas
variable {A : T.Atlas} [A.Valid]
    {w u : NNReal} {f : Profile T.K} {i : J}
open Ledger WireSys


/-- Data to construct a product arc, only using profiles. -/
structure Book (i : J) (a : Profile T.K → (A.ledger y).Page) : Prop where
  holds (f : _) : (a f).Holds f.mass
  travels (f : _) (p) : (a f).Travels f.mass id p
  kernel (f : _) (w : _) : (a f).K w = A.kernel i w.property f
  restrict {w : NNReal} {f g : Profile T.K} (h : g ≤ f) (hf : f.mass ≤ w)
    {X : _} (x : (T.prod J).pred X) :
    (a f).jet w x ⊔ (a g).den w X = (a g).jet w x

@[instance_reducible]
def parse (A : T.Atlas) [A.Valid] (y : J) (j : Arc (T.prod J) A.tapeWire T.Z)
    (f : Profile T.K) : (A.ledger y).Page where
  K w := j.kernel w f
  jet w := j.wCut w f

abbrev page (A : T.Atlas) [A.Valid] (y i : J) :=
  A.parse y (A.arc y i)

variable {j : Arc (T.prod J) A.tapeWire T.Z}

theorem JetArc.book (hj : A.JetArc y i j) : Book i (A.parse y j) where
  kernel f w := hj.kernel w f
  restrict h hf _ x := (hj.ready hf).restrict (earlier_profile h)
    (earlier_profile le_rfl) x
  travels f p := fun _ _ hf hu _ x => (hj.transport hf hu p).pre x
  holds f := {
    toOK := A.ledgerOK y
    nonneg := f.mass_nonneg
    rk_K hf := by have e := (hj.ready hf).rk_kernel; rw [hj.mult] at e; exact e
    bot hf _ := (hj.ready hf).wCut_bot
    rank hf _ x := by have e := (hj.ready hf).rk_wCut x; rw [hj.mult] at e; exact e
    inc hf _ _ g := (hj.ready hf).wCut_inc g
    lcyl hf X _ x := (hj.ready hf).wCut_lcyl X x
    carry hf hu p _ _ x := (T.prod J).map_le_iff.mpr ((hj.transport hf hu p).pre x).ge
    sections_le hf := hj.sections_le hf
    generated := fun _ hf _ _ _ hx hk => hj.generated hf hx hk }

omit [SecondCountableTopology T.K] in
private theorem of_raw (a : (T.Z → ℝ) → (A.ledger y).Page)
    (h : Book i (fun f => a f)) : A.JetArc y i (Ledger.arc a) where
  mult := rfl
  kernel w f := h.kernel f w
  ready hf := Ledger.ready a h.holds h.restrict hf
  transport {_ _ f} hf hu p := Ledger.transport a (h.holds f) (h.travels f p) hf hu
  clear {_ f} hf _ _ hx := (h.holds f).jet_clear hf hx
  sections_le {_ f} hf _ x := (h.holds f).sections_le hf x
  generated {_ f} hf _ _ _ hx hk := (h.holds f).generated_eq hf hx hk
  exhaust f _ _ hx := (h.holds f).exhaust (A.boundedBelowApprox y hx)

variable {a : Profile T.K → (A.ledger y).Page}

omit [SecondCountableTopology T.K] in
theorem Book.valid (h : Book i a) : A.JetArc y i (A.arc y i) := by
  unfold Atlas.arc
  apply Classical.epsilon_spec
  refine ⟨_, of_raw (fun d => a (asProfile d)) ?_⟩
  simpa only [asProfile_apply]

theorem Book.eq (h : Book i a) (hf : f.mass ≤ w) (x : (T.prod J).pred X) :
    (A.arc y i).wCut w f x = (a f).jet w x := by
  have k := h.valid.book
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  exact Page.transfer (k.holds f) (h.holds f) (k.travels f p) (h.travels f p)
    rfl rfl (.id _) (.id _) (fun u => (k.kernel _ u).trans (h.kernel _ _).symm)
    (fun _ _ => rfl) hf x

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
