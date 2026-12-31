module

public import OAI.NumberTheory.Langlands.RankedInterval
public import OAI.NumberTheory.Langlands.CutTilt
public import OAI.NumberTheory.Langlands.FuelDefs

/-!
# Profiles under change of presentation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

/-- Regular cuts and scalar price on a lattice. -/
structure Office (L : Type*) where
  reg : L → Prop
  d : L → ℝ

namespace Office

variable {L M : Type*} [Lattice L] [Ranked L]
variable (p : Office L)

def shift (a : ℝ) : Office L :=
  ⟨p.reg, fun x => p.d x - a * rk x⟩

def call (J : CutTilt L) (t : ℝ) :=
  rawProfit p.reg (fun x => p.d x + J.bonus x) t

@[simp] lemma call_nil (t : ℝ) : p.call [] t = rawProfit p.reg p.d t := by
  simp [call]

lemma call_shift (a : ℝ) (J : CutTilt L) (t : ℝ) :
    (p.shift a).call J t = p.call J (t + a) := by
  simp only [call, shift, rawProfit]; congr 1; funext x; ring

variable [Lattice M] [Ranked M]

structure Link (q : Office M) (f : L → M) : Prop where
  onto : Function.Surjective f
  le : ∀ {x y}, f x ≤ f y ↔ x ≤ y
  rk' : ∀ x, rk (f x) = rk x
  reg : ∀ x, q.reg (f x) ↔ p.reg x
  fee : ∀ x, p.reg x → q.d (f x) = p.d x

namespace Link

variable {p} {q : Office M} {f : L → M}
variable (h : p.Link q f)
include h

lemma injective : Function.Injective f :=
  fun _ _ e => le_antisymm (h.le.mp e.le) (h.le.mp e.ge)

def iso : L ≃o M where
  toEquiv := .ofBijective f ⟨h.injective,h.onto⟩
  map_rel_iff' := h.le

lemma inf (x y) : f (x ⊓ y) = f x ⊓ f y := map_inf h.iso x y

lemma bonus (J : CutTilt L) (x) : (J.refMap f).bonus (f x) = J.bonus x := by
  induction J with
  | nil => simp
  | cons _ _ ih => simp [ih, ← h.inf, h.rk']

lemma uses (J : CutTilt L) : (J.refMap f).Uses q.reg ↔ J.Uses p.reg := by
  simp [CutTilt.uses_refMap,Function.comp_def,h.reg]

lemma call (J : CutTilt L) (t) :
    q.call (J.refMap f) t = p.call J t := by
  let e : Subtype p.reg ≃ Subtype q.reg :=
    Equiv.subtypeEquiv h.iso.toEquiv (fun x => (h.reg x).symm)
  unfold Office.call rawProfit
  rw [← e.iSup_comp]
  congr 1
  funext x
  change q.d (f x) + (J.refMap f).bonus (f x) - t * rk (f x) = _
  rw [h.fee x x.property, h.bonus, h.rk']

lemma shift (a : ℝ) : (p.shift a).Link (q.shift a) f where
  onto := h.onto
  le := h.le
  rk' := h.rk'
  reg := h.reg
  fee x hx := by
    change q.d _ - _ = p.d _ - _
    rw [h.fee x hx, h.rk']

end Link
end Office
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
