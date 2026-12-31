module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Boiler
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Fee
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pool
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MeterSample
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wire
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Word
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic

/-! # Transfer of actions to the boiler -/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Boiler

open ArithmeticIntersections
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} {R : Arith} (b : W.Boiler R) {X Y : W.C}

@[expose] public def takeEnd (x : W.End X) : R.End b.scalar (b.bundle X).gen :=
  KEnd.hom.symm (b.take (KEnd.hom x))

namespace Valid

variable {b} (hb : b.Valid)
include hb

public lemma rat_takeEnd [KAction W.scalar] {x : W.End X} (hx : (W.meter X).rat x) :
    ((b.bundle X).meter b.scalar).rat (b.takeEnd x) := by
  change (b.bundle X).form.pole (b.bundle X).form (b.take (KEnd.hom x)) < ⊤
  rw [hb.pole hx]
  exact ENNReal.ofReal_lt_top

variable [W.Laws]

public lemma height_takeEnd {x : W.End X} (hx : (W.meter X).rat x) :
    ((b.bundle X).meter b.scalar).height (b.takeEnd x) = (W.meter X).height x := by
  change ((b.bundle X).form.pole (b.bundle X).form (b.take (KEnd.hom x))).toReal / _ = _
  rw [hb.pole hx, ENNReal.toReal_ofReal (W.score.height_nonneg hx), hb.rank]
  rfl

public lemma zero : b.take (0 : Mor X Y) = 0 := by
  have h : W.score.rat (0 : Mor X Y) := W.score.rat_zero
  simpa using hb.add h h

variable {B : Type} [Ring B] [Algebra k B] {ρ : B →ₐ[k] W.End X}
  (hr : ∀ x, (W.meter X).rat (ρ x))

/-- Arithmetic realization of a rational wire action. -/
@[expose] public def realize :
    B →ₐ[k] R.End b.scalar (b.bundle X).gen where
  toFun x := b.takeEnd (ρ x)
  map_zero' := by rw [map_zero]; exact hb.zero
  map_one' := by rw [map_one]; exact hb.aid X
  map_add' x y := by rw [map_add]; exact hb.add (hr x) (hr y)
  map_mul' x y := by rw [map_mul]; exact hb.seq (hr y) (hr x)
  commutes' a := by rw [AlgHom.commutes]; exact hb.scalar a X

public lemma rat_realize (x) : ((b.bundle X).meter b.scalar).rat (hb.realize hr x) :=
  hb.rat_takeEnd (hr x)

public lemma height_realize (x) : ((b.bundle X).meter b.scalar).height (hb.realize hr x)
    = (W.meter X).height (ρ x) := hb.height_takeEnd (hr x)

end Valid
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Boiler
end

/-! # Sampling on words -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame

open Shadow ArithmeticIntersections

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
variable {W : Wires A k} {P : Pool W.Live} {d : Model k P}
  {F : W.Frame d} {s : Scores A d.R} {g : d.R → ℝ}
variable {R : Arith} {b : W.Boiler R} {ℓ : Arith.TorsionLength R}

public lemma Sound.pair_place [KAction W.scalar] (h : F.Sound) (x y : d.R) :
    ∃ w i j, h.place w i = x ∧ h.place w j = y := by
  classical
  obtain ⟨u,hu⟩ := d.cover x
  obtain ⟨v,hv⟩ := d.cover y
  obtain ⟨w,hw⟩ := P.exists_word (u ∪ v)
  obtain ⟨i,hi⟩ := h.exists_place w (d.mono (hw ▸ Finset.subset_union_left) hu)
  obtain ⟨j,hj⟩ := h.exists_place w (d.mono (hw ▸ Finset.subset_union_right) hv)
  exact ⟨w,i,j,hi,hj⟩

namespace Good
variable [W.Laws] [s.Play d] (h : F.Good s) (hb : b.Valid) (hg : F.Agrees b ℓ g)
include hb

public lemma height_place_eq (w : P.Word) {x}
    (hx : (W.meter w.obj).rat x) :
    (s.meter k).height (h.toSound.place w x) =
      ((b.bundle w.obj).meter b.scalar).height (b.takeEnd x) :=
  ((h.place_embeds w).height hx).trans (hb.height_takeEnd hx).symm

include hg

omit [s.Play d] in
public lemma fee_place_eq (w : P.Word) {x}
    (hx : (W.meter w.obj).rat x) :
    g (h.toSound.place w x) = (b.bundle w.obj).form.fee b.scalar ℓ (b.takeEnd x) := by
  rw [Sound.place_apply, hg _ _ hx, Arith.Form.fee, hb.rank]
  rfl

/-- A word realization gives a sample. -/
@[expose] public def sample (w : P.Word) {B : Type} [CommRing B] [Algebra k B]
    {ρ : B →ₐ[k] W.End w.obj} (hr : ∀ x, (W.meter w.obj).rat (ρ x)) :
    ℓ.Sample b.scalar (s.meter k) g ((h.toSound.place w).comp ρ) where
  X := (b.bundle w.obj).gen
  form := (b.bundle w.obj).form
  action := hb.realize hr
  rat := hb.rat_realize hr
  height x := h.height_place_eq hb w (hr x)
  cost x := h.fee_place_eq hb hg w (hr x)

variable (hp : ℓ.Pays b.scalar)
include hp h

lemma pays_bound {x} (hx : (s.meter k).rat x) :
    0 ≤ g x ∧ g x ≤ (s.meter k).height x := by
  obtain ⟨w,i,_,rfl,-⟩ := h.toSound.pair_place x x
  have hi := (h.place_embeds w).rat.mp hx
  rw [h.fee_place_eq hb hg w hi, h.height_place_eq hb w hi]
  exact hp.bound _ (hb.rat_takeEnd hi)

public theorem carries_of_agrees [hm : (s.meter k).Regular] : (s.meter k).Carries g where
  nonneg hx := (h.pays_bound hb hg hp hx).1
  le hx := (h.pays_bound hb hg hp hx).2
  mul {x y} hx hy := by
    obtain ⟨w,i,j,rfl,rfl⟩ := h.toSound.pair_place x y
    have hi := (h.place_embeds w).rat.mp hx
    have hj := (h.place_embeds w).rat.mp hy
    have hij : (W.meter w.obj).rat (i*j) :=
      (h.place_embeds w).rat.mp (by rw [map_mul]; exact hm.rat_mul hx hy)
    have eq : b.takeEnd (i*j) = b.takeEnd i * b.takeEnd j := hb.seq hj hi
    rw [← map_mul, h.fee_place_eq hb hg w hi, h.fee_place_eq hb hg w hj,
      h.fee_place_eq hb hg w hij, eq]
    exact hp.mul _ (hb.rat_takeEnd hi) (hb.rat_takeEnd hj)

  exists_price _ hr := h.exists_price (by
    intro B _ _ r hr hm w σ hσ
    apply hp.prices hr hm
    intro n
    rw [← hσ n]
    exact h.sample hb hg _ (fun x =>
      (h.place_embeds _).rat.mp (by rw [← AlgHom.comp_apply, hσ]; exact hr.rat ..))) hr

end Good
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame
