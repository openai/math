module
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Inside
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Season

/-!
# Reader needed only on the interior

Evidence for Reader may involve dense sampling of translates.
For an offset plaque that might even have isolated points,
we also give a variant requiring Reader only for its interior.
The change of mask is free for color on lit inputs: use Accounts on
real components, hence additivity and bound by residual mass.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal

set_option autoImplicit false
open scoped Ac

universe u
variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x y : Hall.{u} S} {M : Type} {bank : Bank S} {d : Deal x y M} {a b : M}

private lemma batch_null (h : ∀ i j, d.mass i j a = 0) (i j) :
    d.batch.mass i j a = 0 := by
  have r (k l) : d.batchR.mass k l a = 0 := by
    cases l
    · exact h ..
    · simp [batchR, h]
  cases i
  · exact r ..
  · simp [batch, batchL, r]

variable [GeneralizedBooleanAlgebra M]

private lemma bill_submask (p : d.Accounts bank) (le : b ≤ a)
    (zero : ∀ i j, d.mass i j (a \ b) = 0)
    {g : Booth x} {h : Booth y} (hg : g.Good) (hh : h.Good)
    {χ ψ K L} (xx : Quotes bank g.station χ K) (yy : Quotes bank h.station ψ L) :
    d.bill bank a χ ψ = d.bill bank b χ ψ := by
  have law := p.law _ _ hg hh
  have z := law.bound (a \ b) xx yy
  rw [zero, mul_zero, abs_nonpos_iff] at z
  rw [(p.account _).eq hg hh ⟨_,xx⟩ ⟨_,yy⟩,
    (p.account _).eq hg hh ⟨_,xx⟩ ⟨_,yy⟩,
    (law.additive ⟨_,xx⟩ ⟨_,yy⟩).split a b, z, zero_add, inf_eq_right.mpr le]

lemma color_submask (p : d.batch.Accounts bank) (le : b ≤ a)
    (zero : ∀ i j, d.mass i j (a \ b) = 0)
    {χ ψ} (qx : Lit bank x χ) (qy : Lit bank y ψ) :
    d.color bank a χ ψ = d.color bank b χ ψ := by
  obtain ⟨_,hg,_,xr,xi⟩ := qx
  obtain ⟨_,hh,_,yr,yi⟩ := qy
  have z := batch_null zero
  unfold color ink
  apply Complex.ext
  · rw [complex_re, complex_re,
      bill_submask p le z hg hh xr yr, bill_submask p le z hg hh xi yi]
  · rw [complex_im, complex_im,
      bill_submask p le z hg hh xr yi, bill_submask p le z hg hh xi yr]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station

set_option autoImplicit false
open ArithmeticIntersections Arith Supply Solo Pair Pair.Illum Exchange Exchange.Borealis
open DG _root_.MeasureTheory

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} [Reamp.{0}] [Serre.Available.{0}] {I : Type}
  [Db.Law] {U : UFrame I} {H : Plaza.Station W U} {c : Seal.Mode} {C : Worth.Patch S}

lemma Twinkle.color_inside (s : H.Twinkle c C.area)
    {e : H.spool} (y : H.Y c e) (x : H.X c e)
    {ψ χ} (ly : Deal.Lit H.bank y.hall ψ) (lx : Deal.Lit H.bank x.hall χ)
    (Ω : Anchor.Plaque S) :
    (H.dealAt C.area y x).color H.bank Ω ψ χ =
      (H.dealAt C.area y x).color H.bank (inside Ω) ψ χ := by
  refine Deal.color_submask (s.accounts y x) (inside_le Ω) ?_ ly lx
  intro i j
  change C.area (Ω \ inside Ω) * _ = 0
  rw [area_sdiff_inside, zero_mul]

variable [VelocityKit.{0}] {D : Daylight S} {r : Wall.Reservoir}

local notation "μ" => Offset.Haar S.n k S.b

lemma Season.exchange_inside (s : H.Season D r c C.area C.Allows) [HaveLocale]
    {e : H.spool} (y : H.Y c e) (x : H.X c e)
    {p : H.Pulse} {ψ : y.hall.cat → ℂ} {χ : x.hall.cat → ℂ}
    (clear : H.Clear D r true p) (maker : H.Cast c p χ)
    (lit : Deal.Lit H.bank y.hall ψ)
    (fee : Thrift y.O.venue.P H.m (cr ψ))
    (fee' : Thrift y.O.venue.P H.m (ci ψ))
    {Ω L} (reader : H.Reader D r p y ψ (inside Ω) L)
    (yes : C.Allows (reverse H.P.l Ω))
    {E : Set (Offset S.n k)} (ae : E =ᵐ[μ] (Ω : Set (Offset S.n k))) :
    (H.dealAt C.area y x).color H.bank (reverse H.P.l Ω) ψ χ =
      H.κ * ∫ g in E, L g ∂μ := by
  rw [s.toTwinkle.color_inside y x lit (s.lit x clear maker), ← reverse_inside]
  apply s.exchange y x clear maker lit fee fee' reader
  · rw [reverse_inside]
    exact yes.mono (inside_le _)
  · exact ae.trans (inside_ae Ω)

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
