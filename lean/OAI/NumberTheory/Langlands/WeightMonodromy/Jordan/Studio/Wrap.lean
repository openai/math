module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio.Listen
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio.Pair
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio.Local
public import OAI.NumberTheory.Langlands.WeightMonodromy.JordanEdge
public import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Coinvariants conclusion from Service and Downloads
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio

set_option autoImplicit false

open _root_.Filter _root_.NumberField

variable {F : Type} [Field F] [NumberField F]
  {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar p') (AbsGal F)}
  {ι : AlgClosure ℚ →+* QpBar p} {ι' : AlgClosure ℚ →+* QpBar p'}
  {D : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}
  {v : FinPlace F}

variable [LocalWDData] [PeriodRings] [LocalWDTheory] [LocalWDCoinvAPI]
    {perm : Permit}

theorem listen (down : Downloads perm) (serve : Service perm)
    (hx : X.TraceOK) (sx : X.Simple) (hy : Y.TraceOK) (sy : Y.Simple)
    (hd : X.dim = Y.dim) (hb : X.IntegralBound ι D β)
    (ht : X.SameTrace ι Y ι')
    (hv : v.p.val ≠ p) (hv' : v.p.val ≠ p') (w : LocalWeil v.Comp) :
    Listen ι ι' ((X.wd v).coinv.ρ w) ((Y.wd v).coinv.ρ w) (speed w β) (Wide w) := by
  intro x
  obtain ⟨E,j,j',y,e,e',ne,γ,⟨T⟩,⟨U⟩,C,c,sa⟩ := pair hx sx hy sy hb ht hv hv' x
  obtain ⟨da,H₁,pa⟩ := tiny_presents hx.isContinuous sx.dim_pos hv w
  obtain ⟨db,H₂,pb⟩ := tiny_presents hy.isContinuous sy.dim_pos hv' w
  obtain ⟨H,normal,le₁,le₂⟩ := smaller H₁ H₂
  exact ⟨E,j,j',y,e,e',broadcast down serve T U sx.dim_pos hd hb.nonneg c sa ne normal
    (pa H le₁) da (pb H le₂) db⟩

theorem coinvar (down : Downloads perm) (serve : Service perm) : Coinvar where
  match_jordan hx sx hy sy hd hb ht _ hv hv' w :=
    (listen down serve hx sx hy sy hd hb ht hv hv' w).same

theorem edgeJordan (down : Downloads perm) (serve : Service perm) : EdgeJordan where
  edge {p} _ {X} {ι} {D} {β} hx sx hb v hv w hw x hr := by
    have ht : X.SameTrace ι X ι := by
      obtain ⟨_,_,h⟩ := hb.bound
      filter_upwards [h] with u hu
      obtain ⟨t,_,ht,_⟩ := hu
      exact ⟨t,ht,ht⟩
    have wide : Wide w :=
      ⟨⟨ClosureHom.id ℚ, fun g ↦ ⟨g, by simp⟩⟩,hw⟩
    exact (listen down serve hx sx hx sx rfl hb ht hv hv w).sharp wide x hr

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Studio
