/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.PeakAdd

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Curve.Bundle

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

open scoped HX.Sizes

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
variable [C.Compact]
variable {X Y : C.Obj} {X' Y' : HPrime → H.Obj} (a : W.Bundle X X') (b : W.Bundle Y Y')

/-- Strict pressure margin against length change. -/
def Crest (F : X.Flag) (c w r : G.R) (U : X.Sub) : Prop :=
  ∀ V, a.pressure F c w V + r*(V.dim-U.dim)^2 ≤ a.pressure F c w U

theorem crest (F : X.Flag) (c v : G.R) {r : G.R} (hr : 0 ≤ r) :
    ∃ w, |w-v| ≤ 2*r*X.dim ∧ ∃ U, a.Crest F c w r U := by
  have : Legal X' := a.legal_hot
  obtain ⟨x,_,h⟩ := (stocked_sub (fun _ : fixed Unit => X)).max
    (fun _ U => a.pressure F c v U + r*U.dim^2) (by unfold pressure; rich)
  refine ⟨v - 2*r*(x (std ())).dim, by cash, x (std ()), fun V => ?_⟩
  unfold pressure at *
  cash only [h (std ()) V]

namespace Crest

variable {a} {F : X.Flag} {c w r : G.R} {U : X.Sub}
variable (h : a.Crest F c w r U)
include h

theorem high (hr : 0 ≤ r) : a.pressure F c w U = a.peak F c w := by
  obtain ⟨V,v⟩ := a.peak_attain F c w
  cash only [v,h V,hr,a.pressure_le F c w U]

theorem support (hr : 0 ≤ r) (v : G.R) :
    a.peak F c (w-2*r*v) ≤ a.peak F c w + r*v^2 + 2*r*v*U.dim := by
  obtain ⟨Z,z⟩ := a.peak_attain F c (w-2*r*v)
  cash only [h.high hr,h Z,z,a.pressure_shift F c w (w-2*r*v) Z,
    show 0 ≤ r*(Z.dim-U.dim-v)^2 by positivity]

theorem land {D : Y.Flag} (hr : 0 < r)
    (rm : (r⁻¹) ≼ₐ[G.res g.v] 1)
    {V} (v : b.pressure D c w V = b.peak D c w)
    {f} (duct : b.Duct a g D F c w f) :
    (f.image V).leak U =ₐ[G.res g.v] (0 : G.R) := by
  rw [Obj.Sub.leak_eq]
  change (f.pass V U).dim - U.dim =ₐ[_] _
  trop only [hr,rm,v,duct V U,h (f.pass V U),b.pressure_le D c w (f.stop V U)]

theorem land' {b : W.Bundle Y Y'} {D : Y.Flag} (gg : g ≤ G) (hr : 0 < r) (rm : g.Mod (r⁻¹).val)
    {V} (v : b.pressure D c w V = b.peak D c w)
    {f} (duct : b.Duct a g D F c w f) :
    g.Tiny ((f.image V).leak U).val := by
  rtrop only [h.land _ hr (by rtrop) v duct,gg]

theorem proportion {D : Y.Flag}
    (hr : 0 < r) (rm : (r⁻¹) ≼ₐ[G.res g.v] 1) {k : G.R} (k0 : 0 ≤ k)
    (comp : ∀ u, a.peak F c u =ₐ[G.res g.v] k*b.peak D c u)
    {V} (v : b.pressure D c w V = b.peak D c w) :
    k*V.dim =ₐ[G.res g.v] U.dim := by
  let x := k*V.dim - U.dim
  have i : k*b.peak D c w + 2*r*x*(k*V.dim) ≤ k*b.peak D c (w-2*r*x) := by
    cash -zeta only [v,b.pressure_shift D c w (w-2*r*x) V,
      b.pressure_le D c (w-2*r*x) V,k0]
  rw [show 2*r*x*(k*V.dim) = r*x^2 + r*x^2 + 2*r*x*U.dim by unfold x; ring] at i
  have j : r*x^2 ≤ₐ[G.res g.v] (0 : G.R) := by
    trop only [i,h.support hr.le x,comp w,comp (w-2*r*x)]
  unfold x at j
  trop only [j,hr,rm]

end Crest
end OAI.NumberTheory.RankCircuits.Square.Curve.Bundle
