module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Dial
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Single
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.SaddleLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Enlarges.Ribbon

/-! # A unison dial also plays across enlargements -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open _root_.CategoryTheory DG Emission Supply PIT

open Cache Cache.Freight Cache.Gear Filter Probe

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}

variable {A B : x.Layouts} {p : x.Buttons} {t : ℕ → ℕ}

namespace CommonDial

variable (a : CommonDial x U A B F m d s)

abbrev enlarged (h : x.Enlarges U A B p t F m) :
    Solo (stretch h.toGrowth F m) a.left a.right :=
  straight_yoke (stretch h.toGrowth F m) a.right.log

theorem backed (h : x.Enlarges U A B p t F m) :
    Backed (a.enlarged h) a.beat := by
  rintro ⟨v,hv⟩ ⟨w,k⟩ i hi
  cases hi
  exact Licensed.ok (z := a.enlarged h) ⟨v,hv⟩ _
    ((Germs.rep_id (x := a.left.rate v)).mono fun _ h _ _ => h)

theorem plays [SaddleLaw] [MintLaw] [PricingAPI] [ScannerLaw] [PrismLaw]
    (h : x.Enlarges U A B p t F m)
    (e : Sunny s) (hx : Powered (x.resize A) U F m) (hy : Powered (x.resize B) U F m)
    (w : LengthComplete (Stand.coeff (x.resize A) U m).C) :
    Music (x.enlarge U A B .direct F m) (fun _ _ _ => True) a.beat :=
  let l := SaddleLaw.stretch_linked h
  solo _ e hx hy (AF.scales_id _) (AF.scales_id _) l.reach w
    (a.enlarged h) l.carries.some (fun _ => trivial) (a.backed h)

end CommonDial

theorem commonDial [Forge.DialLaw]
    (h : x.Enlarges U A B p t F m)
    {L : Daylot σ} (g : L.Ok F t) :
    Nonempty (CommonDial x U A B F m L.degree (L.stencil F)) := by
  obtain ⟨z,i,j⟩ := h.ribbon g
  exact ⟨⟨⟨z,i⟩,j⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
