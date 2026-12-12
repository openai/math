module

public import OAI.NumberTheory.Transcendence.Exponential.RR.FArch
public import OAI.NumberTheory.Transcendence.Exponential.RR.FShift
public import OAI.NumberTheory.Transcendence.Exponential.RR.FSelected
import OAI.NumberTheory.Transcendence.Exponential.RR.FModel

/-!
# Selected open-line construction with supplement
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.F

open Curves MatrixApprox Arith Matrix KaehlerDifferential
open Real (exp log)
open scoped Kronecker

open Filter

variable {k : Type} [Field k] [NumberField k] [Algebra k qbar]
  {l : Line k} {a b : Point k l.R} {α : Type} [Fintype α] {ω : α → Ω[l.R⁄k]}

lemma Family.supplement [CurveTopo] [CurveConn] [Cover.DiskKit]
    {Y : FinEt k l.R}
    {D I : Type} [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I]
    {M : α → Matrix I I k}
    {B h P ε u : ℝ} {c L r : ℕ}
    {ea : D ≃ Sheet Y a} {eb : D ≃ Sheet Y b}
    {w : K.Packet (cover Y) (a l.t) (b l.t) B}
    {H : Gate (D × I) L qbar} {gb : Tests b}
    (gal : GaloisCover Y a)
    (hε : 0 < ε) (safe : Secure (a l.t - b l.t) ε) (he : 2/ε ≤ h)
    (e : Regime k α B h P) (t : Allowed D M r u) (hu : u ≤ h)
    (fields : FieldBounds (split Y {a,b}) (R D r ^ c))
    (family : Family (T := Tower.line Y) ω gb ea eb w t.stops P ε c H) :
    Supplement ω gb M ea eb P u r c H := by
  refine ⟨fields, ?_⟩
  intro Q hQ ι _ hi f g d hd hf hg m
  obtain ⟨H',size,finite,infty⟩ := family Q hQ d (packetModel m f g)
    (packetModel_light m e (base_mem Y _) hu hd hi hf hg)
  refine ⟨H',size,?_,?_⟩
  · intro p _ hp v disk s hm x _ _ inverse carries
    apply finite s.toRingHom x _ (packetModel_rep m s x inverse)
    have delta : s.toRingHom (algebraMap k qbar
        ((Cover.unit l).z a - (Cover.unit l).z b)) = v (a l.t - b l.t) :=
      s.commutes _
    rw [delta]
    exact disk.shift gal hp hm hε safe he e (t.mono hu) w _ carries
  · intro σ s x hx _ _ inverse W J _ _ _ _ C τ hC hτ pass
    rw [attach_eq, attach_eq] at pass
    exact infty σ s x hx _ (packetModel_rep m s x inverse) C hC τ hτ pass

theorem Selected.assemblyStep [CurveTopo] [CurveConn] [Cover.DiskKit]
    (smart : ArchSmart) : Selected := by
  obtain ⟨s,go⟩ := smart
  intro k _ _ _ l a α _ ω σ γ
  refine ⟨fun Y _ _ _ _ _ _ _ _ d e v L =>
    recipeGate (T := Tower.line Y) ω d e v γ L s, ?_⟩
  intro b ga gb
  obtain ⟨ε,hε,safe⟩ := secure (a l.t - b l.t)
  obtain ⟨c,δ,hδ,start⟩ := go k l (.unit l) (line_geoConn l) a b α ω σ γ ga gb ε (2/ε) hε
  refine ⟨c,δ,hδ,?_⟩
  filter_upwards [start] with P hp Y gal D I _ _ _ _ _ M r t ea v L hL
  obtain ⟨concl,fields,B,h,w,e,hu,he,f⟩ := hp (.line Y) gal D I M r t ea v L hL
  exact ⟨concl, fun eb => Family.supplement gal hε safe he e t hu fields (f eb)⟩

theorem Plus.assemblyStep (sel : Selected) : Plus := by
  intro k _ _ _ l a b α _ ω σ γ ga gb
  obtain ⟨g,gs⟩ := sel k l a α ω σ γ
  obtain ⟨c,δ,hδ,h⟩ := gs b ga gb
  refine ⟨c,δ,hδ,?_⟩
  filter_upwards [h] with P hp Y gal D I _ _ _ _ _ M r t ea v L hL
  exact ⟨_,hp Y gal D I M r t ea v L hL⟩

theorem Claim.assemblyStep : General → Plus → Certificate → Claim := Claim.mk

theorem StrongClaim.assemblyStep : Claim → Selected → StrongClaim := StrongClaim.mk

end OAI.NumberTheory.Transcendence.Exponential.RR.F
