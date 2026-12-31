module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Marina
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Awning
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mantle.Feeder
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.Valid.Vendor
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Pre

/-! Raw kits through passive portfolios. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle
open scoped Ac Space

set_option autoImplicit false

open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C} {X : C} {s : Sheet S X}


variable [Measured N] [Measured C] [TensorMeasured C]
variable (L : S.Laws)
include L

omit [Space N] [Space C] in
private lemma Sheet.Valid.free (hs : s.Valid) {c z} {r : ℝ}
    (h : s.Quote (fun _ => r) c z) : Print.Ideal s c z :=
  ⟨h.reg,r,Quote.flat_rank hs h,Quote.flat_price hs L h⟩

variable [SpaceTensor C] [Wired S]

omit L [Measured N] [Abel N] in
private lemma Sheet.Valid.scalars (hs : s.Valid) (i a) :
    hs.exit i ≫ₐ Space.scalar X a =
    (s.stripe i).map (Space.scalar (s.r.p i) a) ≫ₐ hs.exit i := by
  rw [s.linear,Space.nat]

variable {d Λ : Type} [Fintype d]
variable [Phases] [Division] [TorsionData]

namespace Sheet.Valid

private lemma folio (hs : s.Valid) {f : ∀ i, Marker.Frames d (s.r.p i)}
    (hf : ∀ i, (Bundle.basic (f i)).Valid) :
    Folio.Valid ⟨_,_,hs.press,f⟩ (Print.Ideal s) where
  marker := hf
  foil := Hull.semble_foil s.stripe hs.exit _ _ hs.bipro_iso
    (fun i => (s.stripe_scales L i).exact) (fun i a => (hs.scalars i a).symm)
  budget _ u m hu := hs.free L (r:=m) (hs.quote L u (fun i => hu i (len N)))

end Sheet.Valid


variable [UnaryLaws] [PhaseLaws] [TorsionLaws] [Random.API] [DecidableEq d]
variable [AerialLaw] [AwningLaw] [LengthComplete N] [LengthComplete C]

lemma Kit.launch {n : ℤ} [NeZero n] {T : Λ → Matrix d d ℤ}
    (k : Kit s n T) : ∃ c, k.Emits c := by
  obtain ⟨R,hr,h⟩ := AerialLaw.descend (a:=k.a.room) k.iso n
  choose b w hb gw hc using k.gust.pick k.iso hr
  choose f hf ef using fun i => (hb i).frames (gw i)
  have v := k.a.valid
  let g : Folio N d X := ⟨_,_,v.press,f⟩
  have cam {J : Type} [Fintype J] (q : Hull.Query d J) (hg : q.Good 0) :
      let K := ((R q.p).tape q.degree q.u).sample (Col.copies J X) q.pt
      g.scanner J q = K ∧ Print.Ideal s (Col.num J) K := by
    have pos : 0 < q.degree := by simpa [Hull.Query.actual,deg] using hg.pos
    have lt : q.degree < Fintype.card J := by simpa [Hull.Query.actual,deg] using hg.lt
    obtain ⟨e,m⟩ := v.sample L (fun i => hc i q.p q.degree q.u) q.pt
      (p:=fun _ => q.degree)
      (fun i => (((hb i).see (gw i) pos q.u hg.inj lt.le (fun _ => lt)).rk _).trans
        (((hb i).air _).mass pos _))
      (by rw [(h.air _).mass pos,← Finset.mul_sum,v.sum_sector])
    exact ⟨by simpa only [g,Folio.scanner,Hull.combine,ef _ q hg], v.free L m⟩
  refine ⟨⟨R,k.wind,k.slide⟩, ⟨h,k.gust.glide hr,fun l => (k.spin l).glide hr⟩,
    ⟨⟨g,v.folio L hf,fun q hg => (cam q hg).1⟩,fun q hg => (cam q hg).2,
     fun a => v.free L (v.graph L _ (fun i => v.scalars i a)), ?_⟩,
    hr,rfl,rfl⟩
  intro l x y
  choose u _ eu using k.spin l
  exact v.free L (v.graph L (fun i => u i x y) (fun i => eu i x y))

omit L in
theorem marina : Marina where launch L k := k.launch L

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
