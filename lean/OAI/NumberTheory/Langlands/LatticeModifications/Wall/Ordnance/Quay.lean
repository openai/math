module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Manifesto
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Width

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance

open Lab Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ τ : Type} [Finite σ] [Finite τ]
    {b : A.ChartBook σ} {d : A.ChartBook τ}
    {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}

/-- A width change, via arrows. -/
def Freight.widen (b : A.ChartBook σ) (d : A.ChartBook τ)
    (f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)) : Freight b d (.plain A f) where
  ships {X Y _ _} i := ∃ a : X.Arrow Y, a.transplant.fee = i.map.fee

lemma ChartBook.Scaffold.push (h : b.Scaffold)
    {X} (x : b.shelf.Active X) :
    ∀ᶠ Y : A.Rig in atTop, ∀ y (a : X.Arrow Y),
      ∃ i : Freighter (d := b) (Y := Y) (.refl ..) x y,
        (Freight.localRoute b).ships i ∧ i.map.fee = a.transplant.fee := by
  filter_upwards [h.runs x] with Y g y a
  obtain ⟨i,s,e⟩ := g y a
  refine ⟨i,⟨s, fun _ => .mk ?_⟩,e⟩
  rintro Z _ ⟨z,rfl⟩
  exact ⟨a.trans z, by erw [e,Rig.Arrow.transplant_trans]; rfl⟩

namespace Edition.Into

variable [PlateauAPI R] {E : A.Edition τ} {D : Dial S σ}
    (b : A.Body) (v : D.Valid)
    (w : (A.chamber D).Into E f)


lemma carries (sb : (A.alcove D).Scaffold) {u} (h : u ∈ (A.alcove D).stable) :
    (Freight.widen _ _ f).Carries u (w.enlarge b v u) := by
  induction u using Germ.inductionOn with | _ s =>
  change (Freight.localRoute _).Carries _ _ at h
  change (Freight.widen (A.alcove D) E.chart f).Carries s (s ∘ w.trim b v)
  apply Freight.Settles.carries
  filter_upwards [h.settles] with X g
  let x := chamber_active b v X
  filter_upwards [g,sb.push x] with Y g l x' y j hj M
  obtain ⟨a,e⟩ := hj
  obtain ⟨i,hi,k⟩ := l (chamber_active b v Y) a
  let z : Freighter (Chord.plain A f) (chamber_active b v Y) y := w.atLeg b v y
  have r : j = z.after i := by
    apply Quote.Leg.same
    change j.map.fee = z.map.fee.comp i.map.fee
    erw [←e,k,w.atLeg_fee]
    rfl
  erw [r, Quote.Leg.meter_after]
  exact g i hi (z.meter _)

lemma enlarge_rfl
    (w : (A.chamber D).Into (A.chamber D) LinearMap.id)
    (u : (A.alcove D).Prices) :
    w.enlarge b v u = u := by
  induction u using Germ.inductionOn with | _ s =>
  suffices s ∘ w.trim b v = s from congrArg (fun t : (A.alcove D).Spot → ℂ => (t : (A.alcove D).Prices)) this
  funext ⟨X,x,M⟩
  change s ⟨X,x,(w.atLeg b v x).meter M⟩ = _
  have e : (w.atLeg b v x).map = Counter.Map.id _ :=
    Counter.Map.ext (w.atLeg b v x).base (w.atLeg_fee ..)

  have aux (i : Freighter (Chord.refl ..) x x) (h : i.map = .id _) :
      i.meter M = M := by
    have eh : i.hom = .id _ := by
      rcases i with ⟨_,_⟩
      cases h
      exact Counter.Map.deskHom_id ((A.chamber D).chart.quote X x).healthy
    apply Meter.ext_eval
    intro t
    change M.eval (i.hom.script t) = M.eval t
    rw [eh, Desk.Hom.script_id]
  exact congrArg (fun m => s ⟨X,x,m⟩) (aux _ e)

/-- The manifestation of a close comparison on any two-stage pricing leg. -/
lemma bridge {T : Shape R} {B : Ordnance T} {ρ : Type} [Finite ρ]
    {b₀ : B.ChartBook ρ} {g : Chord B ρ A τ}
    {u : b₀.Prices} {r : E.chart.Prices}
    {p : Freight b₀ E.chart g} (h : p.Carries u r)
    {v₀ : (A.alcove D).Prices} {m}
    (close : E.chart.Close m r (w.enlarge b v v₀)) :
    p.Bridge f m u v₀ := by
  induction r using Germ.inductionOn with | _ k =>
  rintro s t rfl rfl
  change E.chart.Close m k (t ∘ w.trim b v) at close
  filter_upwards [h.settles] with X s
  filter_upwards [s,close.rig] with Y s h x y z i hi j e
  let a : Freighter (Chord.plain A f) y z := w.atLeg b v z
  have : j = a := Quote.Leg.same (e.trans (w.atLeg_fee b v z).symm)
  subst j
  refine Eq.mpr (congrArg (· ∈ _) ?_) (h z)
  funext M
  exact congrArg (· - _) (s i hi M).symm

end Edition.Into

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
