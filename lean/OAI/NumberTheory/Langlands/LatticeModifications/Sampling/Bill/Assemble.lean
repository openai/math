module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cell
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Whir
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Proper.Port
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Ticket
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # Registry from terminal lamps -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill

open AG Space Wall _root_.CategoryTheory MeasureTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChartChow R.k]
  {σ : Type} {Y : Deck O σ} {s : Y.special.gd.Pixel}
  {D : Setting R} {r : Reading D O} {d : ℕ} {H : Hasse s d}

variable [ChartDimAPI R.k] [S.BedAPI] [S.WhirAPI]

public lemma terminal_whir (hy : Charted Y.special.space)
    (h : H.Proper (S.overhead O.level)) :
    S.Whir ((H.step d).inc ≫ Y.special.base) :=
  (S.whirLaw _).cart ((H.step d).space_charted hy) h.dim_last
    (((H.step d).cart_map hy (special_airy hy)).trans Y.special.equivariant_base.actor_cart)

variable (h : H.Proper (S.overhead O.level)) (rb : (H.step d).Ribbon)

variable [WeightAtlasAPI R] [S.OrbitLaw]

private lemma one (r : Reading D O) (hy : Charted Y.special.space) (l : Lights h)
    (i : rb.I) :
    ∃ (p : PlaqueRoot D.plaques) (b : ℚ) (a : Lantern H),
      point a.root.pt ⊥ ∈ (rb.piece i).set ∧ IsTicket r p a.root ∧
      (b : ℝ) = a.credit ∧ 0 ≤ b ∧
      ∀ z, Y.Wet s z → Award r (h.harvest z) (rb.le i) p b := by
  have c := Cell.piece hy h.dim_last rb i
  obtain ⟨x,hx⟩ := c.root
  obtain ⟨p,hp⟩ := exists_ticket r x
  obtain ⟨u,eu⟩ := c.root_lift x hx
  obtain ⟨U,f,hf,surj⟩ := c.charted.atlas
  obtain ⟨v,rfl⟩ := hf.charted.exists_ratPt_lift c.charted (y := u) (f := f) (surj _)
  let g := f ≫ rb.base i
  have hg : PQPChart g :=
    ⟨hf.domain, ChartedAPI.etale_comp hf.etale (rb.open_base hy i).etale⟩
  have e : (H.step d).inc.app (g.app v) = x.pt := eu
  obtain ⟨a,ea,-,ha⟩ := l x _ e
  let b : ℚ := a.relay.cost / (a.relay.q : ℚ)^d
  have eb : (b : ℝ) = a.credit := by simp [Lantern.credit,b]
  refine ⟨p,b,a,ea.symm ▸ hx,ea.symm ▸ hp,eb,by unfold b; positivity,?_⟩
  intro z hz
  refine ⟨x,U,f,v,hp,hf,eu,?_⟩
  have ew : ((H.step d).inc ≫ Y.special.base).app (g.app v) =
      x.badge.low O.level := by rw [comp_app,e,x.low]
  have eq := eb.trans (ha z hz)
  rw [(S.whirLaw _).chart (terminal_whir hy h) hg, ew] at eq
  exact Rat.cast_injective (α := ℝ) eq.symm

public lemma registry [S.CrossingLaw] [Cup.API R.k] [ECyAPI R.k]
    (r : Reading D O) (hy : Charted Y.special.space) (hs : Y.Selects s) (l : Lights h) :
    Nonempty (Registry H r) := by
  obtain ⟨rb⟩ := ribbon hy h.dim_last
  choose p b a loc ticket fee nn win using one h rb r hy l
  refine ⟨{
    proper := h
    ribbon := rb
    ticket := p
    mult := b
    lamp := a
    nonneg := nn
    awarded := win
    budget := fun t =>
      taxes_formula h hy (special_airy hy) (special_stage hy hs.proper) h.line_port rb p b win t
    issue := ticket
    fee := fee
    meets := ?_
  }⟩
  intro x hx
  obtain ⟨i,hi,-⟩ := rb.cover _ hx
  exact ⟨i, (Cell.piece hy h.dim_last rb i).dest _ _ (loc i) hi⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill
