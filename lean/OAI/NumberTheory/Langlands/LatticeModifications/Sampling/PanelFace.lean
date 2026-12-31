module

public import OAI.NumberTheory.Langlands.AG.Smooth
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Twin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Firm.Gravity
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.WireAdjust
import OAI.NumberTheory.Langlands.AG.ChartedClosedPts

/-! # Faces through selected points -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type} {Y : Deck O σ}
    {s : Y.special.gd.Pixel} {d : ℕ} {H : Hasse s d}

section
variable {k : Type} [Field k] {X : Space k}

def pin {A : CommAlgCat.{0} k} (x : A ⟶ baseAlg k) : PrimeSpectrum A := primeMap x ⊥

lemma pin_max {A : CommAlgCat.{0} k} (x : A ⟶ baseAlg k) : IsMax (pin x) := by
  exact PrimeSpectrum.isMax_iff.mpr
    (RingHom.ker_isMaximal_of_surjective x.hom (fun t => ⟨_,x.hom.commutes t⟩))

def Pane.away [ChartedAPI k] (p : Pane X) (a : p.A) : Pane X where
  A := AwayAlg a
  x := X.map (toAway a) p.x
  chart := by
    rw [ofPoint_map]
    exact ⟨p.chart.domain.openImm (openImm_toAway _),
      ChartedAPI.etale_comp (openImm_toAway _).etale p.chart.etale⟩

variable [ChartDimAPI k]

lemma Pane.noeth (p : Pane X) : TopologicalSpace.NoetherianSpace (PrimeSpectrum p.A) := by
  have := p.chart.charted.noetherian
  exact (ptSpec p.A).symm.isInducing.noetherianSpace

lemma Pane.height (p : Pane X) (hx : Charted X) (q) : Order.coheight q = dimCl (point p.x q) := by
  obtain ⟨q,rfl⟩ := (ptSpec p.A).surjective q
  rw [←dimCl_spec,←ptMap_ofPoint,p.chart.charted.dimCl_etale hx p.chart.etale]

end

namespace Face
variable [ChartDimAPI R.k]

def away (p : Face H) (a : p.A) : Face H where
  toPane := p.toPane.away a
  wire := p.wire.map (toAway a)

lemma closed_step (v : Y.Firm d) (j : ℕ) :
    ClosedImm ((H.step j).inc ≫ Y.spIncl) :=
  ((H.step j).closed_inc v.sp).comp v.closed

lemma exists_face_from (H : Hasse s d) (v : Y.Firm d) (y : Y.space R.home)
    (p : Pane Y.space) (f : p.A ⟶ R.home) (e : Y.space.map f p.x = y) :
    ∃ (b : Face H) (z : b.A ⟶ R.home) (u : p.A ⟶ b.A),
      u ≫ z = f ∧ Y.space.map u p.x = b.x ∧ b.point z = y := by
  obtain ⟨a,h,J⟩ := H.jig_local ((s.closed_inc v.sp).comp v.closed) p.x (pin f)
  obtain ⟨z,hz⟩ := exists_liftAway a f (isUnit_iff_ne_zero.mpr h)
  obtain ⟨J⟩ := J (toAway a) (isUnit_toAway a)
  choose g hg using fun i => J.exists_right i (closed_step v _)
  exact ⟨⟨p.away a,J,g,hg⟩, z,_,hz,rfl,(Y.space.map_comp _ _ _).symm.trans (hz.symm ▸ e)⟩

lemma exists_face (H : Hasse s d) (v : Y.Firm d) (y : Y.space R.home) :
    ∃ (p : Face H) (z : p.A ⟶ R.home), p.point z = y := by
  obtain ⟨p,h⟩ := Pane.exists_pane v.charted (ratPt y)
  rw [Pane.range,←range_ptMap_ofPoint] at h
  obtain ⟨f,e⟩ := p.chart.charted.exists_ratPt_lift v.charted h
  obtain ⟨_,_,_,_,_,e⟩ := exists_face_from H v y p f e
  exact ⟨_,_,e⟩

end Face
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
