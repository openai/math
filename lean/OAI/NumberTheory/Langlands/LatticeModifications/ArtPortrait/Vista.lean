module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Pan
public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Tone

import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.AG.PerfectionClosed
import OAI.NumberTheory.Langlands.AG.ClosedReduced
import OAI.NumberTheory.Langlands.AG.SpaceResidue

/-! Widening the radius hypothesis. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open AG Space _root_.CategoryTheory

open Wall Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
variable {Y : Special O} {A B : R.Alg}

private lemma together {k : Type} [Field k] [IsAlgClosed k]
    [AmpleAPI] [ChartedAPI k] (n : ℕ) [Fact n.Prime] [CharP k n] [PerfectRing k n]
    {X : Space k} (g : Glue) (h : House X) {y : PrismHue X} (r : RealCoeff.Rational y)
    (cover : ∀ x : X.Pt, ∃ u : Subsp X, ClosedImm u.ι ∧ x ∈ Set.range (ptMap u.ι) ∧
      Bright (tint u.ι y)) :
    Bright y := by
  refine bright_components g n h r (fun Z H ↦ ?_)
  have := h.qcSep
  have := pt_quasiSober X
  have c := isClosed_of_mem_irreducibleComponents Z H
  obtain ⟨z,hz⟩ := QuasiSober.sober H.1 c
  obtain ⟨u,i,m,b⟩ := cover z
  have sub : Set.range (ptMap (X.red Z).ι) ⊆ Set.range (ptMap u.ι) := by
    rw [range_red,← hz.def]
    exact closure_minimal (Set.singleton_subset_iff.mpr m) i.pt.isClosed_range
  obtain ⟨f,e⟩ := i.exists_lift (reduced_red _) _ sub
  have cf : ClosedImm f := ClosedImm.of_comp (by rw [e]; exact (h.charted n).red_closed c)
    i.affine.separated
  rw [← e, ← tint_comp]
  exact b.pull cf

private lemma geometric {X : Space R.k} {motive : X.Pt → Prop} (x : X.Pt)
    (h : ∀ (K : Type) [Field K] [Algebra R.k K] [IsAlgClosed K]
      [PerfectRing (CommAlgCat.of R.k K) R.p] (z : X (CommAlgCat.of R.k K)),
      motive (point z ⊥)) :
    motive x := by
  refine Pt.inductionField x fun K _ _ z ↦ ?_
  let L := AlgebraicClosure K
  let φ : CommAlgCat.of R.k K ⟶ CommAlgCat.of R.k L :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom R.k K L)
  have : CharP L R.p := charP_of_injective_algebraMap (algebraMap R.k L).injective _
  have : PerfectRing (CommAlgCat.of R.k L) R.p := inferInstanceAs (PerfectRing L R.p)
  have t := h L (X.map φ z)
  rwa [point_map, show primeMap φ ⊥ = (⊥ : PrimeSpectrum K) from Subsingleton.elim ..] at t

lemma Tight.move [PerfectRing A R.p] [PerfectRing B R.p] {c : Border R}
    {b : Wall.Badge S A} (t : Tight c b) (φ : A ⟶ B) : Tight c (b.map φ) := by
  intro i v
  have w := (t i v).map (latSpace.shrinkHom_map φ)
  erw [← (c.center i).naturality] at w
  rw [Wall.Badge.map_pole]
  exact w

lemma Tight.reflect [PerfectRing A R.p] [PerfectRing B R.p] {c : Border R}
    {b : Wall.Badge S A} (φ : A ⟶ B) [IsIso φ] (t : Tight c (b.map φ)) :
    Tight c b := by
  have h := t.move (inv φ)
  rwa [← Wall.Badge.map_comp,IsIso.hom_inv_id,Wall.Badge.map_id] at h

open Scene

private lemma find_piece {p : Scene Y D} {x : EPicR p.s.gd}
    (h : Presents p.r p.s x p.d) (x₀ : p.Plate.Pt) :
    ∃ j : R.JAll, ∃ a : Border R,
      TightSunny (p.pivot j a.size) a x ∧
      ∀ u, Front p u j a → x₀ ∈ Set.range (ptMap u.ι) := by
  obtain ⟨_,w,rfl⟩ := (publish_zarSurj p.piece.gd).joint.pt x₀
  induction w using geometric with
  | h K z =>
    rw [ptMap_point]
    have mem := (p.mem z).map (core.proj R.p _)
    obtain ⟨j,a,t,ts⟩ := h K _ mem.event mem.selected
    change Tight a (j • (p.raw z).badge.map (core.proj R.p _)) at t
    rw [← Wall.Badge.map_smul] at t
    refine ⟨j,a,ts,fun u f ↦ ⟨point ⟨_,(f.mem z).mpr (Tight.reflect _ t)⟩ ⊥,?_⟩⟩
    erw [ptMap_point]
    rfl

variable [ChartedAPI R.k] [AmpleAPI]

private lemma spread (d : Descent) (g : Glue) (l : Lighting Y D)
    (p : Scene Y D) {x : EPicR p.s.gd} (r : RealCoeff.Rational x)
    (h : Presents p.r p.s x p.d) : Sunny p x := by
  obtain ⟨y,m⟩ := (l.display p).picR.2 (EPicR.pull (p.r.sliceMap p.s p.a p.d) x)
  change Matches p x y at m
  refine m.sunny (together R.p g (l.display p).proper (m.rational (l.display p) r) ?_)
  intro x₀
  obtain ⟨j,a,⟨t,ht,z,mz,b⟩,inc⟩ := find_piece (p := p) h x₀
  let q := p.pivot j a.size
  have := (l.display q).proper.qcSep
  have := (l.display q).perfect
  obtain ⟨u,f⟩ := l.vertices p j a
  refine ⟨u,f.closed,inc u f,?_⟩
  obtain ⟨v,e⟩ := Realizable.pair ⟨t,ht.realizes⟩ (l.endpoint q j⁻¹ p.a)
  obtain ⟨i,w⟩ := pan_tint d l f e m mz
  rw [w]
  refine Bright.pull ?_ (ClosedImm.of_isIso _)
  have le := e.le ht.realizes (publish_zarSurj _) (fun _ ↦ And.left)
  let k := t.lift v.ι fun x ↦ le x.2
  have c : ClosedImm k := ClosedImm.of_comp e.closed (g := t.ι) ht.closed.affine.separated
  change Bright (tint (k ≫ t.ι) _)
  rw [← tint_comp]
  exact b.pull c

lemma vista [MarkCover R.p R.k R.n R.E] (d : Descent) (g : Glue) (l : Lighting Y D) :
    Marquee Y D where
  wide := wide S
  tight := l.trim
  components p _ _ r _ hu _ m test :=
    ⟨_,hu,_,m,bright_components g R.p hu.proper ((m.rational (l.display p) r).map _) test⟩
  all rx h _ := spread d g l _ rx h
  ample rx dense := by
    obtain ⟨a,w⟩ := (wide S).exists
    exact l.ample w.eclipse (dense.mono fun _ h ↦ spread d g l _ rx h)

end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
