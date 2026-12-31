module

public import OAI.NumberTheory.Langlands.AG.FlatCycles
public import OAI.NumberTheory.Langlands.AG.ConstructibleAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SageBell
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Panorama
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossWind
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossLaws
import OAI.NumberTheory.Langlands.AG.Thrust
import OAI.NumberTheory.Langlands.AG.Op.Wind.RelativeWind

/-! # Recovering the bare exchange from specialization -/

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot

open Langlands

open Langlands.AG Space

section

private lemma cover {k : Type} [CommRing k]
    {P X Y Z : Space k} {u : P ⟶ X} {v : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback u v f g) (h : ZarSurj f) : ZarSurj v := by
  intro A y
  refine (h (g.app y)).mono ?_
  rintro B φ ⟨x, e⟩
  rw [← g.naturality] at e
  obtain ⟨z, _, r⟩ := sq.exists_app _ _ e
  exact ⟨z, r⟩

variable {R : Roster} {u a b : List (Step R.n R.E)}

private lemma src (c : ∀ A, chain R.p R.k u A) : ZarSurj (chain.src R.p R.k u) := by
  intro A x
  refine (isoJet.ends_zarSurj (l := ⊤) ((c A).src, x)).mono ?_
  rintro B φ ⟨j, e⟩
  have h : (isoJet.src ..).app j = ((chain ..).map φ (c A)).src :=
    congrArg Prod.fst e
  refine ⟨isoJet.transport _ _ (isoJet.canTransport h le_top), ?_⟩
  exact (isoJet.transport_src_of (isoJet.canTransport h le_top) h).trans (congrArg Prod.snd e)

private lemma tgt (c : ∀ A, chain R.p R.k u A) : ZarSurj (chain.tgt R.p R.k u) := by
  rw [← chain.rev_src]
  exact (ZarEquiv.of_iso _).surj.comp (src fun A => (chain.rev ..).app (c A))

private lemma mid (c : ∀ A, chain R.p R.k (a ++ (u ++ b)) A) :
    ZarSurj (chain.mid R.p R.k a u b) := by
  apply ZarSurj.comp
  · exact cover (chain.isPullback ..) (tgt fun A => (chain.left ..).app (c A))
  · exact cover (chain.isPullback ..).flip
      (src fun A => (chain.right ..).app ((chain.right ..).app (c A)))

variable {S : Shape R} {r : S.Rattle}

private lemma onto (z : r.Hot) {m l : ℕ} (k : S.Fits m l) :
    ZarSurj (returnLeg.path z.outWord m (latSpace.F R.p R.k R.n 1 R.σ) (𝟙 _) ≫
      chain.mid R.p R.k z.a.pre [z.a.x, z.a.y] z.a.post) := by
  refine ZarSurj.comp ?_ (mid fun A => ((z.study k).app (fun _ => ((fun _ => 1), 1))).path)
  rw [← returnLeg.drop_fst]
  exact (cover (returnLeg.isPullback_drop ..) isoJet.ends_zarSurj).comp
    (cover (pb.isPullback ..).flip (ZarEquiv.of_iso _).surj)

end

/-- The specialization push (via `Panorama`) even characterizes the bare
binary correspondence. -/
public theorem bare_print {R : Roster} {S : Shape R} {r : S.Rattle}
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [MarkerOrientation R.p R.k R.n R.E]
    [Crossing R.p R.k R.n R.E] [CorrMatrix R.p R.k R.n R.E]
    [FlatCyclesAPI R.k] [ChowModelAPI R.k] [ChowPointAPI R.k]
    [FiberDimAPI] [ChartDimAPI R.k]
    [CrossWind R.p R.k R.n R.E] [PairProper R.p R.k R.n R.E]
    [ChainOrientationLaws R.p R.k R.n R.E] [CrossingLaws R.p R.k R.n R.E]
    {z : r.Hot} {m l : ℕ} [NeZero l] {k : S.Fits m l} {y : CH (r.basin k)}
    [Good (S.atlas l)]
    (h : z.Panorama k y) (c : Corr R.p R.k [z.a.x, z.a.y] [z.a.y, z.a.x]) :
    c = Corr.bare .. ↔ c.HasDegree 0 ∧
      c.act ((pb.isPullback (z.pane m) (z.study k)).paste_horiz (uGear.core_isPullback ..))
        ((S.atlasOp l).eval (ptClass _)) = push (z.focus k) y := by
  have hd := Corr.bare_degree (p := R.p) (k := R.k) z.a.rx z.a.ry
  rw [← Op.base_act c (uGear.core_isPullback ..) (pb.isPullback ..)]
  constructor
  · rintro rfl
    exact ⟨hd, h.paint.matches_⟩
  · rintro ⟨hc, hp⟩
    have p : z.Print k y (c.base (uGear.core_isPullback ..)) :=
      ⟨h.paint.proper, hc.base _, hp⟩
    have s := chain.orient_strong R.p R.k [z.a.x, z.a.y]
    have rep := (pair.fst_proper R.p R.k [z.a.x, z.a.y] [z.a.y, z.a.x]).rep
    exact Thrust.ext R.p hc hd s rep
      ((CrossWind.wind z.a.rx z.a.ry).relBound R.p (rep.comp s.rep))
      (onto z k) (uGear.core_isPullback ..) (h.solve.unique p h.paint)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

/-- Neutral padding by two trailing dummies allows using `bare_print` even
to read a stand-alone binary cycle via specialization in raw frames. -/
public abbrev CyclicBell.pad {G : Ground} (x y : Step G.n G.E) (hx : x.rank = 1)
    (hy : y.rank = 1) : CyclicBell G where
  a := ⟨[], [y.rev, x.rev], x, y, hx, hy⟩
  neutral := by intro a _; simp [Step.chargeSum]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
