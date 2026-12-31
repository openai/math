module

public import OAI.NumberTheory.Langlands.SlotsSetup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Ambient
public import OAI.NumberTheory.Langlands.FundamentalCurve.Glue
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.CommonPort
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PortArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Drop
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Slot quotient arrows glued over admissible ports
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] (l : t.Label G) (s : Sample P G)

theorem QProj.size {A B : R.Bundle} {p : Mor A.obj B.obj} {X : A.Cut}
    (hp : QProj p (A.sat X)) (hx : A.Rational X) :
    B.rank = A.rank - rk X ∧ B.deg = A.coDeg X := by
  obtain ⟨i,_⟩ := hp.iso (QProj.proj _)
  constructor
  · have k := A.rank_fiber (A.sat X)
    rw [hx.fiber_sat] at k
    change rk X = _ at k
    rw [B.rank_eq_rk, R.rk_iso i, A.rank_eq_rk, k, eq_sub_iff_add_eq']
    exact (R.rk_exact (A.sat X).short).symm
  · rw [Bundle.coDeg,hx.d_eq,EReal.toReal_coe, Bundle.deg, R.deg_iso i, R.deg_quot]
    rfl

variable {l s} {w u : ℝ} {a b f : Profile G} {I J K : Port L}

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.SlotOK.up (h : l.SlotOK u f) (le : u ≤ w) : l.SlotOK w f :=
  ⟨h.toFirm,h.fits.imp_left (fun e => e.trans_le le)⟩

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.SlotOK.port (h : l.SlotOK w f) :
    ∃ I : Port L, I.Broad w f := by
  rcases h.fits with g|⟨B,g⟩
  · exact ⟨.tape,g⟩
  · exact ⟨.slot B,g⟩


theorem port_res (ht : t.Valid) (hi : I.Valid w) (le : J ≤ I) (le' : K ≤ J) :
    I.res J t w ≫ₐ J.res K t w = I.res K t w := by
  cases I
  · exact Port.ev_res ht hi le'
  cases J
  · exact (Port.tape_not_le _ le).elim
  cases K
  · exact (Port.tape_not_le _ le').elim
  exact ht.res_res _ le le'

variable (l) in
/-- Family of compatible quotients for all widths and profiles. -/
structure PortQuots where
  b : ℝ → Profile G → R.Bundle
  pi (w : ℝ) (f : Profile G) (I : Port L) : Mor (I.S t w).obj (b w f).obj
  proj {w : ℝ} {f : Profile G} {I : Port L} : l.SlotOK w f → I.Broad w f → QProj (pi w f I) ((I.S t w).sat (I.F l w f))
  agree {w : ℝ} {f : Profile G} {I J : Port L} : l.SlotOK w f → I.Broad w f → J.Broad w f → J ≤ I →
    I.res J t w ≫ₐ pi w f J = pi w f I

theorem portQuots (ht : t.Valid) (h : SlotLaws l) : Nonempty (PortQuots l) := by
  have ex (w f) (hf : l.SlotOK w f) :
      ∃ B : R.Bundle, ∃ pi : ∀ I : Port L, Mor (I.S t w).obj B.obj,
        (∀ I : Port L, I.Broad w f → QProj (pi I) ((I.S t w).sat (I.F l w f))) ∧
        (∀ I J : Port L, I.Broad w f → J.Broad w f → J ≤ I →
          I.res J t w ≫ₐ pi J = pi I) := by
    by_cases hn : f = 0
    · subst f
      refine ⟨0, fun _ => 0, fun I hi => ⟨Mor.epic_of_cancel ?_,?_⟩, fun _ _ _ _ _ => Mor.seq_zero _ _⟩
      · intro _ x y _
        exact ((IsZeroA.zero _).eq_from x).trans ((IsZeroA.zero _).eq_from y).symm
      · rw [h.zero hi.fits.valid,Bundle.sat_top,Mor.ker_zero]
    obtain ⟨o,ho⟩ := hf.port
    obtain ⟨p,hp,ha⟩ := glueQProj (fun I : Port L => (I.S t w).sat (I.F l w f))
      (fun I J => I.res J t w) (fun I => I.Broad w f)
      (fun hi _ _ => port_res ht hi.fits.valid)
      (by
        intro I J hi hj le
        refine ⟨?_, h.res_range hf.toFirm hi le hj⟩
        rw [← (h.rational hj.fits.valid hf.regular).sat_pull]
        exact congrArg (I.S t w).sat (h.res hi.fits le hj.fits).pull) (commonPort hn) ho
    exact ⟨@Bundle.of R _ ((o.S t w).bundle_sat_quot _),p,fun _ => hp,fun _ _ => ha⟩
  let : Nonempty R.Bundle := ⟨0⟩
  choose! B p hp ha using ex
  exact ⟨B,p,fun hf => hp _ _ hf _,fun hf => ha _ _ hf _ _⟩

namespace PortQuots

variable (Q : PortQuots l) (ht : t.Valid) (h : SlotLaws l) {p : Nat.Primes}

include h in
theorem size (hf : l.SlotOK w f) (hi : I.Broad w f) :
    (Q.b w f).rank = t.mult * f.mass ∧ (Q.b w f).deg = (I.S t w).coDeg (I.F l w f) := by
  have r := (Q.proj hf hi).size (h.rational hi.fits.valid hf.regular)
  rwa [h.rank hi.fits, sub_sub_cancel] at r

include h in
theorem isZero (hf : l.SlotOK w 0) : IsZeroA (Q.b w 0).obj := by
  obtain ⟨I,hi⟩ := hf.port
  apply R.rk_eq_zero_bundle.mp
  rw [← Bundle.rank_eq_rk, (Q.size h hf hi).1]
  simp

/-- Arrow data. -/
structure Arrows (Q : PortQuots l) where
  res (w : _) (f g : _) : Mor (Q.b w f).obj (Q.b w g).obj
  eval (w : _) (f : _) : Mor (t.T w).obj (Q.b w f).obj
  rad (p : Nat.Primes) (u w : ℝ) (f : _) : Mor (Q.b u f).obj (Q.b w f).obj
  pi_res {w : _} {f g : _} {I : Port L} :
    l.SlotOK w f → l.SlotOK w g → g ≤ f → I.Broad w f →
    Q.pi w f I ≫ₐ res w f g = Q.pi w g I
  ev_pi {w : _} {f : _} {I : Port L} :
    l.SlotOK w f → 0 ≤ w → I.Broad w f →
    I.ev t w ≫ₐ Q.pi w f I = eval w f
  pi_rad {p : _} {u w : ℝ} {f : _} {I : Port L} :
    p ∈ t.uses → l.SlotOK u f → u ≤ w → I.Broad u f →
    Q.pi u f I ≫ₐ rad p u w f = I.rad t p u w ≫ₐ Q.pi w f I

include h in
private theorem fromPort (hf : l.SlotOK w f) {Z : R.C}
    (r : ∀ I : Port L, Mor (I.S t w).obj Z)
    (ker : ∀ I : Port L, I.Broad w f → (Q.pi w f I).ker ≤ (r I).ker)
    (agr : ∀ {I J : Port L}, I.Broad w f → J.Broad w f → J ≤ I →
      I.res J t w ≫ₐ r J = r I) :
    ∃ g, ∀ I : Port L, I.Broad w f → Q.pi w f I ≫ₐ g = r I := by
  refine unify_ports _ (fun I g => Q.pi w f I ≫ₐ g = r I) hf.port ?_ ?_ ?_
  · intro I J hi hj
    by_cases n : f = 0
    · subst f; exact .inr fun x y => by rw [(Q.isZero h hf).eq_from x,(Q.isZero h hf).eq_from y]
    · exact .inl (commonPort n hi hj)
  · intro I hi
    have e := (Q.proj hf hi).epic
    obtain ⟨g,hg⟩ := e.exists_desc _ (ker I hi)
    exact ⟨g,hg,fun y hy => e.cancel.mp (hy.trans hg.symm)⟩
  · intro I J g hi hj le hg
    rw [← Q.agree hf hi hj le, Mor.seq_assoc,hg, agr hi hj le]

include h in
theorem rad_pi_ker (hp : p ∈ t.uses) (hf : l.SlotOK u f) (le : u ≤ w) (hi : I.Broad u f) :
    (I.rad t p u w ≫ₐ Q.pi w f I).ker = (Q.pi u f I).ker := by
  rw [Mor.ker_seq,(Q.proj (hf.up le) (hi.up le)).ker,(Q.proj hf hi).ker,
    ← (h.rational (hi.up le).fits.valid hf.regular).sat_pull]
  exact congrArg (I.S t u).sat (h.rad hi.fits hp le).pull

include h ht in
theorem arrows : Nonempty Q.Arrows := by
  have ev (w f) (hf : l.SlotOK w f) (hw : 0 ≤ w) :
      ∃ e, ∀ I : Port L, I.Broad w f → I.ev t w ≫ₐ Q.pi w f I = e := by
    refine unify_ports _ (fun (I : Port L) e => I.ev t w ≫ₐ Q.pi w f I = e)
      hf.port ?_ (fun _ _ => ⟨_,rfl,fun _ => Eq.symm⟩) ?_
    · intro I J hi hj
      by_cases n : f = 0
      · subst f; exact .inr fun x y => by rw [(Q.isZero h hf).eq_to x,(Q.isZero h hf).eq_to y]
      · exact .inl (commonPort n hi hj)
    · rintro I J _ hi hj le rfl
      rw [← Q.agree hf hi hj le, ← Mor.seq_assoc, Port.ev_res ht hw le]
  have res (w f g) (hf : l.SlotOK w f) (hg : l.SlotOK w g) (le : g ≤ f) :
      ∃ r, ∀ I : Port L, I.Broad w f → Q.pi w f I ≫ₐ r = Q.pi w g I := by
    refine Q.fromPort h hf _ ?_ (fun hi hj => Q.agree hg (hi.mono le) (hj.mono le))
    intro I hi
    rw [(Q.proj hf hi).ker,(Q.proj hg (hi.mono le)).ker]
    exact ((h.rational hi.fits.valid hf.regular).sat_le_sat
      (h.rational hi.fits.valid hg.regular)).mpr (h.anti hi.fits.valid le)
  have rad (p u w f) (hp : p ∈ t.uses) (hf : l.SlotOK u f) (le : u ≤ w) :
      ∃ r, ∀ I : Port L, I.Broad u f →
        Q.pi u f I ≫ₐ r = I.rad t p u w ≫ₐ Q.pi w f I := by
    refine Q.fromPort h hf _ (fun _ hi => (Q.rad_pi_ker h hp hf le hi).ge) ?_
    intro I J hi hj lt
    rw [← Mor.seq_assoc, ← Port.rad_res ht hi.fits.valid hp lt le, Mor.seq_assoc,
      Q.agree (hf.up le) (hi.up le) (hj.up le) lt]
  choose! e he using ev
  choose! r hr using res
  choose! d hd using rad
  exact ⟨r,e,d,fun a b c => hr _ _ _ a b c _,fun a b => he _ _ a b _,
    fun a b c => hd _ _ _ _ a b c _⟩

end PortQuots
end OAI.NumberTheory.Langlands.FundamentalCurve
