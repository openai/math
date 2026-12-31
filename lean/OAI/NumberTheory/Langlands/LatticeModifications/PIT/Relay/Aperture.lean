module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Optic
public import OAI.NumberTheory.Langlands.Ac.CuffPair.Abelian
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Relaying a shorter paid aperture
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


open scoped Ac

namespace Relay

/- Inspired by `Relay.Optic`, but with low cut moving to a different depth.
Our quotient window comparison will give not an iso but a cuff.
The high rooms should match; narrow low room is the pull of wide low along
a slit, and also the push of high along a period. -/

variable {I : Type} {U : UFrame I} {p q : I → Film} [Serre.Available.{0}]
  {X X' : (haze U p).world} {Y Y' : (haze U q).world}
  {x x' : (amber U p).C} {y y' : (amber U q).C}

variable (R : Relay U p U q)

abbrev ray := R.step (amberPath p) (amberPath q)
abbrev align := R.comp (amberPath p) (amberPath q)

/-- Two-end comparison on both subquotients. -/
structure Aperture (s : Sq X (light U p x)) (t : Sq Y (light U q y))
    (π : Mor Y (R.af X)) : Prop where
  epic : π.Epic
  hi : π.pull (R.af.sub s.hi) = t.hi
  le : t.lo ≤ π.pull (R.af.sub s.lo)
  
namespace Aperture
variable {R} {s : Sq X (light U p x)} {t : Sq Y (light U q y)}
    {π : Mor Y (R.af X)}

lemma opens (h : R.Aperture s t π) :
    ∃ f : Mor y (R.ray x), t.Square (R.exact.sq s) π
      ((light U q).map f ≫ₐ (R.align x).hom) := by
  have k : t.Carries (R.exact.sq s) π := by
    constructor
    · rw [R.exact.sq_lo, Mor.push_le_iff]
      exact h.le
    · rw [R.exact.sq_hi, Mor.push_le_iff, h.hi]
  obtain ⟨f,hf⟩ := (light_sat _ _).full (k.map ≫ₐ (R.align x).inv)
  refine ⟨f, ?_⟩
  rw [(R.align x).seq_hom_eq_iff.mpr hf]
  exact k.square

def down (h : R.Aperture s t π) := h.opens.choose

lemma square (h : R.Aperture s t π) :
    t.Square (R.exact.sq s) π ((light U q).map h.down ≫ₐ (R.align x).hom) :=
  h.opens.choose_spec

variable {s' : Sq X' (light U p x')} {t' : Sq Y' (light U q y')}
    {π' : Mor Y' (R.af X')}

lemma natural (h : R.Aperture s t π) (h' : R.Aperture s' t' π')
    {f : Mor X X'} {g : Mor Y Y'} {u : Mor x x'} {v : Mor y y'}
    (e : π ≫ₐ R.af.map f = g ≫ₐ π')
    (a : s.Square s' f ((light U p).map u))
    (b : t.Square t' g ((light U q).map v)) :
    h.down ≫ₐ R.ray.map u = v ≫ₐ h'.down := by
  have c := h.square.seq (R.exact.square a)
  rw [e] at c
  apply (light_sat _ _).faithful
  rw [AF.map_seq, AF.map_seq, ← (R.align x').hom_monic.cancel,
    Mor.seq_assoc, show _ = _ from R.comp_natural _ _ u, ← Mor.seq_assoc]
  rw [c.unique (b.seq h'.square), Mor.seq_assoc]

lemma cuffs (h : R.Aperture s t π)
    {a b : Mor y y} {f g : Mor Y Y}
    (A : t.Square t f ((light U q).map a)) (B : t.Square t g ((light U q).map b))
    (up : f.push t.hi = π.pull (R.af.sub s.lo))
    (low : g.pull t.lo = π.pull (R.af.sub s.lo))
    (comm : g ≫ₐ f = f ≫ₐ g) :
    Ac.CuffPair a h.down b := by
  have m : π.pull (R.af.sub s.lo) ≤ t.hi := (π.pull_mono (R.af.sub_mono s.lo_le_hi)).trans h.hi.le
  have ar : t.pull ((light U q).map a).range = π.pull (R.af.sub s.lo) := by
    rw [← Mor.push_top, A.pull_push, Sq.pull_top, up, sup_eq_left.mpr h.le]
  have hF := (light_sat U q).faithful
  have hab : ExactA a b := by
    apply hF.of_map_exact
    rw [ExactA.iff_range]
    apply t.pull_injective
    rw [ar, ← Mor.pull_bot, B.pull_pull, Sq.pull_bot, low, inf_eq_left.mpr m]
  refine ⟨hab, (len_faithful _).exact_of_rk_add ?_ ((add_comm _ _).trans ((len _).rk_add hab)),
    hF.of_map_exact ?_, hF.of_map_epic ?_⟩
  · suffices b ≫ₐ a = a ≫ₐ b by rw [this, hab.seq_eq_zero]
    apply hF
    rw [AF.map_seq,AF.map_seq]
    exact (comm ▸ B.seq A : t.Square t (f ≫ₐ g) _).unique (A.seq B)
  · rw [ExactA.iff_range]
    apply t.pull_injective
    rw [ar, ← (R.align x).hom_monic.ker_seq, ← Mor.pull_bot, h.square.pull_pull, Sq.pull_bot,
      R.exact.sq_lo, inf_eq_left.mpr m]
  · have := (h.square.epic (by rw [← h.hi, h.epic.push_pull,R.exact.sq_hi])).seq (R.align x).inv_epic
    simpa only [Mor.seq_assoc,IsoA.hom_inv,Mor.seq_aid] using this

end Aperture
end Relay

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
