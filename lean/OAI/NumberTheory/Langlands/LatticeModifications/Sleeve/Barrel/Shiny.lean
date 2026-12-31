module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Barrel
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Wash.Clamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Stop
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteOps

/-!
# Through the booth
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Tag Cuisine
variable {I : Type} {M : Machine I} [Serre.Available.{0}]
    {s : PIT.Station I} {v : Viewer M} {Z : Type} [GeneralizedBooleanAlgebra Z]

open Peak Rees Wall LongBridge

namespace Barrel.Shiny

variable {wide : Lamps M}
variable {w : Wash s.U wide v.lamp} {D : Barrel s wide Z}
    {p : Plan s v Z} {i : ℕ} {z : Z}
    (h : D.Shiny w p i z)
    {L : YawPair D.x D.y} {d : Bool → ℚ} {earn : Bool → Qty → ℚ → ℝ}

private lemma neutral_v {a b : Batch M.N} {g : (plank s.U v.lamp).ok (glow v.lamp a)}
    {k : (plank s.U v.lamp).ok (glow v.lamp b)}
    {P Q : Vault wide} {r : Sleeve.Ready s.U P a} {r' : Sleeve.Ready s.U Q b} {u u'}
    (m : w.Mirror g P r u) (m' : w.Mirror k Q r' u')
    {f : Tape M a b} (pay : P.Earns Q s.U f) :
    P.map Q s.U f ≫ₐ u' = u ≫ₐ w.F.map (mealMap s.U v.lamp f) := by
  apply (light_sat s.U (films wide)).faithful
  rw [AF.map_seq, AF.map_seq]
  apply ((square r r' pay).seq m').unique
  erw [← w.natural g k]
  exact Sq.Square.seq m (Sq.square_refl _)

include h

lemma works (sat : w.F.SaturatedEmbedding) :
    (D.pitch w p i z L d earn).Works (D.stamp w p i z L d earn) where
  scale := w.down.scales _ _
  sat := sat
  disjoint := h.disjoint
  wide := h.pos
  joint lo := by
    obtain ⟨_,v⟩ := h.valid
    exact fun q => v.joint ⟨D.h,h.pos,le_rfl⟩ ⟨_,lo⟩ q
  paid lo ko f t := by
    obtain ⟨_,v⟩ := h.valid
    exact (v.natural ⟨D.h,h.pos,le_rfl⟩ t (a := ⟨_,lo⟩) (d := ⟨_,ko⟩) ⟨_,f⟩).symm
  switch _ _ _ _ e :=
    fun oa ob oc ow i j r s => diamond (h.ready oa) (h.ready ob) (h.ready oc) (h.ready ow)
      i j r s (.of_forall fun t => congrArg (fun k : Tape _ _ _ => k.val t)
        ((Tape.seq_id e).trans (Tape.id_seq e).symm))
  pinned t := t.2.1
  neutral t t' f := by
    obtain ⟨pay,matchup⟩ := h.neutral rfl rfl rfl rfl t.1 t'.1 f
    obtain ⟨_,_,m⟩ := t.2.2
    obtain ⟨_,_,m'⟩ := t'.2.2
    exact ⟨pay,matchup,neutral_v m m' pay⟩

lemma admits {a x u ε}
    (stop : Stop (D.B z) D.duo D.P D.h (d a) a (L.ray a) x u (earn a x))
    (q : Quiet (d a) u (earn a x) ε)
    (xi : |earn a x u - p.xi a x u z| ≤ ε)
    (wrap : ∀ {A m E c}, Slot s A m x E c → 0 ≤ c ∧ ∃ g S',
      w.Wraps g (fun r => D.vault ((L.seat a x r).bracket (.word A E))) u (d a)
        S' (fun r => p.epic a x r (.word A E)) (ε*c)) :
    (D.pitch w p i z L d earn).Admits (D.stamp w p i z L d earn) a x u ε where
  balanced := stop.balanced
  fits := stop.fits
  quiet := q
  agrees := xi
  worn {A m E c} slot := by
    obtain ⟨cn,g,_,k⟩ := wrap slot
    have slot' : Slot D.arena.wharf.st A m x E c := by
      obtain ⟨_,_,nn,e⟩ := h.pad
      rw [e]
      exact slot.repad nn _
    have rod := stop.rod slot'
    refine ⟨cn,rod,?_,?_⟩
    · have o := rod.opened (u := 0) ⟨le_rfl,add_nonneg stop.nn
        (mul_nonneg (by decide) stop.reserve.le)⟩
      obtain ⟨_,_,t,v,mirror,paid⟩ := h.shines stop.balanced slot o
      exact ⟨⟨t,v⟩,o,paid,_,_,mirror⟩
    · intro t ok
      obtain ⟨_,_,m⟩ := ok.2.2
      obtain ⟨squeezed,cheap⟩ := k.clamp stop.nn stop.reserve
        (fun _ r => h.ready (rod.opened r)) (fun _ _ r n b => (rod.down r n b).base) m
      exact ⟨squeezed,cheap⟩
