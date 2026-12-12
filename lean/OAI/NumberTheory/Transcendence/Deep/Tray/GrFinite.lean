module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Locality
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Noetherian.Defs

/-!
# Finiteness (specification) and bounds of associated graded

We formulate finiteness with trivial log structure on the input, over
a noetherian discrete tray.
-/

public section
namespace OAI.NumberTheory.Transcendence.Tray

universe b u v

namespace U

/-- Cohomology of each associated graded is finite. -/
class GrFinite : Prop where
  finite {B : Tray.{b}} {P : PLRing.{u,v}} [IsNoetherianRing B.res.A]
    (L : ℕ∞) (f : B.res.Hom P) (hd : B.At 1) (h : f.ring.FiniteType)
    (ht : ∀ m, IsUnit (P.α m))
    (i : ℕ) (n : ℤ) :
    letI := scalarGr L f i
    Module.Finite P.A (((B.U L f).gr i).H n)

end U

namespace Frame

lemma gr_isGE (T : Frame) (i : ℕ) : (T.gr i).IsGE 0 := by
  intro n hn
  have := (T.cut i.succ).isGE_zero (T.cut i.succ).nonneg n hn
  unfold gr
  infer_instance

lemma gr_isLE (T : Frame) (i : ℕ) : (T.gr i).IsLE i := by
  intro n hn
  have := (T.cut_level i.succ).cx_zero le_rfl (by omega : (i.succ : ℤ) ≤ n)
  unfold gr
  infer_instance

lemma At.gr_zero {T : Frame} {L : ℕ∞} (ha : T.At L)
    {i : ℕ} (hi : L ≤ i) (n : ℤ) : Subsingleton ((T.gr i).E n) := by
  have := ha.fil_zero hi n
  exact (T.toGr_surjective i n).subsingleton

end Frame
end OAI.NumberTheory.Transcendence.Tray
