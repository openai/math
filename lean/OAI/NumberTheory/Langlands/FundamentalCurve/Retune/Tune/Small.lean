module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Tune.Forms

/-! Smallness transfer. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

namespace Tune
variable [Points k] [Points l] {e : Retag k l} {neg : Bool}
  (t : Tune e neg) {R S : CommAlgCat.{0} k}
  [HaveOmega k] [HaveOmega l]
  (d : Deco (e.al R)) {d' : Deco (e.al S)} {f : R ⟶ S}
open Deco

private def Cheap {d : Deco R} (b : Budget R) (N : ℕ) (r : ℝ) (x : d.O)
    (f : R ⟶ S) : Prop :=
  ∃ y, b.Tiny f N y r ∧ (d.hom_push f).omap x = Expr.realize y

private lemma cheap {b c} (p : t.Prices b c) (f : R ⟶ S) (N r x) :
    Cheap b N r x f ↔ Cheap c N r (t.forms d x) (e.via f) := by
  refine (slide (d := d)
    (fun _ h => ∃ y, b.Tiny f N y r ∧ h.omap x = Expr.realize y)).trans ?_
  unfold Cheap
  refine ex_of (t.expr _).surjective fun y => and_congr (p.tiny ..) ?_
  rw [← (t.forms _).injective.eq_iff, t.forms_natural, t.forms_realize]

omit [HaveOmega k] in
private lemma record {d : Deco R} (b : Budget R) (N r) (x : d.O) :
    (∃ p : Page d b N r, ∀ i, d.ores (p.x i) x = Expr.realize (p.e i)) ↔
      Cover N (fun u => Cheap b N r x (toAway R u)) :=
  page_iff (fun u y => d.ores u x = Expr.realize y)

lemma tiny (x) :
    (e.deco d).Tiny x ↔ d.Tiny (fun n => t.forms d (x n)) := by
  unfold Deco.Tiny
  refine t.prices_bi.rel_exists fun b c p => and_congr (p.valid d)
    (exists_congr fun N => exists_congr fun _ => and_congr .rfl (forall_congr' fun _ => ?_))
  rw [record,record]
  exact cover_iff fun u => (t.cheap d p (toAway R u) ..).trans
    (away_iff e (fun _ => Cheap c _ _ _) _).symm

lemma small (x) :
    (e.deco d).Small x ↔ d.Small (fun n => t.forms d (x n)) := by
  unfold Deco.Small
  refine through fun _ d' _ h => ?_
  change (e.deco d').Tiny (fun n => h.omap (x n)) ↔ _
  rw [t.tiny]
  simp only [t.forms_natural]
  rfl

end Tune

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
