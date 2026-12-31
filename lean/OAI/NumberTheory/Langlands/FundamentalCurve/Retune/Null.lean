module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Expr
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Obscure
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Away

/-! Null equivalence. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

lemma slide {e : Retag k l} {R S : CommAlgCat.{0} k} {d : Deco (e.al R)}
    {f : R ⟶ S} (M : ∀ d', (e.deco d).Hom d' f → Prop) :
    M _ ((e.deco d).hom_push f) ↔ M _ (e.deco_hom.mpr (d.hom_push (e.via f))) := by
  suffices ∀ a b, a = b → ∀ h₁ h₂, M a h₁ ↔ M b h₂ from this _ _ (e.deco_push ..) _ _
  rintro _ _ rfl; exact fun _ _ => .rfl

namespace Tune
variable [Points k] [Points l] {e : Retag k l} {neg : Bool}
  (t : Tune e neg) {R S : CommAlgCat.{0} k}
open Relator

def Align (P : Preds k) (Q : Preds l) :=
  ∀ R d x, P R (e.deco d) x ↔ Q _ d (t.expr d x)

lemma bi_align : BiTotal t.Align := by
  let M {R} (d : Deco (e.al R)) (p : Expr (e.deco d) → Prop) (q : Expr d → Prop) :=
    ∀ x, p x ↔ q (t.expr d x)
  let N R (p : (d : Deco R) → Expr d → Prop) (q : (d : Deco (e.al R)) → Expr d → Prop) :=
    ∀ d, M d (p _) (q d)
  exact bi_pi e.al_bijective (Y := fun S => (d : Deco S) → Expr d → Prop) (R := N) fun S =>
    bi_pi' e.deco_bijective (X := fun d : Deco S => Expr d → Prop) (R := M) fun d =>
      bi_pi (t.expr d).bijective (Y := fun _ => Prop) (R := fun _ => Iff) fun _ => bi_iff

namespace Align
variable {t} {P : Preds k} {Q : Preds l}
  (h : t.Align P Q) {b : Budget R} {c : Budget (e.al R)}
include h

private def Near (P : Preds k) (b : Budget R) (N : ℕ) (r : ℝ) {d : Deco R} (x : Expr d)
    (f : R ⟶ S) : Prop :=
  ∃ y, b.Tiny f N y r ∧ P _ _ (Expr.map (d.hom_push f) x - y)

variable (d : Deco (e.al R))

private lemma near (p : t.Prices b c) (f : R ⟶ S) (N r x) :
    Near P b N r x f ↔ Near Q c N r (t.expr d x) (e.via f) := by
  refine (slide (d := d) (fun _ g => ∃ y, b.Tiny f N y r ∧ P _ _ (Expr.map g x - y))).trans ?_
  unfold Near
  refine ex_of (t.expr _).surjective fun y => and_congr (p.tiny ..) ?_
  rw [h,map_sub,t.expr_map]

lemma blurry (x) : Blurry P x ↔ Blurry Q (t.expr d x) := by
  unfold Blurry
  refine t.prices_bi.rel_exists fun b c p =>
    and_congr (p.valid d) (exists_congr fun N => forall_congr' fun n => cover_iff fun u => ?_)
  exact (h.near d p (toAway R u) ..).trans
    (away_iff e (fun _ => Near Q c N _ _) _).symm

private lemma mapped (x) (f : R ⟶ S) :
    P _ _ (Expr.map ((e.deco d).hom_push f) x) ↔
    Q _ _ (Expr.map (d.hom_push (e.via f)) (t.expr d x)) := by
  refine (slide (d := d) (f := f) (fun _ g => P _ _ (Expr.map g x))).trans ?_
  rw [h,t.expr_map]

lemma rules : Rules P (e.deco d) ↔ Rules Q d := by
  have z := (t.expr d).surjective
  unfold Rules
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
  · rw [h,map_zero]
  · refine all_of z fun x => all_of z fun y => imp_congr (h ..) (imp_congr (h ..) ?_)
    rw [h,map_add]
  · refine forall_congr' fun a => all_of z fun x => imp_congr (h ..) ?_
    rw [h,map_smul]
  · exact all_of z fun x => all_of e.al_bijective.2 fun _ => all_of e.via_bijective.2 fun f =>
      imp_congr .rfl (imp_congr (h.mapped d x f) (h ..))
  · exact all_of z fun x => imp_congr (h.blurry d x) (h ..)

end Align

lemma expr_null (d : Deco (e.al R)) (x) :
    Null _ x ↔ Null d (t.expr d x) := by
  rw [null_iff,null_iff]
  exact t.bi_align.rel_forall fun _ _ h => imp_congr
    (all_of e.al_bijective.2 fun _ => all'_of e.deco_surjective fun _ => h.rules _)
    (h ..)

end Tune

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
