module

public import OAI.NumberTheory.ShaFiniteness.Tape.Charts
import OAI.NumberTheory.ShaFiniteness.Tape.VerticalBars
import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Lift

/-!
# Vertical tower patch

Maps from sections to the vertical tower are given by reading place projections
of all low digits. Vertical operators on the tower are lifted from the
actions on finite bars.
-/

namespace OAI.NumberTheory.ShaFiniteness
namespace Tower

variable {H : Stage} {M : H.Motion} (T : Tower M) {a : ℝ}

lemma eq_of_see {x y} (hx : x ∈ T.suf a) (hy : y ∈ T.suf a)
    (e : ∀ b, T.see a b ⟨x,hx⟩ = T.see a b ⟨y,hy⟩) : x = y :=
  T.frame.ext_of_mem hx hy e

lemma liftToSuf (X : H.Obj) (f : ∀ b, X ⟶ₒ T.bar a b)
    (compat : ∀ {b d} (h : d ≤ b) (x), T.trim le_rfl h (f b x) = f d x) :
    ∃ p : X →+ T.suf a, ∀ b x, T.see a b (p x) = f b x := by
  have lift (x) : ∃ y, ∀ b, T.see a b y = f b x :=
    T.frame.reconstruct (fun b => f b x) (fun h => compat h x)
  choose p hp using lift
  have e {x y} (h : ∀ b, T.see a b x = T.see a b y) : x = y :=
    Subtype.ext (T.eq_of_see x.property y.property h)
  refine ⟨⟨⟨p, e (fun b => ?_)⟩, fun _ _ => e (fun b => ?_)⟩, fun b x => hp x b⟩
  all_goals simp [hp]

end Tower

namespace Square
variable {D : Script} (S : Square D)

/-- Place towers with digit projection and operator actions. -/
public theorem exists_charts : ∃ P : S.Patch, Nonempty P.Charts := by
  choose put see using fun (v : AllVPlace D.K) (w) =>
    (S.vtower v).liftToSuf _ (fun d => S.vread v d w) (fun h => S.trim_vread v h w)
  have lift (v) (f : D.R) : ∃ g : (S.vtower v).Hom (S.vtower v),
      f.Good D.n → g.Sends 0 0 ∧
      ∀ {w w'}, w + f.cost D.n ≤ w' → ∀ x,
        (put v w' (S.send f w w' x)).val = g (put v w x).val := by
    by_cases hf : f.Good D.n
    · obtain ⟨g,hg,he⟩ := (S.vtower v).liftHom _ (S.vbarOp v f)
        (fun s => S.vbarOp_shift v hf s)
      refine ⟨g, fun _ => ⟨hg 0, fun {w w'} h x => ?_⟩⟩
      apply (S.vtower v).eq_of_see (put v w' _).property (hg 0 (put v w x).property)
      intro d
      change (S.vtower v).see 0 d (put v w' _) = _
      rw [see, ← he 0 d (put v w x), see, S.vbarOp_read v hf d h]
    · exact ⟨0, fun h => (hf h).elim⟩
  choose op hop using lift
  let P : S.Patch := ⟨S.vtower, fun v w =>
    ((S.vtower v).suf 0).subtype.comp (put v w)⟩
  refine ⟨P, ⟨{
    put_mem v w x := (put v w x).property
    proj v d := S.vread v d d
    surj := S.surj_vread
    ker := S.ker_vread
    see v d w x := (see v w d x).trans (S.vread_low v d w x).symm
    roll v {s} hs {w w'} h x := ?_
    op := op
    sends v _ hf := (hop v _ hf).1
    action v _ hf := (hop v _ hf).2
  }⟩⟩
  change (put v w' (S.send _ _ _ x)).val = (S.vtower v).roll s (put v w x).val
  have ha : 0 ≤ 0+s := by linarith
  apply (S.vtower v).eq_of_see (put v w' _).property
    ((S.vtower v).anti ha ((S.vtower v).roll_mem s (put v w x).property))
  intro d
  have hb : d ≤ d+s := by linarith
  change (S.vtower v).see 0 d (put v w' _) = _
  rw [← (S.vtower v).bars_shift_see s ha hb (put v w x), see, see, S.shift_vread v hs d h]

end Square
end OAI.NumberTheory.ShaFiniteness
