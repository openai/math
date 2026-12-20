module
public import OAI.NumberTheory.RankCircuits.Marker.Cross

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Sync

open Arena NSA Growth
/-- Pair of moves presenting relative score x. -/
def Passage (k : ℕˢ) (s t : Move) (x : ScoreVec) : Prop :=
  ScoreOK k scoreBudget x ∧
  ∃ u v : HGL Marker ℝ,
    Turn u ∧ FixedOff (pool k) u ∧ Turn v ∧ FixedOff (pool k) v ∧
    Realizes (s⁻¹*t) (wide (u * dil x * v))

variable {k : ℕˢ} {s t : Move} {x : ScoreVec}

theorem passage_dil (h : ScoreOK k scoreBudget x)
    (r : Realizes (s⁻¹*t) (wide (dil x))) : Passage k s t x :=
  ⟨h,1,1,turn_one,fixedOff_one _,turn_one,fixedOff_one _, by simpa using r⟩

theorem Passage.reverse (p : Passage k s t x) : Passage k t s (-x) := by
  obtain ⟨ok,u,v,a,b,c,d,e⟩ := p
  exact ⟨ok.neg,v⁻¹,u⁻¹,c.inv,d.inv,a.inv,b.inv, by
    simpa only [← wide_inv,dil_neg,mul_inv_rev,inv_inv,mul_assoc] using e.inv⟩

theorem passage_strike (h : ScoreOK k scoreBudget x) : Passage k 1 (strike x) x :=
  passage_dil h (by simpa using strike_realizes h)

theorem realizes_follow_turn {u : HGL Marker ℝ} (a : Turn u) :
    Realizes (follow u) (wide u) :=
  realizes_follow a.det (a.mild (by trop))

variable {A : Arena topS} {V : A.Obj} {P : Play V} {R X Y : V.Pt}

/-- Align relative dilations up to one common isometry on steady states. -/
theorem Passage.align (P : Play V) (p : Passage k s t x) :
    ∃ w : V.Aut, ∀ X, Steady P k X →
      gS.Tiny (len (w X) (P s X)) ∧
      gS.Tiny (len (w (P (strike x) X)) (P t X)) := by
  obtain ⟨ok,u,v,a,b,c,d,e⟩ := p
  have ru := realizes_follow_turn a
  have rv := realizes_follow_turn c
  let w := P s * P (follow u)
  refine ⟨w, fun X h => ⟨?_,?_⟩⟩
  · unfold w; rw [Obj.Iso.mul_apply,len_aut,len_symm]
    exact h.turn ru a b
  · have r := (ru.mul (strike_realizes ok)).mul rv
    rw [← wide_mul, ← wide_mul] at r
    have z := h.orbit r e
    rw [← len_aut _ _ (P s),map_mul,map_mul,map_mul,map_inv] at z
    simp only [Obj.Iso.mul_apply,Obj.Iso.apply_inv_apply] at z
    change gS.Tiny (len (w (P (strike x) (P (follow v) X))) (P t X)) at z
    have g := len_tri (w (P (strike x) X)) (w (P (strike x) (P (follow v) X))) (P t X)
    rw [len_aut,len_aut] at g
    trop only [g,z,h.turn rv c d]

theorem passage_cross (r : Reference P k R)
    (a : Echo P k R X) (b : Echo P k R Y) (p : Passage k s t x) :
    dsq (P s X) (P t Y) =ₐ[scoreBudget] dsq X Y + lap P R R x := by
  obtain ⟨w,e⟩ := p.align P
  have q := dsq_close (e X a.steady).1 (e Y b.steady).2
    (by rw [len_aut]; exact a.steady.dist_mod b.steady _)
  rw [dsq_aut] at q
  change lap P X Y x =ₐ[gS.v] _ at q
  trop only [q,lap_law r a b p.1]

theorem passage_tail (r : Reference P k R)
    (a : Echo P k R X) (p : Passage k s t x) (u : topS.R) :
    ((P s X).tail (P t X) u).val =ₐ[scoreBudget]
      (R.tail (P (strike x) R) u).val := by
  obtain ⟨w,e⟩ := p.align P
  have v := e X a.steady
  have q : |((w X).tail (w (P (strike x) X)) u).val - ((P s X).tail (P t X) u).val| ≤
      len (w X) (P s X) + len (w (P (strike x) X)) (P t X) := by
    unfold len; exact_mod_cast Pt.abs_tail_sub ..
  rw [w.embeds.tail] at q
  trop only [q,v,tail_eq r a r.echo p.1 (strike_realizes p.1) u]

end OAI.NumberTheory.RankCircuits.Igneous.Sync
