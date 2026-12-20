/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Pocket
public import OAI.NumberTheory.RankCircuits.Spectral.Feedback

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena.Pt

open NSA Growth HX
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}
variable {V W : (C.views g).Obj}
variable {P : V.Pt} {Q : W.Pt}
  {f : V.carrier ⟶ₕ W.carrier}

variable {J : NSA.Obj.{0}} [g.Small J] [Nonempty J]

/-- Interpolation data. `f` target, `t` trials; `B` derivative
and `E` error allowance. -/
structure Interpolates (P : V.Pt) (Q : W.Pt) (e : V.unit = W.unit)
    (f : V.carrier ⟶ₕ W.carrier)
    (t : J → (V.carrier ⟶ₕ W.carrier))
    (B : V.carrier ⟶ₕ W.carrier) (E : g.R) : Prop where
  legal_trials : Legal t
  slope : ∀ i j, i ≠ j → ∃ a : W.carrier ⟶ₕ W.carrier,
    B = a.comp (t i - t j) ∧
      let D := P.feed (t j) Q e
      D.Entry a D
  step : ∀ i, ∃ a : W.carrier ⟶ₕ W.carrier,
    f = t i + a.comp B ∧
      ∀ k : J → J, Legal k →
        let D := core (fun j => P.feed (t (k j)) Q e)
        D.leak a D ≤ E

open IPred

variable [(C.views g).BoxCompact]
  {e : V.unit = W.unit} {t : J → (V.carrier ⟶ₕ W.carrier)}
  {B : V.carrier ⟶ₕ W.carrier} {E : g.R}

private theorem insert_leak (h : Interpolates P Q e f t B E) (b i : J)
    (s : IPred J) (d : i ∉ plus b s) :
    let D := pocket (fun j => P.feed (t j) Q e) b s
    P.leak f D ≤ P.leak (t i) D + E := by
  classical
  intro D
  have lt : Legal t := h.legal_trials
  have lw : Legal (fun j => P.feed (t j) Q e) := by legal
  obtain ⟨A,l,r,trace⟩ := P.feedback (t i) D e
  have rb : A.Entry B D := by
    apply Entry.of_isGLB e (pocket_glb lw b s)
    rintro _ ⟨j,dj,rfl⟩
    obtain ⟨a,id,ra⟩ := h.slope i j (fun q => d (q ▸ dj))
    rw [id]
    exact ((r.right (pocket_le lw b s j dj)).sub ((entry_feed e).left l)).comp ra e
  obtain ⟨a,id,risk⟩ := h.step i
  apply (leak_left_le l).trans
  rw [trace,id]
  exact add_le_add le_rfl (r.leak_add_le.trans ((rb.leak_comp_le e).trans
    (risk (fun j => if j ∈ s then j else b) (by legal))))

private theorem insert_trace (h : Interpolates P Q e f t B E) (b i : J)
    (s : IPred J) (d : i ∉ plus b s) :
    let D := pocket (fun j => P.feed (t j) Q e) b
    (D (plus i s)).tr - (D s).tr ≤ P.leak (t i) Q - (P.leak f Q - E) := by
  intro D
  have lt : Legal t := h.legal_trials
  have lw : Legal (fun j => P.feed (t j) Q e) := by legal
  have l : Q ≤ D s := (pocket_iff lw b s).mpr (fun _ _ => le_feed e)
  have z : P.leak f Q ≤ P.leak (t i) (D s) + E + ((D s).tr - Q.tr) :=
    (leak_right_le l).trans (add_le_add (insert_leak h b i s d) le_rfl)
  let R := P.feed (t i) Q e
  rw [← tr_feed e (Q := D s), feed_right e l] at z
  rw [show D (plus i s) = R ⊓ D s from (pocket_plus lw b i s).trans (inf_comm ..),
    ← tr_feed e]
  change _ ≤ (R ⊔ D s).tr - _ + _ + _ at z
  change _ ≤ R.tr - _ - _
  linarith only [z,tr_inf_add_tr_sup R (D s)]

/-- Pay for target leakage (less allowance) m-1 times from all trial leakages. -/
theorem Interpolates.bound (h : Interpolates P Q e f t B E) :
    (g.res (hcard J) - 1) * (P.leak f Q - E) ≤
      Scale.sum (fun i => P.leak (t i) Q) := by
  classical
  have lt : Legal t := h.legal_trials
  let w := fun j => P.feed (t j) Q e
  have lw : Legal w := by legal
  obtain ⟨b⟩ := ‹Nonempty J›
  let d := P.leak f Q - E
  let L := fun i => P.leak (t i) Q
  have lL : Legal L := by legal
  have z := ipred_le_sum (fun s => (pocket w b s).tr)
    (fun i => L i - d - (if b = i then L b - d else 0)) (fun s i hi => by
      by_cases k : b = i
      · subst i
        rw [pocket_plus lw,inf_eq_left.mpr (pocket_le lw b s b (by simp))]; simp
      rw [ite_eq_right k, sub_zero]
      rw [← sub_le_iff_le_add']
      exact insert_trace h b i s (by simp [Ne.symm k, hi]))
  rw [pocket_empty lw, Scale.sum_sub, Scale.sum_sub, Scale.sum_const, Scale.sum_spike] at z
  · have l := tr_mono (show Q ≤ pocket w b fullP from
      (pocket_iff lw b _).mpr (fun _ _ => le_feed e))
    change _ * d ≤ Scale.sum L
    have id : (w b).tr - Q.tr = L b := tr_feed e
    linarith only [z,l,id]
  all_goals legal

theorem Interpolates.uniform (h : Interpolates P Q e f t B E)
    {b : g.R} (l : ∀ i, P.leak (t i) Q ≤ b) :
    (g.res (hcard J) - 1) * (P.leak f Q - E) ≤ g.res (hcard J) * b := by
  have lt : Legal t := h.legal_trials
  exact h.bound.trans ((Scale.sum_mono (by legal) (by legal) l).trans_eq
    (Scale.sum_const b))

end OAI.NumberTheory.RankCircuits.Arena.Pt
