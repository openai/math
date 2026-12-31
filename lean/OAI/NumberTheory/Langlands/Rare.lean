module

public import OAI.NumberTheory.Langlands.Panel.PanelBook
public import OAI.NumberTheory.Langlands.Reading.SwapPath
import OAI.NumberTheory.Langlands.Book.Book
import OAI.NumberTheory.Langlands.PagesChain
import OAI.NumberTheory.Langlands.ScoreCAT

/-! Exponentially small movement of cuts along six-step paths of readings. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace OAI.NumberTheory.Langlands

theorem Score.inf_ge_le_add_ge {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    (F G : Score L) (t s : ℝ) : F.ge t ⊓ G.ge s ≤ (F+G).ge (t+s) := by
  rw [(F+G).ge_eq_iInf_gt]
  refine le_iInf₂ fun u hu => ?_
  change _ ≤ (F.map2 G (fun x => x.1+x.2) (fun _ _ h => add_le_add h.1 h.2)).gt u
  erw [Score.gt_map2]
  exact le_iSup₂_of_le (t,s) hu le_rfl

private theorem tail_bound {v : NNReal} {r V : ℝ} (hr : 0 < r) (hV : 0 < V) (hv : v ≤ V) :
    (gaussianReal 0 v).real (Set.Ici (-r))ᶜ ≤ Real.exp (-(r^2)/(2*V)) := by
  let t := -(r / V)
  have ht : t ≤ 0 := neg_nonpos.mpr (by positivity)
  have he := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := id) (-r) ht
    (integrable_exp_mul_gaussianReal _)
  have hs : (Set.Ici (-r))ᶜ ⊆ {x : ℝ | id x ≤ -r} :=
    fun x h => show x ≤ -r from le_of_not_ge h
  apply (measureReal_mono (μ := gaussianReal 0 v) hs (measure_ne_top _ _)).trans
  apply he.trans
  rw [mgf_id_gaussianReal, ←Real.exp_add]
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ -t * -r + (0*t + V * t^2/2) := by gcongr
    _ = _ := by dsimp [t]; field_simp; ring

namespace Reading
variable {Ω : Type}

/-- Path of readings with per-step mass difference bounded by b. -/
inductive Ramp (b : ℝ) : Reading Ω → Reading Ω → ℕ → Prop
| step {a c} : Step b a c ∨ Step b c a → Ramp b a c 1
| trans {a c d n m} : Ramp b a c n → Ramp b c d m → Ramp b a d (n+m)

theorem Six.ramp {b} {a c : Reading Ω} (h : Six b a c) : Ramp b a c 6 :=
  let ⟨_,_,_,_,_,A,B,C,D,E,F⟩ := h
  (Ramp.step (.inl A)).trans ((Ramp.step (.inr B)).trans
    ((Ramp.step (.inl C)).trans ((Ramp.step (.inr D)).trans
      ((Ramp.step (.inl E)).trans (Ramp.step (.inr F))))))

end Reading

namespace Panel

variable {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D] [LengthComplete D]
variable {Ω : Type} [Finite Ω] [Nonempty Ω] [BookAPI] (P : Panel Ω C D) (X : C)

omit [Finite Ω] [Nonempty Ω] in
theorem rare_step {ι : Type} [Fintype ι] (p : Page Ω ι) (x y) {r V : ℝ}
    (hr : 0 < r) (hV : 0 < V) (hv : P.rate * p.dot (y-x) (y-x) ≤ V) (t : ℝ) :
    gap (P.slice X (p.point x) t) (P.slice X (p.point y) (t-r)) ≤
      len C X * Real.exp (-(r^2)/(2*V)) := by
  let F := P.book X (p.point x)
  let G := P.book X (p.point (y-x))
  have he : P.book X (p.point y) = F + G := by
    simpa [Score2.coneAdd_eq,F,G] using (P.book X).map_point_add p x (y-x)
  rw [← P.ge_book,← P.ge_book,he]
  have h₁ : F.ge t ⊓ G.ge (-r) ≤ (F+G).ge (t-r) :=
    F.inf_ge_le_add_ge G t (-r)
  calc
    _ ≤ gap (F.ge t) (G.ge (-r)) := by
      exact sub_le_sub_left (rk_mono (le_inf inf_le_left h₁)) _
    _ ≤ gap ⊤ (G.ge (-r)) := gap_mono_left le_top _
    _ = G.law.real (Set.Ici (-r))ᶜ := by
      rw [gap, top_inf_eq, measureReal_compl measurableSet_Ici, Score.law_real_univ,
        Score.law_real_Ici]
    _ ≤ _ := by
      dsimp only [G]
      have hlen := (len C).nonneg X
      rw [P.law_book, measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal hlen, Page.gauss]
      exact mul_le_mul_of_nonneg_left (tail_bound hr hV
        (by rw [Real.coe_toNNReal']; exact max_le hv hV.le)) hlen

private theorem rare_read {b r V : ℝ} (hr : 0 < r) (hV : 0 < V) (hv : P.rate * b ≤ V)
    {a c : Reading Ω} (h : Reading.Step b a c) (t : ℝ) :
    gap (P.slice X a.negPoint t) (P.slice X c.negPoint (t-r)) ≤
      len C X * Real.exp (-(r^2)/(2*V)) ∧
    gap (P.slice X c.negPoint t) (P.slice X a.negPoint (t-r)) ≤
      len C X * Real.exp (-(r^2)/(2*V)) := by
  obtain ⟨ι,_,p,s,u,hs,rfl,rfl⟩ := Reading.exists_page_pair h.1
  rw [← p.point_indicator_sub_one, ← p.point_indicator_sub_one]
  have he := h.2
  rw [Page.part_read, Page.part_read] at he
  constructor <;> apply P.rare_step X _ _ _ hr hV <;>
    apply LE.le.trans (mul_le_mul_of_nonneg_left _ P.rate_nonneg) hv <;>
    simp only [sub_sub_sub_cancel_right,Page.dot_sub_left,Page.dot_sub_right,Page.dot_indicator,
      Set.inter_self,Set.inter_eq_left.mpr hs,Set.inter_eq_right.mpr hs] <;> linarith

theorem rare_ramp {b r V : ℝ} (hr : 0 < r) (hV : 0 < V) (hv : P.rate * b ≤ V)
    {a c : Reading Ω} {n} (h : Reading.Ramp b a c n) (t : ℝ) :
    gap (P.slice X a.negPoint t) (P.slice X c.negPoint (t-n*r)) ≤
      len C X * (n * Real.exp (-(r^2)/(2*V))) := by
  induction h generalizing t with
  | step h =>
    rw [Nat.cast_one, one_mul, one_mul]
    exact h.elim (fun h => (P.rare_read X hr hV hv h t).1) (fun h => (P.rare_read X hr hV hv h t).2)
  | trans _ _ ih jh =>
    rw [Nat.cast_add, add_mul,add_mul,mul_add,sub_add_eq_sub_sub]
    exact (gap_triangle ..).trans (add_le_add (ih _) (jh _))

end Panel

namespace Reading

variable {Ω Ω' : Type}

theorem Ramp.symm {b} {a c : Reading Ω} {n} (h : Ramp b a c n) : Ramp b c a n := by
  induction h with
  | step h => exact .step h.symm
  | trans _ _ ih jh => rw [add_comm]; exact jh.trans ih

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

theorem ramp_padded (a : Reading Ω) (σ : Equiv.Perm Ω) (hσ : Function.Involutive σ)
    {D : ℕ} (hd : a.degree (a.comap σ) ≤ D) (he : Nat.card Ω' = 2 * D) :
    let v := a.prod (⊤ : Reading Ω')
    Ramp (Real.log (2 * D : ℕ)) (v.comap (σ.prodCongr (Equiv.refl Ω'))) v 8 := by
  let e := σ.prodCongr (Equiv.refl Ω')
  let v := a.prod (⊥ : Reading Ω')
  have hcom (r : Reading Ω') : (a.prod r).comap e = (a.comap σ).prod r := by ext; rfl
  have he' : Function.Involutive e := fun x => Prod.ext (hσ _) rfl
  have hdeg : v.degree (v.comap e) ≤ D := by
    rw [hcom, degree_prod,degree_self,mul_one]; exact hd
  have hdiv : 2*D ∣ v.part.size := by
    rw [size_prod,size_bot,he]; exact dvd_mul_left ..
  have hr := (v.six_swap he' hdeg hdiv).ramp
  have gap (r : Reading Ω) : Step (Real.log (2 * D : ℕ))
      (r.prod (⊥ : Reading Ω')) (r.prod ⊤) := by
    apply Step.of_size (he ▸ Nat.card_pos)
    · intro x y h; exact ⟨h.1,trivial⟩
    · rw [size_prod,size_prod,size_bot,he,mul_comm r.part.size]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _
        (Reading.balanced _).size_pos)
  unfold v at hr
  rw [hcom] at hr
  dsimp only
  rw [hcom]
  exact (Ramp.step (.inr (gap _))).trans (hr.symm.trans (Ramp.step (.inl (gap _))))

end Reading
end OAI.NumberTheory.Langlands
