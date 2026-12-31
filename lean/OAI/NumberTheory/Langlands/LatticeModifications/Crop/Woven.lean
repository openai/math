module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Coin
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Cast
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Shows weaving token-indexed generic coupons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open CategoryTheory.Langlands

open FB
open scoped Ac

variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
  {P : Pool}

variable {A B : Row (FB C)}

/-- Origin on a padded row. -/
def seat (A : Row (FB C)) (z : Pad (system C)) (P : Pool) (t : ℝ) :=
  (system C).mul (0 : system C A) (z.point P t)

/-- Padded coin at the indicated width. -/
def plated (A : Row (FB C)) (z : Pad (system C)) (P : Pool) (t d : ℝ) (s : Cut A) :=
  (system C).mul (coin A d s) (z.point P t)

lemma plated_coupon (z : Pad (system C)) (P : Pool) (t : ℝ) {d} (hd : 0 ≤ d) (s : Cut A) :
    Coupon d (sale A s) (seat A z P t) (plated A z P t d s) :=
  (coupon A hd s).pad _

def aim (A : Row (FB C)) (w : ℝ) (q : Quote) (d : P.Token → Cut A)
    (z : Pad (system C)) (t : ℝ) (k : P.Token) :
    Playbill (system C (A * z.row)) :=
  ⟨shift (plated A z P t (4*(w*t)) (d k)) (-(2*(q.c*t))), q.b * t⟩

/-- An ordered show on padded row `z`. -/
structure Bill (v : Season Ω (system C) P) (w : ℝ) (A : Row (FB C))
    (q : Quote) (f : P.X → ℝ) (d : P.Token → Cut A)
    (z : Pad (system C)) (u : P.X → Playbill (system C (A * z.row))) : Prop
    extends Cast v w q f (seat A z P) (aim A w q d z) u where
  sold {x k} : P.admits x k → sale A (d k) = q.p

/-- Availability of a padded show. -/
def Woven (v : Season Ω (system C) P) (w : ℝ) (A : Row (FB C))
    (q : Quote) (f : P.X → ℝ) (d : P.Token → Cut A) :=
  ∃ z, ∃ u, Bill v w A q f d z u

variable {v : Season Ω (system C) P} {w : ℝ} {q : Quote} {f : P.X → ℝ} {d : P.Token → Cut A}
    {z : Pad (system C)}

lemma aim_thin (hw : 0 < w) (h : q.Good) {t} (ht : 0 < t)
    {k} (hk : sale A (d k) = q.p) (z : Pad (system C)) :
    Thin (w*t) q.r (seat A z P t) (aim A w q d z t k).display := by
  have c := plated_coupon z P t (show 0 ≤ 4 * (w*t) from by positivity) (d k)
  rw [hk] at c
  have hx := h.cap
  exact (c.thin (by positivity) h.insured).lower (by positivity)

omit [GenericKit] [LMS.CompletionTheory] in
private lemma zero_error {Y : Type} [Lattice Y] [Ranked Y] [BT Y]
    {X X' : Playbill Y} {R r : ℝ} {o : Y}
    (h₀ : X.fee = X'.fee) (h₁ : X.display ≤ X'.display)
    (h₂ : X'.display ≤ X.display ⊔ shift o (-R)) :
    Close R r 0 o X X' :=
  ⟨by simpa using h₁.trans (le_sup_left : X'.display ≤ X'.display ⊔ shift o (-R)),
    by simpa using h₂, by simp [h₀]⟩

private lemma build {o F} {u : P.X → Playbill (system C B)}
    (h : Cast v w q f o F u) (i : B.Iso (A*z.row))
    (ho : ∀ t, (system C).act i (o t) = seat A z P t)
    (hd : ∀ x k, P.admits x k → sale A (d k) = q.p)
    (close : ∀ t k, 0 < t →
      Close (w*t) q.r 0 (seat A z P t) ((F t k).act i) (aim A w q d z t k)) :
    ∃ u', Bill v w A q f d z u' := by
  have g := h.act i
  rw [show (fun t => (system C).act i (o t)) = _ from funext ho] at g
  refine ⟨_, g.retarget (F' := aim A w q d z)
    (fun x k a => aim_thin h.width h.toGood (P.pos ⟨_,a⟩) (hd _ _ a) _)
    (fun x k a => close _ _ (P.pos ⟨_,a⟩)), fun a => hd _ _ a⟩

lemma Woven.parallel (h : Woven v w A q f d) (i : A.Iso B) :
    Woven v w B q f (along i ∘ d) := by
  obtain ⟨z,_,b⟩ := h
  refine ⟨z,build b.toCast (i.mul (.refl _)) ?_
    (fun x k a => (sale_along ..).trans (b.sold a)) ?_⟩
  · intro t
    unfold seat
    rw [LMS.act_mul,LMS.act_zero,LMS.act_refl]
  · intro t k ht
    have hw := b.width
    simp only [Playbill.act,aim,plated,LMS.act_shift,LMS.act_mul,LMS.act_refl,Function.comp_apply,
      coin_along (show 0 ≤ 4*(w*t) from by positivity)]
    exact Close.refl ..

lemma Woven.unit (hw : 0 < w) (A : Row (FB C)) :
    Woven v w A Quote.unit 0 (fun _ => ⊤) := by
  let z := Pad.empty (system C)
  let y : Pad (system C) := ⟨A * z.row,0,0,by simp⟩
  have eq (t) : y.point P t = seat A z P t := by
    simp [y,z,Pad.point,Pad.empty,seat,LMS.mul_zero_zero]
  refine ⟨z, build (passive_cast hw y) (.refl _) ?_ (fun _ _ _ => sale_top _) ?_⟩
  · intro t
    rw [LMS.act_refl]
    exact eq _
  · intro t k _
    simp only [Playbill.act,eq,LMS.act_refl,aim,plated,coin_top,Quote.unit,zero_mul,
      mul_zero,neg_zero,BT.shift_zero,seat]
    exact Close.refl ..

section
omit [GenericKit] [LengthComplete C]

private lemma assoc_symm {D : Row (FB C)}
    (a : system C A) (b : system C B) (d : system C D) :
    (system C).act (Row.Iso.mulAssoc ..).symm ((system C).mul a ((system C).mul b d)) =
      (system C).mul ((system C).mul a b) d := by
  rw [← LMS.act_mulAssoc,LMS.act_symm_act]

private lemma switch (A D B E : Row (FB C)) :
    ∃ i : ((A*D) * (B*E)).Iso ((A*B) * (D*E)), ∀ a d b e,
      (system C).act i ((system C).mul ((system C).mul a d) ((system C).mul b e)) =
        (system C).mul ((system C).mul a b) ((system C).mul d e) := by
  refine ⟨(Row.Iso.mulAssoc ..).trans (((Row.Iso.refl _).mul
    ((Row.Iso.mulAssoc ..).symm.trans (((Row.Iso.mulComm ..).mul (.refl _)).trans
      (.mulAssoc ..)))).trans (Row.Iso.mulAssoc ..).symm), fun _ _ _ _ => ?_⟩
  simp only [LMS.act_trans,LMS.act_mul,LMS.act_refl,LMS.act_mulAssoc,LMS.act_mulComm,assoc_symm]

end

omit [GenericKit] [LengthComplete C] in
private lemma refresh {R r a b d} (hR : 0 ≤ R) (hd : 0 ≤ d) (hab : a = b)
    (u : system C A) (p : system C B) :
    Close R r 0 ((system C).mul (0 : system C A) p)
      ⟨shift ((system C).mul u p) (-d),a⟩
      ⟨shift ((system C).mul (u ⊔ shift 0 (-(4*R))) p) (-d),b⟩ := by
  rw [LMS.mul_sup_left,LMS.shift_mul,shift_sup,BT.shift_shift]
  apply zero_error hab le_sup_left
  exact sup_le_sup le_rfl (shift_mono_right _ (by linarith))

lemma Woven.mul [Subsingleton (Eval C)] (hc : (system C).Convolution)
    (h : Woven v w A q f d) {q' f' d'} (k : Woven v w B q' f' d') :
    Woven v w (A*B) (q.times q') (f+f') (fun x => (d x).tensor (d' x)) := by
  obtain ⟨z,_,h⟩ := h
  obtain ⟨z',_,k⟩ := k
  obtain ⟨i,sw⟩ := switch A z.row B z'.row
  refine ⟨z.pair z', build (h.toCast.mul hc k.toCast) i ?_ ?_ ?_⟩
  · intro t
    simp only [seat,sw,Pad.point_pair,LMS.mul_zero_zero]
  · intro x j e
    rw [sale_mul,h.sold e,k.sold e]
    rfl
  · intro t j ht
    have hw := h.width
    have cc := (h.toGood.times k.toGood).cap
    change 0 ≤ q.c + q'.c at cc
    simp only [Playbill.act,Playbill.mul,aim,seat,plated,LMS.shift_mul_shift,LMS.act_shift,
      Pad.point_pair,sw,Quote.times]
    rw [coin_mul _ _ (by positivity),show -(2*(q.c*t)) + -(2*(q'.c*t)) =
      -(2*((q.c+q'.c)*t)) by ring]
    exact refresh (by positivity) (by positivity) (by ring) _ _

private lemma addPad (c : (system C).Convolution) {u} (h : Bill v w A q f d z u)
    (r s : Pad (system C)) (j : (z.row*r.row).Iso s.row)
    (eq : ∀ t, (system C).act j ((system C).mul (z.point P t) (r.point P t)) = s.point P t) :
    ∃ u, Bill v w A q f d s u := by
  have g := h.toCast.mul c (passive_cast h.width r)
  rw [Quote.times_unit,add_zero] at g
  refine build g ((Row.Iso.mulAssoc ..).trans ((Row.Iso.refl _).mul j)) ?_
    (fun _ _ a => h.sold a) ?_
  · intro t
    rw [seat,LMS.act_trans,LMS.act_mulAssoc,LMS.act_mul,LMS.act_refl,eq]
    rfl
  · intro t k _
    simp only [aim,Playbill.mul,Playbill.act,plated,LMS.shift_mul,LMS.act_shift,LMS.act_trans,
      LMS.act_mulAssoc,LMS.act_mul,LMS.act_refl,eq,add_zero]
    exact Close.refl ..

lemma common_pad (c : (system C).Convolution) {ι : Type} [Fintype ι]
    {X : ι → P.Token → Cut A} (h : ∀ i, Woven v w A q f (X i)) :
    ∃ z, ∀ i, ∃ u, Bill v w A q f (X i) z u := by
  classical
  suffices ∀ s : Finset ι, ∃ z, ∀ i ∈ s, ∃ u, Bill v w A q f (X i) z u by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Pad.empty _,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨z,_,hi⟩ := h i
    obtain ⟨r,g⟩ := ih
    refine ⟨z.pair r, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact addPad c hi r _ (.refl _) (fun _ => by rw [Pad.point_pair,LMS.act_refl])
    obtain ⟨_,b⟩ := g j hj
    exact addPad c b z _ (.mulComm ..) (fun _ => by rw [Pad.point_pair,LMS.act_mulComm])

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
