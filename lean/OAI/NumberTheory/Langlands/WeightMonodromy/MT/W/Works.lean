module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Receipt
public import OAI.NumberTheory.Langlands.EN.Metric
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Window
import OAI.NumberTheory.Langlands.BTEnergy

/-!
# Geometry from order and sheets

For windows on a domain (`ok`), once we have full sheet profile, order
and peeling, the rest follows. Inf/sup exact by strict grades. Peel
lets us read all call functions as sums over grades; integrating gives
the distance formula. Here all grades contribute equally, so we
compare directly to grade zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Filter Analysis.Langlands.Square MeasureTheory

variable {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B] {H : Hub B p}
    {A : Node p} {l : ℕ}

structure Works (H : Hub B p) (ok : Image → Prop) (w : Image → Plate B A l) : Prop where
  cap {f} : ok f → Cap A l f
  inf {f g} : ok f → ok g → ok (f ⊓ g)
  okpeel {f t} : ok f → 0 ≤ t → ok (peel t f)
  sheet {f} : ok f → Sheet H A (scene p f) (w f)
  mono {f g} : ok f → ok g → f ≤ᵐ[rays] g → w f ≤ w g
  cool {f t} : ok f → 0 ≤ t → w (peel t f) = loosen t (w f)

lemma loosen_gap {X : AL} (P Q : Em B.geo X) (h : floorQ ≤ Q) (t : ℝ) :
    gap P (shift Q t) = gap (loosen t P) Q := by
  rw [loosen, sup_comm, BT.gap_sup_of_le _ h, ← Em.shift_eq, gap_shift_left, neg_neg]

namespace Works
variable {ok : Image → Prop} {w : Image → Plate B A l}
  (v : Works H ok w) {f g : Image}

include v

lemma rank (hf : ok f) : rk (w f) = l * ∫ x, f x ∂rays := by
  simp [(v.sheet hf).rank,scene,spread,integral_slide]

lemma meet (hf : ok f) (hg : ok g) (hs : Cap A l (f ⊔ g)) :
    w (f ⊓ g) = w f ⊓ w g := by
  have hi := v.inf hf hg
  refine em_eq_of_rk (le_inf (v.mono hi hf (.of_forall fun _ => min_le_left ..))
    (v.mono hi hg (.of_forall fun _ => min_le_right ..))) ?_
  rw [← sum_front,← sum_front (w _)]
  refine Finset.sum_le_sum fun i _ => rk_strictMono.monotone ?_
  rw [(v.sheet hi).grade]
  refine le_trans (le_inf (front_mono inf_le_left _) (front_mono inf_le_right _)) ?_
  rw [(v.sheet hf).grade,(v.sheet hg).grade]
  exact ((H.glass A).inf_window ((v.sheet hf).fit i) ((v.sheet hg).fit i) (cap_fit hs i)).ge

lemma join (hf : ok f) (hg : ok g) (hs : ok (f ⊔ g)) :
    w (f ⊔ g) = w f ⊔ w g := by
  refine Eq.symm (em_eq_of_rk (sup_le (v.mono hf hs (.of_forall fun _ => le_max_left ..))
    (v.mono hg hs (.of_forall fun _ => le_max_right ..))) ?_)
  rw [← sum_front,← sum_front (w _ ⊔ w _)]
  refine Finset.sum_le_sum fun i _ => rk_strictMono.monotone ?_
  rw [(v.sheet hs).grade]
  refine le_trans ?_ (sup_le (front_mono le_sup_left _) (front_mono le_sup_right _))
  rw [(v.sheet hf).grade,(v.sheet hg).grade]
  exact ((H.glass A).sup_window ((v.sheet hf).fit i) ((v.sheet hg).fit i) ((v.sheet hs).fit i)).le

lemma call (hf : ok f) (hg : ok g) (hs : Cap A l (f ⊔ g)) {t} (ht : 0 ≤ t) (i : Fin l) :
    gap (w f) (shift (w g) t) =
      l * gap (H.q A (scene p f i)) (shift (H.q A (scene p g i)) t) := by
  have hc := v.okpeel hf ht
  have k := hs.of_le ((v.cap hc).toFrame.sup (v.cap hg).toFrame)
    (((v.cap hf).peel_le ht).mono fun _ a => max_le_max a le_rfl)
  have fi := (v.sheet hf).fit i
  have gi := (v.sheet hg).fit i
  have e : H.q A (scene p (peel t f) i) = loosen t (H.q A (scene p f i)) :=
    (H.glass A).peel_window fi ht
  rw [loosen_gap _ _ (v.sheet hg).floor,loosen_gap _ _ (H.floor gi),← v.cool hf ht, ← e,
    gap,gap,← v.meet hc hg k, ← (H.glass A).inf_window (cap_fit (v.cap hc) i) gi (cap_fit k i),
    show scene p (peel t f) i ⊓ scene p g i = scene p (peel t f ⊓ g) i from rfl,
    v.rank hc,v.rank (v.inf hc hg),H.rank (cap_fit (v.cap hc) i),
    H.rank (cap_fit (v.cap (v.inf hc hg)) i)]
  simp only [scene,spread,integral_slide,mul_sub]

private lemma call_sq (hf : ok f) (hg : ok g) (hs : Cap A l (f ⊔ g)) (i : Fin l) :
    sqGap (w f) (w g) = l * sqGap (H.q A (scene p f i)) (H.q A (scene p g i)) := by
  rw [sqGap,sqGap,mul_left_comm (l:ℝ),← integral_const_mul (l:ℝ)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ h => v.call hf hg hs (le_of_lt h) i)

lemma metric [EmMetricTheorem] (hf : ok f) (hg : ok g) (hs : Cap A l (f ⊔ g)) :
    dist (w f) (w g)^2 = l * ∫ x, (f x - g x)^2 ∂rays := by
  rcases l.eq_zero_or_pos with rfl|hl
  · rw [sheet_zero (v.sheet hf) (fun i => Fin.elim0 i),sheet_zero (v.sheet hg) (fun i => Fin.elim0 i)]
    simp
  let i : Fin l := ⟨0,hl⟩
  rw [BTMetric.dist_eq_d₂,d₂_sq,v.call_sq hf hg hs i,v.call_sq hg hf (by rwa [sup_comm]) i,
    ← mul_add, ← d₂_sq,← BTMetric.dist_eq_d₂,
    (H.glass A).dist_sq ((v.sheet hf).fit i) ((v.sheet hg).fit i) (cap_fit hs i)]
  simp [scene,spread,i,fee]

lemma zero (hf : ok f) (e : f =ᵐ[rays] 0) : w f = floorQ :=
  sheet_zero (v.sheet hf) (fun _ => slide_congr _ e)

lemma ceiling (hf : ok f) {t} (ht : 0 ≤ t) (h : TopLE f t) : w f ≤ Em.c _ _ t := by
  rw [← Em.translate_le_translate (-t), Em.translate_c,add_neg_cancel]
  exact (sup_le_iff.mp (show loosen t (w f) ≤ floorQ from
    ((v.cool hf ht).symm.trans (v.zero (v.okpeel hf ht) h.peel_eq)).le)).2

lemma rough [EmMetricTheorem] (hf : ok f) (hg : ok g) :
    dist (w f) (w g)^2 ≤ 2 * (l * ∫ x, (f x - g x)^2 ∂rays) := by
  have hi := v.inf hf hg
  set j := f ⊓ g
  refine (pow_le_pow_left₀ dist_nonneg (dist_triangle _ (w j) _) 2).trans
    ((show ∀ x y : ℝ, (x+y)^2 ≤ 2*(x^2+y^2) by intros x y; linarith [sq_nonneg (x-y)]) _ _ |>.trans ?_)
  rw [v.metric hf hi (by simpa [j] using v.cap hf),
    v.metric hi hg (by rw [sup_eq_right.mpr inf_le_right]; exact v.cap hg),
    ← mul_add,← integral_add ((v.cap hf).integrable_sub_sq (v.cap hi).toFrame)
      ((v.cap hi).integrable_sub_sq (v.cap hg).toFrame)]
  apply le_of_eq
  congr 2
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only [j,Pi.inf_apply]
  rcases le_total (f x) (g x) with h|h <;> simp [h]

end Works

variable {D : Node p} {P : Plate B A l} {Q : Plate B D l} {e : Edge A D}

lemma Falls.loosen (h : Falls e P Q) {t} (ht : 0 ≤ t) :
    Falls e (loosen t P) (loosen t Q) :=
  fun _ _ _ hx hy => looser (P := floorQ (A := pile p l A.s)) (Q := Q) (S := P)
    e.SRel (fun a _ => a) h (hx.mono (loosen_le le_rfl ht)) hy

variable {f g : Image}

lemma ProperTent.peel (hf : ProperTent A l f) {t} (ht : 0 ≤ t) :
    ProperTent A l (peel t f) :=
  ⟨hf.tent.peel ht,hf.cap.peel ht⟩

lemma film_le (p) (R) (le : f ≤ᵐ[rays] g) (i : Fin l) :
    film p R f i ≤ᵐ[rays] film p R g i := by
  filter_upwards [slide_mono (-(fee p i)) le] with x h
  rw [film,film,lit_apply,lit_apply]
  split
  · exact max_le_max h le_rfl
  · exact le_rfl

lemma Hub.worksShow (H : Hub B p) (A : Node p) (l) :
    Works H (ProperTent A l) (H.showTent A l) where
  cap hf := hf.cap
  inf hf hg := ⟨hf.tent.inf hg.tent,hf.cap.inf hg.cap.toFrame⟩
  okpeel hf ht := hf.peel ht
  sheet := H.sheet
  mono hf hg le := by
    obtain ⟨_,hr,h,k⟩ := ((eventually_gt_atTop 0).and ((H.hears hf).and (H.hears hg))).exists
    exact h.mono k (H.tape_mono hr hf.tent hg.tent (film_le _ _ le))
  cool hf ht := by
    obtain ⟨_,hr,h,k⟩ := ((eventually_gt_atTop 0).and
      ((H.hears hf).and (H.hears (hf.peel ht)))).exists
    obtain ⟨_,e,v,a,b,c,d⟩ := ((ev_edge A).and ((H.tape_peel l hr hf.tent ht).and
      (h.rises.and (h.falls.and (k.rises.and k.falls))))).exists
    exact (((a e).loosen ht).reflect (d e) loosen_floor v.le).antisymm
      ((c e).reflect ((b e).loosen ht) k.sheet.floor v.ge)

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

