module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Extend
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Collar
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.TapAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.ProfileDense
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Window
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Shade

/-!
# Collar compatibility of stacks

Tents below a pilot taper are heard from its true angular shade.
This is enough by lattice density.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter Topology

variable {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B] {H : Hub B p}
  {A D : Node p} {k l : ℕ} {R : ℝ} {f g : Image}

lemma cap_tent_inf (hf : Cap A l f) (hg : Tent g) : Cap A l (f ⊓ g) := by
  have n : ∀ᵐ x ∂rays, 0 ≤ (f ⊓ g) x :=
    hf.nonneg.mono fun x k => le_min k (hg.nn x)
  exact hf.of_le (hf.toFrame.of_le (hf.meas.min hg.sails.continuous.aemeasurable) n
    (.of_forall fun _ => min_le_left ..)) (.of_forall fun _ => min_le_left ..)

namespace Hub
variable (H)

lemma ceiling (hf : ProperTent A l f) (hg : Beam g)
    (hr : 0 < R) (c : CompleteFilm p l R f) (le : f ≤ᵐ[rays] g ⊔ 0) :
    ∀ᶠ D in big p, ∀ e : Edge A D,
      Falls e (H.showTent A l f) (H.query D l R g) := by
  filter_upwards [(H.receives hf R hr c).falls,
    H.tape_mono hr hf.tent hg.tent (film_le (l := l) p R le), H.tape_beam l hr hg]
    with _ d u b e m _ _ x y
  exact d e m x (y.mono (u.trans b.le))

variable [TapAPI B] {u : Profile}

lemma pilot_tent (hf : ProperTent A l f) {s} (hu : Pilot u) (hs : 0 < s)
    (le : f ≤ᵐ[rays] sharp u s ⊔ 0) :
    H.showTent A l f ≤ B.shade _ (u ⊔ 0) := by
  have tap : IsTap (u ⊔ 0) := hu.tap.sup (.const 0)
  have n : ∀ᵐ a ∂ω, 0 ≤ (u ⊔ 0) a := .of_forall fun _ => le_max_right ..
  have b := Beam.sharp hu hs
  obtain ⟨_,r,c⟩ := ((eventually_gt_atTop 0).and (complete p l hf.cap.toFrame)).exists
  obtain ⟨D,e,t,v⟩ := ((ev_edge A).and ((H.ceiling hf b r c le).and (H.ev_valid r b))).exists
  obtain ⟨g,z⟩ := e.lift l
  refine le_by fun m x h => t e m (h.mono (B.c_le_shade _ tap.reg n))
    (((h.tap tap).read (pile p l D.s) g).mono (v.shade tap ?_ n)) (fun _ => z _)
  exact fun i => .of_forall fun y => by
    rw [film,lit_apply]
    split
    · exact max_le_max (sub_le_self _ (rate_nonneg hs.le (back _ y))) le_rfl
    · exact le_max_right ..

structure SafeCap (A : Node p) (l : ℕ) (u : Profile) : Prop where
  reg : Reg u
  nn : 0 ≤ u
  bound {f : Image} : Cap A l f →
    H.display A l (collar f u) ≤ B.shade _ u

variable [EmMetricTheorem]

lemma pilot_safe (hu : Pilot u) : H.SafeCap A l (u ⊔ 0) := by
  refine ⟨hu.tap.reg.sup (reg_const 0),le_sup_right,?_⟩
  intro f hf
  obtain ⟨g,a,b,-⟩ := approx hf
  obtain ⟨s,-,pos,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have pf n : ProperTent A l (g n ⊓ (sharp u (s n) ⊔ 0)) :=
    let v := (Beam.sharp hu (pos n)).tent
    ⟨(b n).tent.inf v, cap_tent_inf (b n).cap v⟩
  refine le_of_tendsto' (H.display_limit (a.mk_le
    (fun _ => .of_forall fun _ => min_le_left ..) ?_) pf)
    (fun n => H.pilot_tent (pf n) hu (pos n) (.of_forall fun _ => min_le_right ..))
  filter_upwards [a.ae] with x i
  refine i.min (Tendsto.max ?_ tendsto_const_nhds)
  simpa using! ((lim.div_const (radius x)).const_sub (u x.1))

namespace SafeCap
variable {H} {v : Profile}
omit [TapAPI B]

omit [EmMetricTheorem] in
lemma cap (h : H.SafeCap A l u) (hf : Cap A l f) :
    Cap A l (collar f u) :=
  hf.collar h.reg (.of_forall h.nn)

lemma sup (h : H.SafeCap A l u) (k : H.SafeCap A l v) :
    H.SafeCap A l (u ⊔ v) := by
  have r := h.reg.sup k.reg
  have n := le_sup_of_le_left (b := v) h.nn
  refine ⟨r,n,fun {f} hf => ?_⟩
  have d := hf.collar r (.of_forall n)
  have e : collar f (u ⊔ v) = collar f u ⊔ collar f v :=
    funext fun _ => inf_sup_left ..
  rw [e] at d ⊢
  rw [(H.works A l).join (h.cap hf) (k.cap hf) d,B.shade_sup _ h.reg k.reg]
  exact sup_le_sup (h.bound hf) (k.bound hf)

lemma inf (h : H.SafeCap A l u) (k : H.SafeCap A l v) :
    H.SafeCap A l (u ⊓ v) := by
  have r := h.reg.inf k.reg
  have n := le_inf h.nn k.nn
  refine ⟨r,n,fun hf => ?_⟩
  have d := hf.collar r (.of_forall n)
  rw [B.shade_inf _ h.reg k.reg]
  exact le_inf (le_trans ((H.works A l).mono d (h.cap hf)
    (.of_forall fun _ => min_le_min le_rfl inf_le_left)) (h.bound hf))
    (le_trans ((H.works A l).mono d (k.cap hf)
    (.of_forall fun _ => min_le_min le_rfl inf_le_right)) (k.bound hf))
end SafeCap

open MeasureTheory

lemma collar_bound (hf : Cap A l f) (hu : Reg u) (hn : ∀ᵐ a ∂ω, 0 ≤ u a) :
    H.display A l (collar f u) ≤ B.shade _ u := by
  obtain ⟨v,h,s⟩ := lattice_dense (H.SafeCap A l)
    ⟨_,H.pilot_safe (.const 0)⟩ (fun _ _ => SafeCap.sup) (fun _ _ => SafeCap.inf)
    hu.aemeasurable (ae_arcOpen.and hn) (by
      rintro x ⟨i,k⟩ y ⟨j,r⟩ ε hε
      obtain ⟨w,p,a,b⟩ : ∃ w, Pilot w ∧ w x = u x ∧ w y = u y := by
        by_cases e : x = y
        · subst y; exact ⟨_,.const _,rfl,rfl⟩
        exact pilot_pair i j e _ _
      have t : Continuous (w ⊔ 0) := p.tap.continuous.sup continuous_const
      exact ⟨_,H.pilot_safe p,t.continuousAt,t.continuousAt, by simpa [a,k], by simpa [b,r]⟩)
  obtain ⟨b,hb,le⟩ := ae_le_of_memLp_top hu
  let w n := v n ⊓ (fun _ => b)
  have k n : H.SafeCap A l (w n) :=
    (h n).inf (by simpa only [sup_eq_left.mpr (show (0:Profile) ≤ (fun _ => b)
      from fun _ => hb)] using H.pilot_safe (A := A) (l := l) (.const b))
  have t : ∀ᵐ x ∂ω, Tendsto (fun n => w n x) atTop (𝓝 (u x)) := by
    filter_upwards [s,le] with x a z
    rw [← min_eq_left (abs_le.mp z).2]
    exact a.min tendsto_const_nhds
  refine le_of_tendsto_of_tendsto' (H.limit (hf.collar hu hn)
    ((Approaches.const hf.toFrame).mk_le (fun _ => collar_le)
      ((qm_fst.ae t).mono fun _ z => tendsto_const_nhds.min z)) (fun n => (k n).cap hf))
    ?_ (fun n => (k n).bound hf)
  exact tends_window (tends_L2 (fun _ => b) (integrable_const _) hu.aemeasurable
    (fun n => (k n).reg.aemeasurable)
    (fun n => .of_forall fun x => ⟨(k n).nn x,min_le_right ..⟩) t) _
      (fun n => B.dist_shade _ (k n).reg hu)

omit [EmMetricTheorem] in
lemma front_tap (hu : IsTap u) (i : Fin l) :
    front (B.shade (pile p l A.s) u) i ≤ B.shade _ u := by
  refine le_by fun _ _ h => read_front.mpr ⟨_,
    (h.tap hu).read (pile p l A.s) (fun y => Stack.mk p (fun j => if j = i then y else 0)),
    fun _ => lead_iff.mpr ⟨fun _ k => by simp [k.ne], by simp⟩⟩

lemma collar_tap (hf : Cap A l f) (hu : IsTap u) (hn : ∀ᵐ a ∂ω, 0 ≤ u a) :
    H.display A l (collar f u) = H.display A l f ⊓ B.shade _ u := by
  have hc := hf.collar hu.reg hn
  refine em_eq_of_rk (le_inf ((H.works _ _).mono hc hf collar_le) (H.collar_bound hf hu.reg hn)) ?_
  rw [← sum_front,← sum_front (H.display _ _ (collar _ _))]
  refine Finset.sum_le_sum fun i _ => rk_strictMono.monotone ?_
  rw [(H.profile hc).grade]
  refine le_trans (le_inf (front_mono inf_le_left _) ((front_mono inf_le_right _).trans
    (front_tap hu i))) ?_
  rw [(H.profile hf).grade]
  exact ((H.glass A).collar_window (cap_fit hf i) hu.reg hn).ge

lemma display_glass (A : Node p) (l) : Glass B l (Cap A l) (H.display A l) where
  nonneg hf := (H.profile hf).floor
  zero := (H.works _ _).zero (fits_zero (purse_nonneg ..)) .rfl
  mono := (H.works _ _).mono
  shade hf hu hn z := by
    have e := collar_all B (H.display A l) _ H.collar_tap
      (fun a b i j k => (H.works _ _).metric a b (a.sup b i j k)) hf hu hn
    rw [← le_inf_iff,← e]
    rfl
  inf hf hg hs _ := by rw [(H.works _ _).meet hf hg hs,le_inf_iff]
  sup hf hg hs _ := by rw [(H.works _ _).join hf hg hs,sup_le_iff]
  lon_eq hf := (H.works _ _).rank hf
  dist_sq := (H.works _ _).metric
  peel_iff hf ht _ _ _ := by rw [(H.works _ _).cool hf ht]; exact sees_drop ..

end Hub
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
