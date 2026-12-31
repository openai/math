module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Web
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Simplex.Wedge
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Flag.Shrink

/-!
# Growing a web by double blowdown
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]
variable {F : Family D} {z : Vec I}

namespace GrowWeb
open Simplex UL


def u : Ultrafilter ℕ := Ultrafilter.of atTop

def both : Ultrafilter (ℕ × ℕ) := u.bind (fun n => u.map (Prod.mk n))

theorem double {x : ℕ × ℕ → ℝ} {y : ℕ → ℝ} {a : ℝ}
    (h : ∀ n, Tendsto (fun k => x (n,k)) u (𝓝 (y n)))
    (g : Tendsto y atTop (𝓝 a)) : Tendsto x both (𝓝 a) := by
  intro s hs
  change ∀ᶠ n in u, ∀ᶠ k in u, x (n,k) ∈ s
  exact ((g.mono_left (Ultrafilter.of_le _)).eventually (eventually_eventually_nhds.mpr hs)).mono
    (fun n hn => (h n).eventually hn)

def ladder (F : Family D) (n : ℕ) := F.central.choose ^ n
def m (F : Family D) (n) := scale (ladder F n)

theorem center (F : Family D) (n) : ladder F n ∈ Subgroup.center D :=
  pow_mem F.central.choose_spec.1 _

theorem pos (F : Family D) (n) : 0 < m F n := scale_pos _

theorem top (F : Family D) : Tendsto (m F) atTop atTop := by
  have a : 1 < scale F.central.choose := Real.one_lt_exp_iff.mpr F.central.choose_spec.2
  apply (tendsto_pow_atTop_atTop_of_one_lt a).congr
  intro n
  unfold m ladder
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,scale_mul,ih]

variable (F z)

def raw : Web F z where
  N := ℕ
  u := u
  L k := Flag (grow F z k).G
  A k := (grow F z k).act
  line t r k := (grow F z k).W t r

def net : Web F z where
  N := ℕ × ℕ
  u := both
  L i := Flag (grow F z i.2).G
  A i p := (grow F z i.2).act (dose (m F i.1) p)
  line t r i := ((grow F z i.2).W t r).shrink (m F i.1)

variable {F z}

def invoice (V : Web F z) (t : Tie F z) (r) (l : List (Label D I)) (c) :=
  (l.map (V.act t r)).prod.pay (V.here t r) c

omit [Fintype I] in
theorem single (V : Web F z) t r p c : invoice V t r [p] c = V.pay t r p c := by
  simp [invoice,Web.pay]

variable (t : Tie F z)

omit [Fintype I] in
theorem limit (V : Web F z) (r l c) :
    Tendsto (fun i => (l.map (V.A i)).prod.pay (V.line t r i) c)
      V.u (𝓝 (invoice V t r l c)) := by
  unfold invoice Web.act
  rw [← clip_list]
  exact (obs_base ..).pay _ _

set_option backward.isDefEq.respectTransparency.types false in
theorem cash (r l c) {a}
    (h : Tendsto (fun n => invoice (raw F z) t r (l.map (dose (m F n))) (m F n*c) / m F n)
      atTop (𝓝 a)) : invoice (net F z) t r l c = a := by
  refine tendsto_nhds_unique (limit ..) (double (fun n => ?_) h)
  refine ((limit t (raw F z) r (l.map (dose (m F n))) (m F n*c)).div_const (m F n)).congr
    (fun k => ?_)
  simp only [raw,net,List.map_map,Function.comp_def]
  exact (Flag.shrink_pay_list (pos F n) _ (fun p => (grow F z k).test (dose (m F n) p)) _ _).symm

theorem cash_single (r p c) {a}
    (h : Tendsto (fun n => (raw F z).pay t r (dose (m F n) p) (m F n*c) / m F n)
      atTop (𝓝 a)) : (net F z).pay t r p c = a := by
  rw [← single]
  apply cash
  simpa only [List.map_singleton,single]

theorem valid_raw {r} (h : 0 < r) :
    Valid ((raw F z).here t r) ((raw F z).act t r) :=
  UL.valid _ (fun k => valid_stage (grow F z k).commute ((grow F z k).W_legal t h))

theorem valid_net {r} (h : 0 < r) :
    Valid ((net F z).here t r) ((net F z).act t r) := by
  refine UL.valid _ (fun ⟨n,k⟩ => ?_)
  refine Valid.dosed (A := (grow F z k).act) ?_ (pos F n)
  refine valid_stage (grow F z k).commute (fun s => ?_)
  simp only [net,Flag.cut_shrink (pos F n)]
  exact (grow F z k).W_legal t h _

theorem ordinary_raw (v : Vec I) (e : Agree v z t.x) (h : v t.x ≤ 1) (l c) :
    invoice (raw F z) t (v t.x) l c = F.quote v l c :=
  tendsto_nhds_unique (limit ..) (((Simplex.tendsto (F := F) v l c z).mono_left
    (Ultrafilter.of_le _)).congr (fun k => by
      simp only [raw]
      rw [(grow F z k).W_price t v e h]
      rfl))

theorem ordinary (v : Vec I) (e : Agree v z t.x) (h : v t.x ≤ 1) :
    Listing F v ((net F z).here t (v t.x)) ((net F z).act t (v t.x)) where
  toValid := valid_net t (v.pos _)
  pay l c := cash t (v t.x) l c (tendsto_const_nhds.congr (fun n => by
    rw [ordinary_raw t v e h,m,F.quote_dose v (center F n),
      mul_div_cancel_left₀ _ (scale_pos _).ne']))

theorem shift_raw {r} (h : 1 ≤ r) {c} (hc : 0 ≤ c) :
    (raw F z).pay t r (t.slip c) (r*c) = 0 := by
  rw [← single]
  refine tendsto_nhds_unique (limit ..) (tendsto_const_nhds.congr (fun k => Eq.symm ?_))
  change (([t.slip c].map (grow F z k).act).prod.pay ((grow F z k).W t r) (r*c)) = 0
  rw [List.map_singleton,List.prod_singleton,Clip.pay,gap_eq_zero]
  refine Flag.le_iff.mpr (fun s => ?_)
  rw [Simplex.act,Ground.cut_img,Flag.cut_roll,sup_le_iff]
  exact ⟨(grow F z k).W_shift t h hc s,le_rfl⟩

theorem shift {r} (h : 1 ≤ r) {c} (hc : 0 ≤ c) :
    (net F z).pay t r (t.slip c) (r*c) = 0 :=
  cash_single t _ _ _ (tendsto_const_nhds.congr (fun n => by
    rw [t.dose_slip (pos F n).le hc, mul_left_comm, shift_raw t h
      (mul_nonneg (pos F n).le hc), zero_div]))

theorem flat {r} (h : 0 < r) (p c) {a} (ha : 0 < a) :
    (net F z).pay t r (dose a p) (a*c) = a*(net F z).pay t r p c := by
  obtain ⟨v,k⟩ := ((valid_raw t h).scalable p c).slope
  change Tendsto (fun x => (raw F z).pay t r (dose x p) (x*c)/x) _ _ at k
  rw [cash_single t r p c (k.comp (top F))]
  apply cash_single
  refine ((k.comp ((top F).atTop_mul_const ha)).const_mul a).congr (fun n => ?_)
  rw [Function.comp_apply,dose_mul (pos F n).le ha.le,mul_assoc,← div_div,mul_div_cancel₀ _ ha.ne']

end GrowWeb

open GrowWeb Simplex UL

theorem Family.web (F : Family D) (z : Vec I) : ∃ W : Web F z, W.Good := by
  refine ⟨net F z,?_⟩
  exact {
    stationary := fun ⟨_,k⟩ _ => (grow F z k).G.stationary _
    valid := valid_net
    listing := ordinary
    shift := shift
    flat := flat
    swap := fun t _ h => funext fun ⟨_,k⟩ => congrArg (fun x => Flag.shrink x _) ((grow F z k).W_swap t h)
    chord := fun t p _ _ _ ha hb hc e => Chord.of_eq (fun ⟨n,k⟩ =>
      (Flag.shrink_blend (pos F n) p _ _).trans (congrArg (fun x => Flag.shrink x _)
        ((grow F z k).W_blend t p ha.le hb.le hc.le e))) }

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
