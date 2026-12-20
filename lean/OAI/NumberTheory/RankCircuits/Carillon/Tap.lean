module
public import OAI.NumberTheory.RankCircuits.Carillon.Knock
public import OAI.NumberTheory.RankCircuits.Carillon.Ring

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Harp.Instrument
open NSA Igneous Sync Hearth Growth ScaleSeq Arena

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}

open MatTrop

variable (D : Instrument E V) [A.BoxCompact]

structure Bell (P : Sync.Play V) (k : ℕˢ) (r : Row) (t : ℝˢ) (X : V.Pt) : Prop
    extends D.EvenTone P k r t X, D.Sloped r t X where
  tap (x) : gS.Mod (hvnorm x) →
    ∀ a, a = lateTime ∨ a = earlyTime →
      D.ProbeResult r t x k X (D.knock r t x a X)

variable {D} {P : Sync.Play V} {k : ℕˢ} {r : Row} {t : ℝˢ} {X : V.Pt}
variable (h : D.Bell P k r t X)

namespace Bell

abbrev key (k : ℕˢ) := markCol (wick k)

include h

private theorem live_small :
    D.coax r t X (key k) ≤ Q 480 := by
  unfold key; trop only [h.live_le h.ok.wick_mem,h.cap]

private theorem drop_small (Y) (near : dsq X Y ≤ lateTime * Q 500) (d : D.Drains X Y) :
    D.rateAt r t X - D.rateAt r t Y ≤ ((Q 500)^140)⁻¹ := by
  exact (h.drop Y d).trans (by trop)

private theorem live_test (Z) (near : dsq X Z ≤ earlyTime * Q 500)
    (dr : D.Drains X Z) :
    D.coax r t X (key k) - D.coax r t Z (key k) ≤ ((Q 500)^139)⁻¹ := by
  let x := hsingle (key k) (1 : ℝˢ)
  let Y := D.knock r t x lateTime X
  have a : D.ProbeResult r t x k X Y := h.tap x (by unfold x; trop) _ (Or.inl rfl)
  have cap : D.rateAt r t X ≤ Q 480 := by trop only [h.cap]
  have b : D.ProbeGood r t x X Y lateTime :=
    D.probe_good _ _ _ (by trop) le_rfl _ cap h.live_small
  have tr := b.test Z ((dr.rate r t).trans cap) (near.trans (by trop))
  change D.pitchAt r t x X - D.pitchAt r t x Z ≤ _
  xtrop only [tr,a.b1 rfl,h.drop_small Y b.near a.drains]

variable (j : Col) {s : ℝˢ}

/-- If the rate drop is small then also the pitch drop on
a scaled single axis (even a retired axis). -/
private theorem small_test
    (e : |s| ≤ (hsqrt m)⁻¹)
    (Z) (near : dsq X Z ≤ earlyTime * Q 500) (d : D.Drains X Z)
    (tz : D.InTune r t Z) :
    D.pitchAt r t (s • hsingle j 1) X -
      D.pitchAt r t (s • hsingle j 1) Z ≤ ((Q 500)^139)⁻¹ := by
  have gap := tz.trace.drop_single h.tune.trace
    (fun i => d.pitch r t (hsingle i 1)) j
  have b : D.coax r t X j - D.coax r t Z j ≤ₐ[gS.v] m * ((Q 500)^140)⁻¹ := by
    xtrop only [gap,h.drop_small Z (near.trans (by trop)) d]
  have n : gS.Mod (hvnorm (hsingle j 1)) := by trop
  have ns : gS.Mod s := by trop
  unfold coax at b
  xtrop only [b,e,tz.scale n ns,h.tune.scale n ns]

/-- Pitch along live + small stray is lower semicontinuous
on a very small neighborhood with modest rate. -/
theorem bent_test (e : |s| ≤ (hsqrt m)⁻¹) (Y)
    (near : dsq X Y ≤ ((Q 500)^899)⁻¹)
    (cap : D.rateAt r t Y ≤ Q 480) :
    D.pitchAt r t (hsingle (key k) 1 + s • hsingle j 1) X ≤
    D.pitchAt r t (hsingle (key k) 1 + s • hsingle j 1) Y + ((Q 500)^138)⁻¹ := by
  let x := hsingle (key k) (1 : ℝˢ)
  let v := s • hsingle j (1 : ℝˢ)
  let Z := D.knock r t (x+v) earlyTime X
  have mx : gS.Mod (hvnorm x) := by unfold x; trop
  have mv : gS.Mod (hvnorm v) := by unfold v; trop
  have a : D.ProbeResult r t (x+v) k X Z :=
    h.tap (x+v) (by trop) _ (Or.inr rfl)
  have b : D.ProbeGood r t (x+v) X Z earlyTime := by
    apply D.probe_good _ _ _ le_rfl (by trop) _ (by trop only [h.cap])
    unfold x v key
    trop only [h.cap,h.bent_le h.ok.wick_mem j e]
  have test := b.test Y cap (near.trans (by trop))
  have l : D.pitchAt r t x X - D.pitchAt r t x Z ≤ ((Q 500)^139)⁻¹ :=
    h.live_test _ b.near a.drains
  have n : D.pitchAt r t v X - D.pitchAt r t v Z ≤ ((Q 500)^139)⁻¹ :=
    h.small_test _ e _ b.near a.drains a.tune
  change D.pitchAt r t (x+v) X ≤ D.pitchAt r t (x+v) Y + _
  xtrop only [l,n,test,h.tune.para mx mv,a.tune.para mx mv,a.drains.pitch r t (x-v)]

omit h in
private theorem unhook (g : HGL Col ℝ) (i : Col) :
    hmvec (htrans (hm g⁻¹)) (hook g i) = hsingle i 1 := by
  unfold hook
  standardize
  rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul]
  simp; funext; simp [Pi.single_apply,Matrix.one_apply]

private theorem unbend (ne : key k ≠ j)
    (e : |s| ≤ (hsqrt m)⁻¹) {u : Move}
    (moved : Realizes u (slider (key k) j s))
    (near : dsq X (P u X) ≤ ((Q 500)^899)⁻¹) :
    D.pitchAt r t (hsingle (key k) 1 + s • hsingle j 1) X ≤
    D.pitchAt r t (hsingle (key k) 1) X + ((Q 500)^137)⁻¹ := by
  have close : dsq X (P u⁻¹ X) ≤ ((Q 500)^899)⁻¹ := by
    rwa [← dsq_aut _ _ (P u),map_inv, Arena.Obj.Iso.apply_inv_apply,dsq_symm]
  have cap : D.rateAt r t (P u⁻¹ X) ≤ Q 480 := by
    have ri := moved.inv
    rw [slider_inv ne] at ri
    have dm := h.damage_slide ri h.ok.wick_mem ne (by rwa [abs_neg])
    xtrop only [h.cap,dm.rise]
  have c := (h.after moved.inv).pitch (x:=hook (slider (key k) j s) (key k))
    (by rw [hook_slide _ _ _ ne]; trop)
  rw [unhook,hook_slide _ _ _ ne] at c
  xtrop only [c,h.bent_test j e _ close cap]

theorem swept (ne : key k ≠ j) {u : Move}
    (moved : Realizes u (slider (key k) j (hsqrt m)⁻¹))
    (near : dsq X (P u X) ≤ ((Q 500)^899)⁻¹) :
    D.coax r t X j ≤ (Q 500)^865 := by
  let b := (hsqrt m)⁻¹
  change Realizes u (slider _ _ b) at moved
  have bd : |b| ≤ (hsqrt m)⁻¹ := by unfold b; rtrop
  have ri := moved.inv
  rw [slider_inv ne] at ri
  have up := h.unbend j ne bd moved near
  have dn := h.unbend j ne (by rwa [abs_neg]) ri
    (by rwa [← dsq_aut _ _ (P u),map_inv,Arena.Obj.Iso.apply_inv_apply,dsq_symm])
  have eqn (x : Vec) : (-b) • x = -(b • x) := by standardize; rw [neg_smul]
  rw [eqn, ← sub_eq_add_neg] at dn
  have mx : gS.Mod (hvnorm (hsingle (key k) 1)) := by trop
  have mv : gS.Mod (hvnorm (hsingle j 1)) := by trop
  have w : D.pitchAt r t (b • hsingle j 1) X ≤ ((Q 500)^136)⁻¹ := by
    xtrop only [up,dn,h.tune.para mx (y:=b • hsingle j 1) (by trop)]
  have z := h.tune.scale mv (a:=b) (by trop)
  unfold b at w z
  unfold coax
  xtrop only [w,z]

theorem isotropic (all : ∀ j, key k ≠ j → D.coax r t X j ≤ (Q 500)^865) :
    D.rateAt r t X =ₐ[scoreBudget] D.coax r t X (key k) := by
  let c := D.coax r t X (key k)
  have hi := h.ok.wick_mem
  have lo := h.live_sum hi
  change _ * c ≤ₐ[gS.v] _ at lo
  have up := h.tune.trace.upper (pool k) c (Q 500 ^ 865)
    (fun i p => by unfold c key; trop only [h.coax_live p hi])
    (fun j n => by trop only [all j (Ne.symm (n _ hi))])
  rw [h.ok.pool_card_cast] at lo up
  have ck := h.ok
  unfold RetireOK at ck
  have cb : (hcard Col:ℝˢ) - (m-k) ≤ (Q 500)^8 := by
    rw [col_card,hnatCast_add,markerCount_cast]
    simp only [hnatCast_mul]
    norm_num
    xtrop only [ck]
  unfold c at lo up
  xtrop only [lo,up,ck,cb,h.live_small]

end Bell

theorem Carillon.clearTone {S f} (c : D.Carillon S P f) (s : D.HasStrike S P) :
    D.ClearTone S := by
  intro p f w r t X ok act paid
  have tone := c.evenTone ok act (r:=r) (t:=t) (by simpa)
  have h : D.Bell P p.retire r t X :=
    ⟨tone,act.sloped c.depot paid,s ok act paid tone.steady⟩
  have iso := h.isotropic (by
    intro j n
    obtain ⟨u,moved,near⟩ := c.slide ok act.output ok.wick_mem n
    exact h.swept _ n moved near)
  intro x off b
  have z := tone.live (by trop) off ok.wick_mem
  unfold Bell.key at iso
  xtrop only [b,iso,z]

end Harp.Instrument
end OAI.NumberTheory.RankCircuits
