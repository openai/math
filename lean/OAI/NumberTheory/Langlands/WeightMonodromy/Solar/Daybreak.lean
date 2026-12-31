module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Roll
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Sell
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Input.PictureFlat
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Halo
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Pad pulses give the solar disk

Combine the previous modules using the interfaces for selling, pictures
and pad midpoint splitting. We sell the whole indicator to all places
currently certified, by a halving argument down to short widths, adding
blades there and passing to the limit in blade sharpness. Generic points
thus produced glue across adjacent intervals by the same addition rule
and uniqueness over a common probe.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar

open Thread.Input (mask_add mask_smul)

section Picture

open EN MT Analysis.Langlands.Square _root_.MeasureTheory _root_.Filter Real Topology Thread

variable {I : Set ℝ} {w : ℝ} {f g : Image}

variable [PictureAPI] {G : Geo finiteKit} {A B : Lab finiteKit}

namespace Combo

variable {c : Combo G A B} {q : ℕ} (h : c.Hit q) (hn : Narrow (log q) I)

omit [PictureAPI] in
private lemma tap : IsTap 0 := IsTap.const 0

include h hn

lemma linear (hf : Mask f I) (hg : Mask g I)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (c.still f t) (c.still g t) =
      t * dist (c.still f 1) (c.still g 1) := by
  rw [still, still, still, still, one_smul, one_smul]
  exact c.input.dist_ray_smul h.2 ⟨_,hn,hf,hg⟩ ht

lemma add (hf : Mask f I) (hg : Mask g I)
    {t : ℝ} (ht : 0 ≤ t) :
    interp (c.still f (2*t)) (c.still g (2*t)) (1/2) =
      c.still (f + g) t := by
  have ht' : 0 ≤ 2*t := by positivity
  unfold still
  rw [c.input.interp_ray h.2 ⟨_,hn,mask_smul hn hf ht',mask_smul hn hg ht'⟩
    (by norm_num) (by norm_num), smul_smul, smul_smul,
    show (1-1/2) * (2*t) = t by ring, show 1/2 * (2*t) = t by ring,
    smul_add]

lemma tends {gs : ℕ → Image}
    (hg : Mask g I) (hgs : ∀ n, Mask (gs n) I) (htop : ∀ n, TopLE (gs n) 1)
    (hlim : ∀ᵐ x ∂rays, Tendsto (fun n => gs n x) atTop (𝓝 (g x)))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => c.still (gs n) t) atTop (𝓝 (c.still g t)) := by
  unfold still Input.ray
  refine c.input.pictureLaw.tends A h.2 tap (fun _ => tap)
    ⟨0, by simp⟩
    (Eventually.of_forall fun _ => tendsto_const_nhds)
    (fun _ => ⟨I, hn, mask_smul hn hg ht, fun n => mask_smul hn (hgs n) ht⟩)
    ?_ ?_
  · exact fun _ => ⟨t, fun n => (htop n).mono fun _ h => mul_le_of_le_one_right ht h⟩
  · exact fun _ => hlim.mono fun _ h => h.const_mul t

omit hn

lemma disk_norm {a b : ℝ} (hab : a ≤ b) (hw : b - a ≤ log q) :
    dist (c.still (diskImage a b) 1) 0 ^ 2 = b - a := by
  rw [still, one_smul, c.input.norm_ray h.2 ⟨_,narrow_Icc hw,disk_mask ..⟩,
    ← integral_disk hab]
  simp [disk_sq]

lemma disk_lon {a b : ℝ} (hab : a ≤ b) (hw : b - a ≤ log q) :
    lon (c.still (diskImage a b) 1) = b - a := by
  rw [still, one_smul, c.input.lon_ray h.2 ⟨_,narrow_Icc hw,disk_mask ..⟩,
    integral_disk hab]

end Combo

end Picture

open EN MT Real Thread

variable
  {P : GField} {s : Finset (FinPlace P)} {D : Shop P s}
  {emb : ∀ v : FinPlace P, P →+* Cp v.p}
  {A B : Lab finiteKit} {y : A → P} {q : ℕ} {L : ℝ}

namespace Roll

open Analysis.Langlands

variable (r : Roll D emb A B y q L)

def showAt (g : Image) : Frame D.W A := fun v => (r.cel v).still g

def probes (w : ℝ) (hw : w ≤ log q) : Probes D.W where
  atPlace v := ∃ k, (r.cel v).Hit k ∧ w ≤ log k
  has := by obtain ⟨v,hv⟩ := r.base; exact ⟨v,q,hv,hw⟩
  pos {v} _ := by rw [D.wt]; exact v.toPlace.weight_pos

variable {w : ℝ} (hw : w ≤ log q)

structure Lot (g : Image) (I : Set ℝ) (a : ℝ) : Prop where
  mask : Mask g I
  sold : (r.probes w hw).Sold (r.showAt g) a

lemma probes_mono {w' : ℝ} (hw' : w' ≤ log q) (h : w ≤ w') (v) :
    (r.probes w' hw').atPlace v → (r.probes w hw).atPlace v := by
  rintro ⟨k, hk, h'⟩
  exact ⟨k, hk, h.trans h'⟩

lemma blade [TradingAPI] [PadAPI] (b : Blade) :
    (r.probes w hw).Sold (r.showAt (shadow b.pulse)) (b.fee (L+2) / Square.area) := by
  let p := r.probes w hw
  have tr := TradingAPI.ok _ _ D.W
  have hp : p.Sold (fun v => (r.cel v).pair b) (b.fee (L+2) / Square.area) := by
    obtain ⟨x, hx, hx'⟩ := r.budget b
    exact ⟨x, hx, fun v _ => hx' v⟩
  rw [← add_zero (b.fee _ / _)]
  apply tr.left (g := fun v t => anchor (D.W.loc v) B t)
  apply hp.add tr (tr.pad A B p)
  · rintro v ⟨k,hk,-⟩
    exact (PadAPI.splits _).linear hk b
  · rintro v ⟨k,hk,-⟩
    exact (PadAPI.splits _).midpoint hk b

variable [PictureAPI] {I : Set ℝ} {f g : Image}

lemma linear (hn : Narrow w I) (hf : Mask f I) (hg : Mask g I) :
    (r.probes w hw).Linear (r.showAt f) (r.showAt g) := by
  rintro v ⟨k,hk,hk'⟩
  exact Combo.linear hk (hn.mono hk') hf hg

variable [TradingAPI]

lemma add (hn : Narrow w I) (hf : Mask f I) (hg : Mask g I)
    {a b : ℝ} {x y' : State D.W.gen A}
    (hx : (r.probes w hw).Ships (r.showAt f) a x)
    (hy : (r.probes w hw).Ships (r.showAt g) b y') :
    (r.probes w hw).Ships (r.showAt (f + g)) (a + b) (coneAdd x y') := by
  refine (TradingAPI.ok _ _ D.W).add hx hy (r.linear hw hn hf hg) ?_
  rintro v ⟨k,hk,hk'⟩
  exact Combo.add hk (hn.mono hk') hf hg

lemma plus (hn : Narrow w I) {a b : ℝ}
    (hf : r.Lot hw f I a) (hg : r.Lot hw g I b) :
    r.Lot hw (f + g) I (a + b) := by
  obtain ⟨x, hx⟩ := hf.sold
  obtain ⟨z, hz⟩ := hg.sold
  exact ⟨mask_add hn hf.mask hg.mask, _, r.add hw hn hf.mask hg.mask hx hz⟩

variable [PadAPI]
open Set

def bill (L d a b : ℝ) :=
  (L + 10 ^ 7 * log (4 / d)) * (exp b - exp a)

lemma short (S : Slice) {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1)
    (h : d / 10 ≤ S.b - S.a) (hwid : S.b - S.a ≤ w) :
    (r.probes w hw).Sold (r.showAt (diskImage S.a S.b)) (bill L d S.a S.b) := by
  have hn := narrow_Icc hwid
  have each (n : ℕ) : r.Lot hw (S.halo n) (Icc S.a S.b)
      (∑ f : Square.Face, (S.blade n f).fee (L + 2) / Square.area) := by
    have hf (f) : r.Lot hw (S.fan n f) (Icc S.a S.b)
        ((S.blade n f).fee (L + 2) / Square.area) :=
      ⟨S.fan_mask .., r.blade hw _⟩
    rw [Slice.halo, Fin.sum_univ_four, Fin.sum_univ_four]
    exact r.plus hw hn (r.plus hw hn (r.plus hw hn (hf 0) (hf 1)) (hf 2)) (hf 3)
  apply (TradingAPI.ok _ _ D.W).limit (f := fun n => r.showAt (S.halo n))
  · exact fun n => (each n).sold.mono (S.fee_sum n r.nonneg hd hd' h)
  · exact fun i j => r.linear hw hn (each i).mask (each j).mask
  · rintro v ⟨k,hk,hk'⟩
    exact Combo.tends hk (hn.mono hk') (disk_mask ..) (fun n => (each n).mask)
      S.halo_top S.tends_halo

lemma wide {a b : ℝ} (hab : a < b) (hwid : b - a ≤ w) :
    (r.probes w hw).Sold (r.showAt (diskImage a b)) (bill L (min 1 (b-a)) a b) := by
  let d := min 1 (b-a)
  have hd : 0 < d := lt_min zero_lt_one (sub_pos.mpr hab)
  have hn := narrow_Icc hwid
  suffices h : r.Lot hw (diskImage a b) (Icc a b) (bill L d a b) from h.sold
  apply Slice.halving (fun x z => r.Lot hw (diskImage x z) (Icc a b) (bill L d x z)) hab
  · intro S ha hb h
    exact ⟨(disk_mask ..).widen (Icc_subset_Icc ha hb),
      r.short hw S hd (min_le_left ..) h ((sub_le_sub hb ha).trans hwid)⟩
  · intro x m z _ hxm hmz _ h g
    rw [show bill L d x z = bill L d x m + bill L d m z by unfold bill; ring,
      ← disk_add hxm.le hmz.le]
    exact r.plus hw hn h g

omit [PictureAPI] [TradingAPI] [PadAPI] in
lemma loc_lon (v) (x : State D.W.gen A) :
    lon (D.W.sun v x) = lon x := by
  have h (t : ℝ) := congrArg (· ^ 2) ((D.W.sun v).norm (warm x t))
  simp only [(D.W.sun v).map_warm, dist_warm_zero_sq] at h
  linarith [h 1, h (-1)]

include r
lemma disk : Nonempty (SunDisk D emb A y q L) := by
  have choose (a b : ℝ) :
      ∃ x, ∀ (_ha : a < b) (hw : b - a ≤ log q),
        (r.probes (b-a) hw).Ships (r.showAt (diskImage a b)) (bill L (min 1 (b-a)) a b) x := by
    by_cases h : a < b ∧ b - a ≤ log q
    · obtain ⟨x,hx⟩ := r.wide h.2 h.1 le_rfl
      exact ⟨x,fun _ _ => hx⟩
    · exact ⟨0,fun ha hw => (h ⟨ha, hw⟩).elim⟩
  choose x hx using choose
  obtain ⟨v, hv⟩ := r.base
  have matchBase (a b) (ha : a < b) (hw : b - a ≤ log q) :
      D.W.sun v (x a b) = (r.cel v).still (diskImage a b) 1 := by
    simpa only [one_dilate, showAt] using (hx a b ha hw).at_probe v ⟨q,hv,hw⟩ zero_le_one
  refine ⟨x, ?_, ?_, fun ha hw => (hx _ _ ha hw).cost, ?_, ?_⟩

  · intro a b ha hw
    rw [← (D.W.sun v).norm, matchBase _ _ ha hw]
    exact Combo.disk_norm hv ha.le hw
  · intro a b ha hw
    rw [← loc_lon v, matchBase _ _ ha hw]
    exact Combo.disk_lon hv ha.le hw
  · intro a b c ha hb hw
    have ab : b - a ≤ c - a := by linarith
    have bc : c - b ≤ c - a := by linarith
    have h := r.add hw (narrow_Icc (le_refl (c - a)))
      ((disk_mask a b).widen (Icc_subset_Icc_right hb.le))
      ((disk_mask b c).widen (Icc_subset_Icc_left ha.le))
      ((hx a b ha (ab.trans hw)).restrict _ (r.probes_mono _ hw ab))
      ((hx b c hb (bc.trans hw)).restrict _ (r.probes_mono _ hw bc))
    rw [disk_add ha.le hb.le] at h
    exact (TradingAPI.ok _ _ D.W).unique (hx a c (ha.trans hb) hw) h
  · intro a b ha hw u hu k hy hk t ht
    rw [← r.local_still u hu]
    exact (hx a b ha hw).at_probe u ⟨_,r.local_hit u hu hy,hk⟩ ht

end Roll

public theorem daybreakAPI [PictureAPI] [TradingAPI] [PadAPI] : DaybreakAPI where
  disk r := r.disk

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
