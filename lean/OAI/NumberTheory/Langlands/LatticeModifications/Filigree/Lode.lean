module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Fjord
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Grant

/-!
Bill accounting in width-one snapshots.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Filigree

open CategoryTheory.Langlands

section
variable {α : Type*} [Lattice α] [OrderBot α] [Ranked α] [Lowers α]

lemma clip_rank (x : α) (s : ℝ) :
    clip x ⊥ s = rk x - rk (lower s x) := by simp [clip,gap]

lemma clip_squeeze (rb : rk (⊥ : α) = 0)
    {I : Type*} (S : Finset I) (x : I → α) (z : α)
    {W T : ℝ} (hw : 0 < W) (ht : W < T)
    (h : ∀ i ∈ S, lower W (x i) = ⊥ ∧ x i ≤ lower (T-W) z) :
    rk (S.sup x) ≤ W * (clip z ⊥ T / T) := by
  classical
  have nil : lower W (S.sup x) = ⊥ := by
    induction S using Finset.induction_on with
    | empty => simp [lower_bot]
    | @insert i S _ ih =>
      rw [Finset.sup_insert,Lowers.lower_sup,
        (h i (Finset.mem_insert_self ..)).1,bot_sup_eq]
      exact ih fun j hj => h j (Finset.mem_insert_of_mem hj)
  have cmp := clip_mono_left
    (Finset.sup_le (f := x) fun i hi => (h i hi).2) ⊥ W
  rw [clip_rank,nil,rb,sub_zero,clip_rank,
    ← Lowers.lower_add hw.le (sub_nonneg.mpr ht.le), add_sub_cancel] at cmp
  refine cmp.trans ?_
  have anti := clip_div_anti z ⊥ (sub_pos.mpr ht) (sub_le_self _ hw.le)
  rw [div_le_div_iff₀ (hw.trans ht) (sub_pos.mpr ht),clip_rank,clip_rank] at anti
  rw [clip_rank, ← mul_div_assoc, le_div_iff₀ (hw.trans ht)]
  linarith

end


open Filter KH

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {w : Dose o l} {g : Rise l Unit} {j : ℕ}

open scoped Ac _root_.Topology

omit [VelocityKit] [Serre.Available] in
private lemma genTail_sup {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {A : FB C} {d r : ℝ} (h : r ≤ d) {M : Type} (s : Finset M) (Y : M → Sb (gen C A)) :
    rk (s.sup fun m => genTail d r (Y m)) = rk (s.sup fun m => genRed r (Y m)) := by
  classical
  have : (s.sup fun m => genTail d r (Y m)) =
      (up A h).push (s.sup fun m => genRed r (Y m)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert _ _ _ ih =>
      rw [Finset.sup_insert,Finset.sup_insert,Mor.push_sup,ih,genTail_of_le h]
  rw [this]
  exact (len C).sb_push_monic (monic_up A h) _

def Dose.Speed (w : Dose o l) (k : w.Cuts) (r : ℝ) :=
  Tendsto (fun i => rk (k i) / w.unit i) w.U.f (𝓝 r)

def Dose.Quick (w : Dose o l) (k : w.Cuts) := ∃ r, w.Speed k r

omit [Serre.Available] in
lemma Dose.cap_unit (w : Dose o l) : w.cap.unit = w.unit :=
  funext fun _ => Terrain.prize_unit ..

omit [Serre.Available] in
lemma Dose.unit_pos (w : Dose o l) (i) : 0 < w.unit i := by rw [← w.cap_unit]; exact w.cap.unit_pos i

namespace Trip

variable (t : Trip w g j)

abbrev lens := w.cap.sound t.v

abbrev hull (k : w.Cuts) (u : ℝ) : t.Pic := t.lens.tube t.v.W k u

omit [Serre.Available] in
lemma rate {k : w.Cuts} {r} (h : w.Speed k r) : t.lens.Rate k r := by
  unfold Dose.Speed at h
  rw [← w.cap_unit] at h
  exact h

set_option backward.isDefEq.respectTransparency.types false in
lemma joined {M : Type} (s : Finset M) (k : M → w.Cuts) (h : ∀ m, w.Quick (k m))
    (u : ℝ) :
    Tendsto (fun i => rk (s.sup fun m => genRed u (k m i)) / w.unit i) w.U.f
      (𝓝 (rk (s.sup fun m => t.hull (k m) u))) := by
  classical
  have shots : t.lens.Shows (fun i => s.sup fun m => t.lens.tubeRaw t.v.W (k m) u i)
      (s.sup fun m => t.hull (k m) u) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sup_empty]
      exact t.lens.shows_bot
    | @insert m s _ ih =>
      simp only [Finset.sup_insert]
      obtain ⟨r,hr⟩ := h m
      exact ((t.rate hr).shows _ _).sup ih
  apply shots.tendsto.congr'
  filter_upwards [t.v.wide u] with i hi
  change rk (s.sup fun m => genTail (t.v.W i) (t.v.width i * u) (k m i)) /
    (t.v.width i * w.cap.unit i) = _
  rw [t.width_one,one_mul,one_mul,w.cap_unit]
  rw [t.width_one,one_mul] at hi
  rw [genTail_sup hi]

omit [Serre.Available] in
lemma large : t.v.Macro :=
  ⟨1,by simp, Eventually.of_forall fun i => (t.width_one i).ge⟩

end Trip

variable {a : District g}

/-- One earned stamp at a point. -/
structure Receipt (t : Trip w g j) (a : District g) (s : Sprig g) (k : w.Cuts)
    (b c : ℝ) : Prop where
  moor : t.Moor a s
  pos : 0 < b
  lt : b < c
  settles : (w.job s j).Settled t.valid c
  cert : (w.job s j).job.JetCert w.U b k

variable {t : Trip w g j} {s : Sprig g} {b c d : ℝ} {k : w.Cuts}

lemma receipt [w.U.CI] (mo : t.Moor a s) (cover : w.Covered (s.fleck w.T j) b)
    (wax : w.Wax (s.fleck w.T j) b k) :
    ∃ c, Receipt t a s k b c := by
  obtain ⟨p,_,c,h,set⟩ := cover
  exact ⟨c,mo,p,h,set, ((Terrain.pass_wax (set.redeemable ⟨p,h⟩) k).mp wax).1⟩

lemma Receipt.quick (h : Receipt t a s k b c) : w.Quick k := by
  refine ⟨(w.job s j).job.r b, ?_⟩
  unfold Dose.Speed
  rw [← w.cap_unit]
  exact h.cert.rank

lemma Receipt.encloses (h : Receipt t a s k b c) (hp : 0 < d) :
    t.crate s d b ≤ t.hull k (b*d) :=
  (h.settles.paid _ t.large hp ⟨h.pos,h.lt⟩).has.bound t.large hp h.cert

variable [w.U.CI]

lemma Receipt.paid (h : Receipt t a s k b c) (e : Bill a)
    (inc : Increasing a) {δ : ℝ} (p : 0 < δ) (lt : b+δ < c)
    (f : t.Forms e (b+δ)) :
    t.hull k (δ*e.D) ≤ t.delta e (b+δ) := by
  have above := add_pos h.pos p
  have le := h.settles.deliver t.large e.dp lt h.pos
    (le_add_of_nonneg_right p.le) h.cert
  rw [add_sub_cancel_left] at le
  exact le.trans (f.above above.le inc h.moor ⟨e.dp,le_rfl⟩
    (h.settles.paid _ t.large e.dp ⟨above,lt⟩).has)

/-- Finite upper estimate at a crate depth, capturing even the
width-specific uncapped join. -/
lemma upper_clip {M : Type} [Fintype M] (s : M → Sprig g)
    (k : M → w.Cuts) (c : M → ℝ)
    (h : ∀ m, Receipt t a (s m) (k m) b (c m))
    (e : Bill a) (inc : Increasing a)
    {W δ : ℝ} (p : 0 < δ) (lt : ∀ m, b+δ < c m)
    (hw : 0 < W) (long : W < δ * e.D)
    (f : t.Forms e (b+δ)) :
    rk (Finset.univ.sup fun m => t.hull (k m) W) ≤
      W * (clip (t.delta e (b+δ)) ⊥ (δ * e.D) / (δ * e.D)) := by
  refine clip_squeeze Snapshot.rk_bot _ _ _ hw long (fun m _ => ?_)
  obtain ⟨_,r⟩ := (h m).quick
  constructor
  · exact ((t.rate r).lower_tube (t.v.wide W) hw.le).trans
      ((t.rate r).tube_nonpos _ (by simp))
  · have lower := (t.rate r).lower_tube (t.v.wide (δ * e.D)) (sub_nonneg.mpr long.le)
    rw [sub_sub_cancel] at lower
    exact lower.ge.trans (lower_mono _ ((h m).paid e inc p (lt m) f))

omit [w.U.CI] [Serre.Available] in
lemma Dose.Quick.sup (v : w.Cuts) (hv : w.Quick v) (hk : w.Quick k) :
    w.Quick (fun i => v i ⊔ k i) := by
  obtain ⟨r,hr⟩ := hv
  obtain ⟨s,hs⟩ := hk
  unfold Dose.Speed at hr hs
  let f i := rk (v i ⊔ k i) / w.unit i
  have norm : Set.Icc 0 (r+s+1) ∈ w.U.ultra.map f := by
    change ∀ᶠ i in w.U.f, f i ∈ Set.Icc 0 (r+s+1)
    filter_upwards [(hr.add hs).eventually (gt_mem_nhds (lt_add_one _))] with i h
    have n1 : 0 ≤ rk (v i ⊔ k i) := (Sb.rk_bot _).ge.trans (rk_mono bot_le)
    refine ⟨div_nonneg n1 (w.unit_pos i).le, le_trans ?_ h.le⟩
    change f i ≤ _ / _ + _ / _
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (w.unit_pos i).le
    rw [← Ranked.rk_sup_add_rk_inf]
    exact le_add_of_nonneg_right ((Sb.rk_bot _).ge.trans (rk_mono bot_le))
  obtain ⟨x,-,h⟩ := isCompact_Icc.ultrafilter_le_nhds _ (le_principal_iff.mpr norm)
  exact ⟨x,h⟩

omit [w.U.CI] in
lemma hull_mono {v : w.Cuts} (t : Trip w g j) (hk : w.Quick k) (hv : w.Quick v)
    (h : ∀ᶠ i in w.U.f, k i ≤ v i) (d : ℝ) :
    t.hull k d ≤ t.hull v d := by
  obtain ⟨_,hk⟩ := hk
  obtain ⟨_,hv⟩ := hv
  apply (t.rate hk).mono (t.rate hv) (t.v.wide d)
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with i hi
  simp [gap,inf_eq_left.mpr hi]

variable {M : Type} {R : Finset M} {v : w.Cuts}

omit [w.U.CI] in
lemma receipts_collect (s : M → Sprig g)
    (hd : 0 < d) (h : ∀ m ∈ R, ∃ k c, Receipt t a (s m) k b c ∧
      ∀ᶠ i in w.U.f, k i ≤ v i) :
    ∃ K : w.Cuts, w.Quick K ∧ (∀ᶠ i in w.U.f, K i ≤ v i) ∧
      ∀ m ∈ R, t.crate (s m) d b ≤ t.hull K (b*d) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ⊥,⟨0,?_⟩, .of_forall fun _ => bot_le, by simp⟩
    simp [Dose.Speed]
  | @insert m R _ ih =>
    obtain ⟨K,q,kv,p⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨k,_,r,le⟩ := h m (Finset.mem_insert_self ..)
    have q' := Dose.Quick.sup K q r.quick
    refine ⟨_, q',(kv.and le).mono fun _ h => sup_le h.1 h.2, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h'
    · exact (r.encloses hd).trans (hull_mono t r.quick q' (.of_forall fun _ => le_sup_right) _)
    · exact (p i h').trans (hull_mono t q q' (.of_forall fun _ => le_sup_left) _)

omit [w.U.CI] in
lemma debt_bound {e : Bill a} {K : w.Cuts} (q : w.Quick K)
    (kv : ∀ᶠ i in w.U.f, K i ≤ v i)
    (x : t.Pic) (le : x ≤ t.hull K d) :
    KH.debt e.P j t.valid t.v (b • e.e) v ≤ ENNReal.ofReal (gap (t.delta e b) x) := by
  obtain ⟨_,s⟩ := q
  unfold KH.debt
  rw [Snapshot.ofReal_gap,t.delta_eq]
  apply Length.eGap_anti_right
  exact ((show x.val ≤ _ from le).trans ((t.rate s).le_gen ..)).trans
    (Sound.sub_mono _ (kv.mono fun _ h => genRed_mono _ h))

omit [w.U.CI] in
lemma hull_slope (t : Trip w g j) {x : t.Pic} {r : ℝ} (q : w.Speed k r)
    (le : x ≤ t.hull k d) {u : ℝ} (p : 0 ≤ u) :
    clip x ⊥ u ≤ u * r := by
  refine (clip_mono_left le ⊥ u).trans ?_
  rw [clip_rank]
  change rk (t.lens.tube t.v.W k d) - rk (lower u (t.lens.tube t.v.W k d)) ≤ _
  rw [(t.rate q).lower_tube (t.v.wide _) p,
    (t.rate q).length (t.v.wide _), (t.rate q).length (t.v.wide _), ← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ (t.rate q).nonneg
  rw [sub_le_iff_le_add, max_le_iff]
  exact ⟨by linarith [le_max_left (d-u) (0:ℝ)],
    add_nonneg p (le_max_right _ _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Filigree
