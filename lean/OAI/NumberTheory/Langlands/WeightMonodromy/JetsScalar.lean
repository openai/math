module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Mesh.Sketch
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Slide
import OAI.ArithmeticGeometry.Langlands.MatchingDepthBounds

/-!
# Scalar slot calculus on a strip

Values over A_inf tensor the full integer ring. Along any frame on
a strip of log-width L, we can compute fibres for "playable" scalars
(elements eligible for a complement). The p-adic tower needs only
finite depth, and the answers live as voxels. We usually observe them
at the integer mic, enough to capture the length.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open ArithmeticGeometry.Langlands

open AinfOrder

variable {p : ℕ} [Fact p.Prime] {K : GField}
local notation "T" => AinfOrder p K

/-- Eligible scalar. -/
def Playable (x : T) : Prop :=
  ∀ r : ℚ, ∃ n : ℕ, (p : T)^n ∈ boxSlice p x r

namespace Playable

variable {x y : AinfOrder p K}

lemma of_dvd (h : Playable y) (le : x ∣ y) : Playable x :=
  fun r => let ⟨n,hn⟩ := h r; ⟨n, boxSlice_mono p le le_rfl hn⟩

lemma nat_p (p : ℕ) [Fact p.Prime] (K : GField) :
    Playable (p : AinfOrder p K) :=
  fun r => ⟨1, by rw [pow_one]; exact boxSlice_left p _ _⟩

lemma one (p : ℕ) [Fact p.Prime] (K : GField) :
    Playable (1 : AinfOrder p K) :=
  (nat_p p K).of_dvd (one_dvd _)

lemma mul (hx : Playable x) (hy : Playable y) : Playable (x*y) := by
  intro r
  obtain ⟨m,hm⟩ := hx r
  obtain ⟨n,hn⟩ := hy r
  refine ⟨m+n, ?_⟩
  rw [pow_add]
  rw [boxSlice, boxPair_comm] at hm hn ⊢
  exact boxPair_mul_mul hm hn

lemma pow (hx : Playable x) (n : ℕ) : Playable (x^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one p K
  | succ _ ih => rw [pow_succ]; exact ih.mul hx

lemma prod {ι : Type*} (s : Finset ι) (f : ι → T) (h : ∀ i ∈ s, Playable (f i)) :
    Playable (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one p K
  | insert a s ha ih =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert ha]
    exact h.1.mul (ih h.2)

lemma of_p {d : ℚ} (hd : 0 < d) (h : (p : T) ∈ boxSlice p x d) : Playable x := by
  intro r
  obtain ⟨n,hn⟩ := exists_nat_gt (r/d)
  refine ⟨n, boxSlice_mono p (dvd_refl x) ((div_lt_iff₀ hd).mp hn).le ?_⟩
  clear hn
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul, boxSlice_of_nonpos p x le_rfl]
    trivial
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul,
      boxSlice, boxScale_add _ _ (by positivity) hd.le]
    exact boxPair_mul_mul ih h

lemma branch [BoxBranchAPI] (σ : K →+* Cp p) (j) : Playable (branch p σ j) :=
  of_p (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) (BoxBranchAPI.branch σ j).match_p.mem

end Playable

open MT Analysis.Langlands.Square Vox MeasureTheory Mesh

variable {f g : Image} {mode : Mode}

namespace Strip

section
omit [Fact p.Prime]

lemma shift (hf : Strip p f) (t : ℝ) : Strip p (slide t f) :=
  let ⟨_,n,b⟩ := hf.band; ⟨hf.slide t, _, n.translate t, b.slide t⟩

lemma peel (hf : Strip p f) {t} (ht : 0 ≤ t) : Strip p (peel t f) :=
  hf.smaller (hf.toFrame.peel ht) (hf.peel_le ht)

lemma zero (p : ℕ) : Strip p 0 := ⟨frame_zero, ∅, ⟨0,Set.empty_subset _⟩, inBand_zero _⟩

end

lemma spend (hf : Strip p f) (mode) {d : ℝ} (hd : 0 ≤ d) : Strip p (spend mode p d f) := by
  have h := mul_nonneg hd (L_pos p).le
  cases mode with
  | base => exact hf.smaller (hf.fade h) (hf.fade_le h)
  | zoom => rw [MT.spend]; split; assumption; exact zero p

end Strip

/-- Under a positive scale. In zoom, every positive scale is enough. -/
structure Shade (mode : Mode) (p : ℕ) (f : Image) (r : ℚ) : Prop where
  pos : 0 < r
  budget : mode = .base → EnergyLE f (r * L p)

omit [Fact p.Prime] in
lemma Shade.spend {r} (h : Shade mode p f r) : spend mode p r f =ᵐ[rays] 0 := by
  cases mode with
  | base => exact (h.budget rfl).fade_eq
  | zoom => rw [MT.spend, ite_eq_right (by exact_mod_cast h.pos.ne')]

lemma shade_exists (hf : Frame f) (mode) (p : ℕ) [Fact p.Prime] : ∃ r, Shade mode p f r := by
  obtain ⟨m,h0,hm⟩ := hf.energy_bound
  obtain ⟨r,hr⟩ := exists_rat_gt (m / L p)
  refine ⟨r, ?_, fun _ => hm.mono (fun _ hx => hx.trans ((div_lt_iff₀ (L_pos p)).mp hr).le)⟩
  exact_mod_cast (div_nonneg h0 (L_pos p).le).trans_lt hr

namespace Reed

open scoped Echo.Console

variable {B : Bank} {O : Optic B p mode} (R : Reed O) [Echo.Console B]
variable {x y a : AinfOrder p K} {r : ℚ} {n : ℕ}

lemma shade_kill (K : GField) (hf : Frame f) (h : Shade mode p f r) (m) :
    boxScale p _ r ∈ (R.level K f m).ann := by
  rw [mem_ann, boxScale, level, R.sea_spend K hf m h.pos,
    ← (R.wall K m).congr frame_zero h.spend.symm, (R.wall K m).zero]

lemma back (hf : Frame f) (h : Shade mode p f r)
    (le : boxScale p _ r ∣ x*a - (p:T)^n) : Back (p:T) (R.level K f) x n a :=
  fun _ => Ideal.mem_of_dvd _ le (R.shade_kill K hf h _)

lemma back_exists (hf : Frame f) (h : Shade mode p f r)
    (mem : (p:T)^n ∈ boxSlice p x r) : ∃ a, Back (p:T) (R.level K f) x n a := by
  obtain ⟨a,b,e⟩ := mem_boxPair.mp mem
  refine ⟨a,R.back hf h ⟨-b,?_⟩⟩
  rw [← e]; ring

lemma clef_frame (hf : Frame f) (hx : Playable x) : Clef (p:T) (R.level K f) x :=
  let ⟨r,h⟩ := shade_exists hf mode p
  let ⟨n,m⟩ := hx r
  ⟨n, R.back_exists hf h m⟩

lemma clef (hf : Strip p f) (hx : Playable x) : Clef (p:T) (R.level K f) x :=
  R.clef_frame hf.toFrame hx

lemma wet (hf : Strip p f) (hx : Playable x) : Wet (R.level K f) (R.slot K f x) :=
  (R.well K hf).wet (R.clef hf hx)

lemma slot_stable (hf : Strip p f) (hx : Playable x) : (R.slot K f x).Stable :=
  (R.well K hf).stable_fibre (R.clef hf hx)

lemma slot_kill (hf : Strip p f) (hx : Playable x) : x ∈ (R.slot K f x).ann :=
  (R.well K hf).killed (R.clef hf hx)

lemma slice_ann (hf : Strip p f) (hx : Playable x) (h : Shade mode p f r) :
    boxSlice p x r ≤ (R.slot K f x).ann :=
  (boxPair_le _).mpr
    ⟨R.slot_kill hf hx, (R.wet hf hx).mem_ann (R.shade_kill K hf.toFrame h)⟩

lemma slot_dvd (hf : Strip p f) (hy : Playable y) (d : x ∣ y) :
    R.slot K f x ≤ R.slot K f y :=
  (R.well K hf).upper (R.clef hf hy) (R.wet hf (hy.of_dvd d))
    (Ideal.mem_of_dvd _ d (R.slot_kill hf (hy.of_dvd d)))

lemma slot_assoc (hf : Strip p f) (hx : Playable x) (e : Associated x y) :
    R.slot K f x = R.slot K f y :=
  le_antisymm (R.slot_dvd hf (hx.of_dvd e.symm.dvd) e.dvd) (R.slot_dvd hf hx e.symm.dvd)

lemma slot_slice (hf : Strip p f) (hx : Playable x) (hy : Playable y) (h : Shade mode p f r)
    (m : y ∈ boxSlice p x r) : R.slot K f x ≤ R.slot K f y :=
  (R.well K hf).upper (R.clef hf hy) (R.wet hf hx) (R.slice_ann hf hx h m)

lemma slot_slice_eq (hf : Strip p f) (hx : Playable x) (hy : Playable y) (h : Shade mode p f r)
    (e : boxSlice p x r = boxSlice p y r) : R.slot K f x = R.slot K f y := by
  apply le_antisymm
  · apply R.slot_slice hf hx hy h; rw [e]; exact boxSlice_left p _ _
  · apply R.slot_slice hf hy hx h; rw [← e]; exact boxSlice_left p _ _

lemma slot_one (K : GField) (hf : Strip p f) : R.slot K f 1 = ⊥ :=
  (R.well K hf).one

lemma slot_p (K : GField) (hf : Strip p f) (n) : R.slot K f (p^n) = R.sea K n f :=
  (R.well K hf).pow_p n

lemma level_mono (K : GField) (hf : Frame f) (hg : Frame g) (le : f ≤ᵐ[rays] g) :
    R.level K f ≤ R.level K g :=
  fun n => (R.wall K n).mono hf hg le

lemma slot_mono (hx : Playable x) (hf : Strip p f) (hg : Strip p g)
    (le : f ≤ᵐ[rays] g) : R.slot K f x ≤ R.slot K g x :=
  (R.well K hg).mono_fibre (R.clef hg hx) (R.well K hf)
    (R.level_mono K hf.toFrame hg.toFrame le)

lemma slot_congr (hf : Frame f) (e : f =ᵐ[rays] g) (x : T) :
    R.slot K f x = R.slot K g x :=
  congrArg (fibre · x) (funext fun n => (R.wall K n).congr hf e)

lemma slot_sup (hx : Playable x) (hf : Strip p f) (hg : Strip p g)
    (hs : Strip p (f ⊔ g)) :
    R.slot K (f ⊔ g) x = R.slot K f x ⊔ R.slot K g x :=
  (R.well K hs).sup_fibre (R.well K hf) (R.well K hg)
    (fun n => (R.wall K n).sup hf.toFrame hg.toFrame) (R.clef hs hx)

lemma slot_zero (hx : Playable x) : R.slot K 0 x = ⊥ :=
  let ⟨n,h⟩ := R.wet (.zero p) hx; le_bot_iff.mp (h.trans_eq (R.wall K n).zero)

lemma slot_drop (hf : Strip p f) (hx : Playable x) {t} (ht : 0 ≤ t) :
    (R.slot K f x).drop t = R.slot K (peel t f) x :=
  (R.well K hf).drop_fibre (R.well K (hf.peel ht))
    (R.level_mono K (hf.peel ht).toFrame hf.toFrame (hf.peel_le ht))
    (R.clef hf hx) (fun n => (R.wall K n).drop hf.toFrame ht)

lemma listen_trim (hf : Strip p f) (hx : Playable x) (hg : Frame g)
    {t} (ht : 0 ≤ t) (e : ∀ᵐ z ∂rays, g z = min (f z) t) :
    (R.listenAt K x f).trim t = R.listenAt K x g :=
  have le : g ≤ᵐ[rays] f := e.mono fun _ h => h.trans_le (min_le_left ..)
  ((R.well K hf).trim (R.well K (hf.smaller hg le)) (R.level_mono K hg hf.toFrame le)
    (R.clef hf hx) ht (fun n => (R.wall K n).trim hf.toFrame hg ht e
      (hf.peel ht).toFrame (R.sea_seen K hf n))).symm

lemma listen_drop (hf : Strip p f) (hx : Playable x) {t} (ht : 0 ≤ t) :
    (R.listenAt K x f).drop t = R.listenAt K x (peel t f) := by
  rw [listenAt, ← run_drop _ _ ht, R.slot_drop hf hx ht]; rfl

lemma slot_spend (hf : Strip p f) (hx : Playable x) (hr : 0 ≤ r) :
    boxScale p T r • R.slot K f x = R.slot K (MT.spend mode p r f) x := by
  rcases hr.eq_or_lt with h | h
  · subst r
    rw [boxScale_zero, one_smul, Rat.cast_zero]
    apply R.slot_congr hf.toFrame
    cases mode
    · simpa [MT.spend] using hf.fade0.symm
    · simp [MT.spend]
  exact (R.well K hf).acts_fibre (R.well K (hf.spend mode (by exact_mod_cast hr)))
    (R.clef hf hx) (fun n => R.sea_spend K hf.toFrame n h)

lemma slot_pair (hf : Strip p f) (hx : Playable x) (m : a ∈ boxPair x y) :
    a • R.slot K f x ≤ y • R.slot K f x :=
  (R.slot_stable hf hx).span
    (by simpa using (mem_ann.mp (R.slot_kill hf hx)).trans_le
          (bot_le (a := y • R.slot K f x))) m

lemma slot_match (hf : Strip p f) (hx : Playable x) (m : BoxMatch p x y r) :
    y • R.slot K f x = R.slot K (MT.spend mode p r f) x := by
  rw [← R.slot_spend hf hx m.nonneg]
  exact le_antisymm (R.slot_pair hf hx m.mem) (R.slot_pair hf hx m.scale)

lemma slot_mul (hf : Strip p f) (hx : Playable x) (hy : Playable y) :
    x • R.slot K f (x*y) = R.slot K f y :=
  (R.well K hf).act_fibre (R.clef hf (hx.mul hy))

lemma len_mul (hf : Strip p f) (hx : Playable x) (hy : Playable y) :
    (R.listenAt K (x*y) f).len = (R.listenAt K x f).len + (R.listenAt K y f).len :=
  (R.well K hf).fibre_mul (R.clef hf (hx.mul hy))

open NumberField

lemma transfer {E : GField} {z : AinfOrder p E} (u : T →+* AinfOrder p E)
    (τ : 𝓞 K →+ 𝓞 E) (he : (mic p E).comp τ = u.toAddMonoidHom.comp (mic p K))
    (hf : Strip p f) (hg : Strip p g)
    (hs : ∀ n, (R.level E g n).pull u.toAddMonoidHom ≤ R.level K f n)
    (hx : Playable x) (hz : Playable z) (hd : z ∣ u x) :
    (R.listenAt E z g).pull τ ≤ R.listenAt K x f := by
  have l : (R.slot E g z).pull u.toAddMonoidHom ≤ R.slot K f x := by
    apply (R.well K hf).upper (R.clef hf hx)
    · obtain ⟨n,h⟩ := R.wet hg hz
      exact ⟨n,(pull_mono _ h).trans (hs n)⟩
    · have h : u x • R.slot E g z = ⊥ := mem_ann.mp
        (Ideal.mem_of_dvd _ hd (R.slot_kill hg hz))
      have e : u.toAddMonoidHom.comp (.mulLeft x) =
          (AddMonoidHom.mulLeft (u x)).comp u.toAddMonoidHom :=
        DFunLike.ext _ _ fun a => map_mul u x a
      rw [mem_ann, acts, ← pull_comp, e, pull_comp, ← acts, h, pull_bot]
  rw [listenAt, ← Vox.comp, he]
  exact l _

lemma extension_le {E : GField} {z : AinfOrder p E} (σ : K →+* E)
    (hf : Strip p f) (hx : Playable x) (hz : Playable z) (hd : z ∣ AinfOrder.map p σ x) :
    (R.listenAt E z f).pull (RingOfIntegers.mapRingHom σ).toAddMonoidHom ≤ R.listenAt K x f :=
  R.transfer (AinfOrder.map p σ).toRingHom _
    (DFunLike.ext _ _ fun _ => (map_right ..).symm) hf hf
    (R.pipe K (AinfOrder.map p σ).toLinearMap hf.toFrame) hx hz hd

lemma slide_le (hf : Strip p f) (j : ℤ) (hx : Playable x) (hy : Playable y)
    (hd : y ∣ phi p K j x) :
    R.listenAt K y f ≤ R.listenAt K x (MT.slide (j * L p) f) := by
  have h := R.transfer (phi p K j).toRingHom (.id _)
    (DFunLike.ext _ _ fun _ => (phi_right ..).symm) (hf.shift (j * L p)) hf
    (fun n => (R.sea_slide K hf.toFrame n j).ge) hx hy hd
  simpa using h

lemma listen_slide (hf : Strip p f) (j : ℤ) (hx : Playable x) (hy : Playable y)
    (he : Associated (phi p K j x) y) :
    R.listenAt K x (MT.slide (j * L p) f) = R.listenAt K y f := by
  refine le_antisymm ?_ (R.slide_le hf j hx hy he.symm.dvd)
  have d : x ∣ phi p K (-j) y := by
    rw [phi_neg]
    simpa using map_dvd (phi p K j).symm he.dvd
  have h := R.slide_le (hf.shift (j * L p)) _ hy hx d
  rwa [slide_slide, Int.cast_neg, neg_mul, neg_add_cancel, slide_zero] at h

omit [Echo.Console B] in
lemma listen_pull (x : T) (f) (a : 𝓞 K) :
    (R.listenAt K x f).pull (.mulLeft a) =
      (mic p K a • R.slot K f x).run (mic p K) := by
  rw [listenAt, ← Vox.comp, run_act]
  congr 1
  exact DFunLike.ext _ _ fun _ => map_mul (algebraMap _ _) _ _

lemma listen_stable (hf : Strip p f) (hx : Playable x) (a : 𝓞 K) :
    (R.listenAt K x f).pull (.mulLeft a) ≤ R.listenAt K x f := by
  rw [R.listen_pull]
  exact R.slot_stable hf hx _ _

lemma listen_fits {D : Type} [AddCommGroup D] [Finite D] {j : 𝓞 K →+ D}
    (hj : Function.Surjective j)
    (h : ∀ a, j a = 0 → mic p K a ∈ (R.slot K f x).ann) :
    (R.listenAt K x f).Fits j := by
  classical
  rw [Echo.Caliper.fits hj]
  intro X y g hg
  let := Fintype.ofFinite X
  suffices ∀ s : Finset X, (R.listenAt K x f).Reads y (fun i => if i ∈ s then g i else 0) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (R.listenAt K x f).reads_const (x := y) 0
  | insert i s hi ih =>
    have r : ((R.listenAt K x f).pull (.mulLeft (g i))).Reads y
        (fun k => if k = i then 1 else 0) := by
      rw [R.listen_pull, mem_ann.mp (h _ (hg i)), run_bot]
      exact Echo.reads_bot
    rw [Echo.reads_pull] at r
    convert r.add ih using 1
    funext k
    by_cases h : k = i <;> simp [h,hi]

end Reed
end OAI.NumberTheory.Langlands.WeightMonodromy
