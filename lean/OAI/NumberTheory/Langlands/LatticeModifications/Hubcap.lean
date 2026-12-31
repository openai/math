module

public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon

/-!
# Installing a hub

To pose a yaw job to itself we want to add a fresh color representing
the leg speeds. This leaves the physics of all badges in the job
unchanged. Auxiliary speeds need not be represented (auxiliary clocks
have advance constraints and no leg shifts).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter Supply
open scoped _root_.Topology

lemma ClockData.Native.hubcap {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    {p : ℕ} {l : List Leg} {w : c.Panel → ℝ}
    (h : c.Native p l w) (hp : 0 < p) :
    ∃ x, c.Strict l x ∧ c.Spread (Real.log p) x ∧
      ∀ i, c.speed x (.inl i) = w (.inl i) := by
  let t : c.Panel → ℝ := Sum.elim (fun i => -Real.log (w (.inl i))) (fun _ => 1/4)
  let x (e : ℝ) : c.Color := fun j =>
    t j.1 + ((j.2.val : ℝ) - (c.onsetIdx j.1).val) * e
  have lim i j : Tendsto (fun e => c.time (x e) i j) (𝓝[>] 0) (𝓝 (t i)) := by
    unfold time
    dsimp [x]
    simpa only [id_eq,mul_zero,add_zero] using
      ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        (s := Set.Ioi (0:ℝ)) (a := 0)).const_mul
          ((j.val:ℝ) - (c.onsetIdx i).val)).const_add (t i)
  have ord : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i i', w (.inl i') < w (.inl i) → c.Before (x e) i i' := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun i' => ?_
    by_cases b : w (.inl i') < w (.inl i)
    · simp only [b, forall_const]
      exact eventually_all.mpr fun j => eventually_all.mpr fun j' =>
        (lim _ j).eventually_lt (lim _ j') (neg_lt_neg (Real.log_lt_log (h.pos _) b))
    · exact Eventually.of_forall fun _ k => (b k).elim
  have sp : ∀ᶠ e in 𝓝[>] (0:ℝ), c.Spread (Real.log p) (x e) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun i' => eventually_all.mpr fun j' =>
        ((lim _ j).sub (lim _ j')).eventually (gt_mem_nhds ?_)
    change -Real.log _ - -Real.log _ < _
    have b := Real.log_lt_log (h.pos _) (h.ratio i i')
    rw [Real.log_mul (by positivity) (h.pos _).ne'] at b
    linarith
  have band : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i j k,
      c.time (x e) (.inl i) j - c.time (x e) (.inl i) k < c.band :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_all.mpr fun _ =>
      ((lim _ _).sub (lim _ _)).eventually (gt_mem_nhds (by simpa using c.band_pos))
  have aux : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i j, c.time (x e) (.inr i) j ∈ Set.Ioo 0 (1/2) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (lim _ _).eventually (isOpen_Ioo.mem_nhds ?_)
    change 0 < (1:ℝ)/4 ∧ (1:ℝ)/4 < 1/2
    norm_num
  obtain ⟨e,he,ord',sp',band',aux'⟩ := ((show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from
    self_mem_nhdsWithin).and (ord.and (sp.and (band.and aux)))).exists
  refine ⟨x e, ⟨⟨?_,band',?_⟩, h.pairwise.imp (ord' _ _)⟩, sp', fun i => ?_⟩
  · intro i j k jk
    exact add_lt_add_right (mul_lt_mul_of_pos_right
      (sub_lt_sub_right (Nat.cast_lt.mpr jk) _) he) _
  · intro i
    linarith only [(aux' i (0 : Fin 2)).1, (aux' i (1 : Fin 2)).2, c.auxCap.property]
  simp [speed,len,onset,x,t,Real.exp_neg,Real.exp_log (h.pos _)]

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Terrain

variable {I : Type} {U : UFrame I} {T : I → Terrain l y}
  {t : Terrain l y} {b : Col} {x : S.clock.Color} {g : Face}

def peg (b : Col) (x : S.clock.Color) (t : Terrain l y) : Terrain l y :=
  { t with
    side := Function.update t.side b false
    colors := Function.update t.colors b x }

lemma peg_speed (t : Terrain l y) (b : Col) (x : S.clock.Color) :
    S.clock.speed ((t.peg b x).colors b) = S.clock.speed x := by simp [peg]

lemma peg_color (t : Terrain l y) (x : S.clock.Color) {c : Col} (h : c ≠ b) :
    (t.peg b x).colors c = t.colors c :=
  Function.update_of_ne h ..

lemma peg_side (t : Terrain l y) (x : S.clock.Color) {c : Col} (h : c ≠ b) :
    (t.peg b x).side c = t.side c :=
  Function.update_of_ne h ..

lemma slots_insert (hs : b.1 ∈ g.slots) : (insert b g : Face).slots = g.slots := by
  simpa [Face.slots] using hs

lemma Legal.peg (h : Legal g t) (hs : b.1 ∈ g.slots)
    (hx : S.clock.Strict ((y b.1).order false) x) (sp : S.clock.Spread (Real.log p) x) :
    Legal (insert b g) (t.peg b x) where
  legal := by rw [slots_insert hs]; exact h.legal
  standard := by rw [slots_insert hs]; exact h.standard
  chamber c hc := by
    by_cases e : c = b
    · simpa [Terrain.peg,e] using And.intro hx sp
    · rw [peg_color _ _ e, peg_side _ _ e]
      exact h.chamber c (by simpa [e] using hc)

lemma Climate.peg (h : Climate U g T t) (hs : b.1 ∈ g.slots)
    (hx : S.clock.Strict ((y b.1).order false) x) (sp : S.clock.Spread (Real.log p) x) :
    Climate U (insert b g) (fun i => (T i).peg b x) (t.peg b x) where
  toLegal := h.toLegal.peg hs hx sp
  venue := by rw [slots_insert hs]; exact h.venue
  side c hc := by
    by_cases e : c = b
    · simp [e,Terrain.peg]
    · simpa only [peg_side _ _ e] using h.side c (by simpa [e] using hc)
  colors c hc := by
    by_cases e : c = b
    · simp [e,Terrain.peg]
    · simpa only [peg_color _ _ e] using h.colors c (by simpa [e] using hc)

lemma Fits.peg (h : Fits g t) (hs : b.1 ∈ g.slots)
    (hx : S.clock.Strict ((y b.1).order false) x) (sp : S.clock.Spread (Real.log p) x) :
    Fits (insert b g) (t.peg b x) where
  legal := h.legal.peg hs hx sp
  openQ := by rw [slots_insert hs]; exact h.openQ
  dividedQ := by rw [slots_insert hs]; exact h.dividedQ

private lemma offpeg {A : Badges} (h : b ∉ A.face) {d} (hd : d ∈ A) : d.col ≠ b :=
  ne_of_mem_of_not_mem (Finset.mem_image_of_mem _ hd) h

lemma peg_unit (t : Terrain l y) {A : Badges} (h : b ∉ A.face) (x : S.clock.Color) (q m n) :
    A.unit q (t.peg b x).sched m n = A.unit q t.sched m n := by
  have e (d : Badge) (hd : d ∈ A) :
      (t.peg b x).sched.ratio d = t.sched.ratio d := by
    simp [Schedule.ratio,peg_color t x (offpeg h hd)]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold Gears.unit
  split
  · congr 3
    exact Finset.sup'_congr _ rfl fun d hd => by
      simp only [e d (Badges.mem_atSlot.mp hd).1]
  · rfl

end Terrain

namespace Terrain

variable [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop} {I : Type}
  (o : Point.Beacon B I) {l : S.Scope o.p}
  {U : UFrame I} {T : I → Terrain l y}
  {t : Terrain l y} {b : Col} (x : S.clock.Color)
  {A : Badges} {z : I → Badge → ℕ}

private lemma signal_peg (i : I) {Z : Finset ℕ} (P : t.venue.Pose Z)
    (w : Sigil) (h : w.1.col ≠ b) (m n a) :
    (o.vox i).signalCut m n a (t.peg b x).sched P w = (o.vox i).signalCut m n a t.sched P w := by
  unfold Vox.signalCut
  split
  · refine congrArg (fun songs => (o.vox i).chip (m w.1) (a.bits w.1) songs 0) ?_
    funext j
    simp only [Venue.Pose.songs, Venue.Pose.site, sched, peg_color _ _ h]
    rw [peg_side _ _ h]
  · rfl

lemma peg_cap (h : b ∉ A.face) :
    o.cap (fun i => (T i).peg b x) (t.peg b x) z A = o.cap T t z A := by
  unfold Point.Beacon.cap Station.capsule
  erw [Capsule.mk.injEq]
  refine ⟨rfl, heq_of_eq ?_,rfl, ?_⟩
  · funext i P
    refine (o.vox i).weave.tuck_congr _ _ _ fun w hw => ?_
    have hd : w.1 ∈ A := by
      obtain ⟨_,ha,rfl⟩ := Finset.mem_image.mp hw
      exact ha
    exact signal_peg o (t := T i) x i P w (offpeg h hd) ..
  · funext i
    rw [Reserve.top_unit, Reserve.top_unit]
    exact peg_unit _ h x ..

variable [Serre.Available.{0}] {D : Daylight S}

def Anchored {l : S.Scope p} (U : UFrame I) (T : I → Terrain l y) (t : Terrain l y)
    (A : Badges) {j} (f : Fleck (fun i => (T i).venue) j) : Prop :=
  ∃ b : Col, b.1 = j ∧
    (∀ i, S.clock.speed (t.colors b) (.inl i) = f.blot.w (.inl i)) ∧
    Climate U (insert b A.face) T t ∧ Fits (insert b A.face) t

lemma settle_unpeg {a j} {f : Fleck (fun i => (T i).venue) j}
    (settle : ∀ {T' : I → Terrain l y} {t'} {f' : Fleck (fun i => (T' i).venue) j},
      D.Morn U T' t' z A f' a → Anchored U T' t' A f' →
      ∃ hc : (o.cap T' t' z A).Valid U, (o.lease T' t' z A f').Settled hc a)
    (m : D.Morn U T t z A f a) (fit : Fits A.face t) :
    ∃ hc : (o.cap T t z A).Valid U, (o.lease T t z A f).Settled hc a := by
  obtain ⟨x,hx,sp,eq⟩ := m.native.hubcap o.p.2.pos
  obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset (A.face.image Prod.snd)
  let b := (j,n)
  have hb : b ∉ A.face := fun k => hn (Finset.mem_image_of_mem _ k)
  have hs : b.1 ∈ A.face.slots := by
    rw [Face.slots,Badges.face,Finset.image_image]
    exact m.slot_mem
  let T' i := (T i).peg b x
  let t' := t.peg b x
  have clim := m.climate.peg hs hx sp
  have m' : D.Morn U T' t' z A f a :=
    { m with
      climate := clim.mono (Finset.subset_insert _ _)
      lets := by
        obtain ⟨u,K,R,c,k,inK,h⟩ := m.lets
        refine ⟨u,K,R,c,k,fun d hd => ?_, h⟩
        change (t.peg b x).colors _ ∈ _
        rw [peg_color _ _ (offpeg hb hd)]
        exact inK d hd }
  have at' (i) : S.clock.speed (t'.colors b) (.inl i) = f.blot.w (.inl i) := by
    rw [show t' = t.peg b x from rfl, peg_speed t b x, eq]
  have h := settle m' ⟨b,rfl,at',clim,fit.peg hs hx sp⟩
  change ∃ hc, ((land T t z).lease A f (o.cap T' t' z A)).Settled (U := U) hc a at h
  rw [show o.cap T' t' z A = _ from peg_cap o x hb] at h
  exact h

end Terrain
end OAI.NumberTheory.Langlands.LatticeModifications
