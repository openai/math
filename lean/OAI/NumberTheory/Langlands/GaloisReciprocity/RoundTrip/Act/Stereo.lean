module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Act.Voice

/-!
# Reading the wheel in the two-channel speaker
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Act
open ArithmeticIntersections Packet Fwd Filter
open scoped Topology Ac
variable {L : ℝ} {t : Terrain} {f : Fixture L} {v : Venue f} {D : Desk t}
variable (s : Act v D) {i : Probe.Index} {a g : Mat}


/-- Read high slot in low coordinates. -/
def tap (i : Probe.Index) (p : t.good) : (D.wheel p).Hom (s.cell i p).toRawPP :=
  (s.b.showAt.localAt p (s.Y i) s.w 0 (s.depth i p)).comp (D.turn p (-1)).toHom

lemma tap_read (i) (p : t.good) (k : ℤ) (x : D.S.pred a) :
    s.tap i p (D.read p k x) =
      s.b.showAt.ink p x (-1+k) (s.Y i) s.w 0 (s.depth i p) :=
  congrArg (s.b.showAt.localAt p (s.Y i) s.w 0 (s.depth i p)).app (D.turn_read p _ _ x)

lemma tap_rank (h : s.Live i) (p : t.good) (x : (D.wheel p).pred a) :
    rk (s.tap i p x) = s.scale i p * rk x := by
  have k := s.b.laws.length p (D.turn p (-1) x) (s.Y i) s.w (h.pos p).le
  rw [Arith.Place.len, s.b.valid.places.weight trivial, div_one, sub_zero, s.b.unit, one_mul,
    (D.turn p (-1)).rk_app, mul_comm (rk x)] at k
  exact k

def ribbon (x : D.roll.pred a) : s.Row a :=
  open Classical in
  fun i p => if hp : p ∈ t.good then s.tap i ⟨p,hp⟩ (x ⟨p,hp⟩) else ⊥

lemma ribbon_at (x : D.roll.pred a) (i) (p : t.good) :
    s.ribbon x i p = s.tap i p (x p) := dite_eq_left p.property

variable {s} (w : s.Horn)

lemma drive (x y : s.Row a)
    (h : ∀ i, s.Live i → ∀ p : t.good, p.val ∈ s.samples i → x i p = y i p) :
    w.lift.cls x = w.lift.cls y := by
  refine horn_eq w x y (fun i hi p hp => h i hi ⟨p,Probe.sample_mem hp⟩ hp)

def bridge : D.roll.Hom w.room.toRawPP where
  app x := w.lift.cls (s.ribbon x)
  app_top := by
    intro a
    rw [← w.lift.cls_top]
    refine drive w _ _ (fun i _ p _ => ?_)
    rw [ribbon_at]
    exact (s.tap i p).app_top
  app_bot := by
    intro a
    rw [← w.lift.cls_bot]
    refine drive w _ _ (fun i _ p _ => ?_)
    rw [ribbon_at]
    exact (s.tap i p).app_bot
  app_sup x y := by
    rw [← w.lift.cls_sup]
    refine drive w _ _ (fun i _ p _ => ?_)
    change _ = s.ribbon x i p ⊔ s.ribbon y i p
    simp only [ribbon_at]
    exact (s.tap i p).app_sup (x p) (y p)
  app_inf x y := by
    rw [← w.lift.cls_inf]
    refine drive w _ _ (fun i _ p _ => ?_)
    change _ = s.ribbon x i p ⊓ s.ribbon y i p
    simp only [ribbon_at]
    exact (s.tap i p).app_inf (x p) (y p)
  app_map g x := by
    rw [← w.lift.cls_map]
    refine drive w _ _ (fun i _ p _ => ?_)
    change _ = (s.cell i p).map g (s.ribbon x i p)
    simp only [ribbon_at]
    exact (s.tap i p).app_map g (x p)
  app_pre g x := by
    rw [← w.lift.cls_pre]
    refine drive w _ _ (fun i _ p _ => ?_)
    change _ = (s.cell i p).pre g (s.ribbon x i p)
    simp only [ribbon_at]
    exact (s.tap i p).app_pre g (x p)

lemma mic_ink (hi : s.Live i) (p : t.good) (hp : p.val ∈ s.samples i)
    (x : D.S.pred a) (j : ℤ) :
    (s.mic i p a).pull (s.b.showAt.ink p x j s.X s.w 0 (s.depth i p)) =
      s.tap i p (D.read p j x) := by
  have k : (s.b.showAt.ink p x).Pure .full :=
    (s.b.laws.warm.for_ink p x).toPure
  rw [s.tap_read, mic, Mor.seq_pull]
  unfold ETape.resR
  rw [k.restrict j trivial trivial (s.mid_le hp) (hi.pos p).le]
  rw [← k.cross (-1+j) trivial trivial (hi.cross hp), show -1+j+1 = j by omega]

lemma floor_sf (x : D.S.pred a) :
    w.lift.cls (s.floor (D.sf x)) = bridge w (fun p => D.read p 0 x) := by
  refine drive w _ (s.ribbon _) (fun i hi p hp => ?_)
  rw [floor, s.b.wave_sf _ _ _ _ _ p.property (hi.pos p).le, mic_ink hi p hp, ribbon_at]

lemma roof_sf (x : D.S.pred a) :
    w.lift.cls (s.roof (D.sf x)) = bridge w (fun p => D.read p 1 x) := by
  refine drive w _ (s.ribbon _) (fun i hi p hp => ?_)
  rw [roof, s.b.wave_sf _ _ _ _ _ p.property (hi.pos p).le, ribbon_at, tap_read]
  rfl

lemma ribbon_sector (z : Set t.good) (i) (p : t.good) :
    open Classical in
    s.ribbon (D.sector z a) i p = if p ∈ z then ⊤ else ⊥ := by
  rw [ribbon_at]
  unfold Desk.sector
  split
  · exact (s.tap i p).app_top
  · exact (s.tap i p).app_bot

lemma central (z : Set t.good) (x : w.room.pred a) :
    x ⊓ bridge w (D.sector z a) ⊔ x ⊓ bridge w (D.sector zᶜ a) = x := by
  obtain ⟨y,rfl⟩ := w.lift.surj x
  change _ ⊓ w.lift.cls (s.ribbon (D.sector z a)) ⊔
    _ ⊓ w.lift.cls (s.ribbon (D.sector zᶜ a)) = _
  rw [← w.lift.cls_inf, ← w.lift.cls_inf, ← w.lift.cls_sup]
  refine drive w _ _ (fun i _ p _ => ?_)
  change y i p ⊓ s.ribbon (D.sector z a) i p ⊔ y i p ⊓ s.ribbon (D.sector zᶜ a) i p = y i p
  by_cases hp : p ∈ z <;> simp [ribbon_sector,hp]

def passes {K : Type} [Lattice K] (x y z : K) := x ⊓ y ⊔ x ⊓ z = x

lemma masked (z : Set t.good) (x : s.Row a) (y g : D.roll.pred a)
    (h : ∀ i, s.Live i → ∀ p : t.good, p.val ∈ s.samples i → p ∈ z →
      passes (x i p) (s.tap i p (y p)) (s.tap i p (g p))) :
    passes (w.lift.cls x ⊓ bridge w (D.sector z a)) (bridge w y) (bridge w g) := by
  change passes (_ ⊓ w.lift.cls (s.ribbon _)) (w.lift.cls (s.ribbon y)) (w.lift.cls (s.ribbon g))
  unfold passes
  rw [← w.lift.cls_inf, ← w.lift.cls_inf, ← w.lift.cls_inf, ← w.lift.cls_sup]
  refine drive w _ _ (fun i hi p hp => ?_)
  change passes (x i p ⊓ s.ribbon (D.sector z a) i p) (s.ribbon y i p) (s.ribbon g i p)
  rw [ribbon_sector, ribbon_at, ribbon_at]
  split
  · rw [inf_top_eq]
    exact h _ hi _ hp ‹_›
  · simp [passes]

lemma passes_pull {C : Ac} [Abel C] {X Y : C} (f : Mor Y X)
    {x u v : Sb X} (d : u ⊓ v = ⊥) (r : f.pull u ⊔ f.pull v = ⊤)
    (e : passes x u v) : passes (f.pull x) (f.pull u) (f.pull v) := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
  intro y hy
  have fy := Mor.mem_pull.mp hy
  rw [← e] at fy
  obtain ⟨a,h₁,k⟩ := Sb.mem_sup_iff.mp fy
  obtain ⟨b,hb,hby⟩ := Sb.mem_sup_iff.mp (r.symm ▸ Sb.mem_top y)
  have eq : a = f b := by
    rw [← sub_eq_zero, ← Sb.mem_bot, ← d]
    refine Sb.mem_inf.mpr ⟨u.sub_mem (Sb.mem_inf.mp h₁).2 (Mor.mem_pull.mp hb), ?_⟩
    have l := v.sub_mem (Mor.mem_pull.mp hby) (Sb.mem_inf.mp k).2
    rwa [Mor.map_sub, sub_sub_sub_cancel_left] at l
  subst a
  simp only [Sb.mem_sup_iff,Sb.mem_inf,Mor.mem_pull,Mor.map_sub] at *
  exact ⟨b,h₁,k⟩

variable {u v₀ : D.S.Single} {x : D.F.Single}

lemma signal_floor (z : Set t.good) (h : ∀ p ∈ z, D.Switch p 1 u v₀ x) :
    passes (w.lift.cls (s.floor x) ⊓ bridge w (D.sector z _))
      (w.lift.cls (s.roof (D.sf u))) (w.lift.cls (s.roof (D.sf v₀))) := by
  rw [roof_sf,roof_sf]
  refine masked w _ _ _ _ (fun i hi p hp pz => ?_)
  change passes ((s.mic i p _).pull _) (s.tap i p (D.read p 1 u)) (s.tap i p (D.read p 1 v₀))
  rw [← mic_ink hi p hp, ← mic_ink hi p hp]
  have c := D.switch_compl (h p pz)
  refine passes_pull _ ?_ ?_ (s.b.laws.switch (h p pz) trivial (hi.pos p).le)
  · let q := (s.b.showAt.localAt p s.X s.w 0 (s.depth i p)).comp (D.read p 1).toHom
    change q u ⊓ q v₀ = ⊥
    rw [← q.app_inf,c.inf_eq_bot,q.app_bot]
  · rw [mic_ink hi p hp, mic_ink hi p hp]
    let q := (s.tap i p).comp (D.read p 1).toHom
    change q u ⊔ q v₀ = ⊤
    rw [← q.app_sup,c.sup_eq_top,q.app_top]

lemma signal_roof (z : Set t.good) (h : ∀ p ∈ z, D.Switch p (-1) u v₀ x) :
    passes (w.lift.cls (s.roof x) ⊓ bridge w (D.sector z _))
      (w.lift.cls (s.floor (D.sf u))) (w.lift.cls (s.floor (D.sf v₀))) := by
  rw [floor_sf,floor_sf]
  refine masked w _ _ _ _ (fun i hi p hp pz => ?_)
  rw [s.tap_read,s.tap_read]
  exact s.b.laws.switch (h p pz) trivial (hi.pos p).le

lemma bound (y : D.roll.pred a) (c : ℝ) (h : ∀ p, rk (y p) ≤ c) :
    rk (bridge w y) ≤ c := by
  have e := s.gain_lim.mul_const c
  rw [mul_comm s.μ] at e
  apply le_of_mul_le_mul_right _ s.X.val.mass_pos
  refine le_of_tendsto_of_tendsto (horn_volume w (s.ribbon y)) e ?_
  refine s.live.mono (fun i hi => ?_)
  change s.volume _ i ≤ s.gain i * c
  rw [gain, ← s.mul]
  refine s.mono i (fun p hp => ?_)
  lift p to t.good using Probe.sample_mem hp
  rw [ribbon_at,s.tap_rank hi]
  exact mul_le_mul_of_nonneg_left (h p) (mul_pos (hi.pos p) (s.Y i).val.mass_pos).le

lemma sample_limit (y : D.roll.pred a) (f : Nat.Primes → ℝ)
    (hf : ∀ p : t.good, f p = rk (y p)) :
    Tendsto (fun i => ∑ p ∈ s.samples i, s.q.sampleWeight s.X i p * f p)
      s.q.flt (𝓝 (rk (bridge w y) * s.μ)) := by
  refine (horn_volume w (s.ribbon y)).congr' (s.live.mono fun i hi => ?_)
  dsimp only
  rw [← s.scale_weights]
  refine s.congr i (fun p hp => ?_)
  lift p to t.good using Probe.sample_mem hp
  rw [ribbon_at,s.tap_rank hi,hf]

variable (s)

abbrev lo := -s.X.val.band.hi
abbrev hi := -s.X.val.band.lo
abbrev len := s.hi - s.lo

lemma length : s.len = s.X.val.band.len := by
  simp [len,lo,hi, FBand.len]
  ring

lemma unscale (f : Nat.Primes → ℝ) {r : ℝ}
    (h : Tendsto (fun i => ∑ p ∈ s.samples i, s.q.sampleWeight s.X i p * f p)
      s.q.flt (𝓝 (r * s.μ))) :
    Tendsto (fun i => ∑ p ∈ s.samples i, weightP p * f p)
      s.q.flt (𝓝 (s.len * r)) := by
  have e := h.div ((tendsto_const_nhds (x := s.X.val.age)).sub s.fast.age)
    (by simpa using s.X.val.pos.ne')
  rw [sub_zero, show r * s.μ / s.X.val.age = s.len * r by
    rw [s.length, div_eq_iff s.X.val.pos.ne']
    unfold μ Box.mass; ring] at e
  refine e.congr' (s.live.mono fun j h => ?_)
  simp only [Pi.div_apply]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  have k : 0 < s.X.val.age - (s.q.high j).age := sub_pos.mpr h.age
  rw [Probe.sampleWeight_eq, mul_assoc, mul_div_cancel_left₀ _ k.ne']

abbrev wider (n : ℤ) := primesIn t.good s.lo s.hi n

lemma subset (j : Probe.Index) : s.samples j ⊆ s.wider j.2 := by
  intro p hp
  rw [wider,mem_primesIn]
  rw [samples,Probe.samples,mem_primesIn,s.fast.lo,zero_sub] at hp
  refine ⟨hp.1,lt_of_le_of_lt ?_ hp.2.1,hp.2.2⟩
  have l := (s.q.ref j.1).band.len_pos
  rw [FBand.len,s.fast.lo] at l
  unfold lo; linarith

lemma widen (f : Nat.Primes → ℝ) (hf : ∀ p ∈ t.good, f p ∈ Set.Icc (0:ℝ) 1) {c : ℝ}
    (h : Tendsto (fun i => ∑ p ∈ s.samples i, weightP p * f p) s.q.flt (𝓝 c)) :
    Tendsto (fun n => ∑ p ∈ s.wider n, weightP p * f p) s.q.innerU (𝓝 c) := by
  have lt : s.lo < s.hi := sub_pos.mp (show 0 < s.len from s.length.symm ▸ s.X.val.band.len_pos)
  have upper : Tendsto (fun i : Probe.Index => ∑ p ∈ s.wider i.2, weightP p)
      s.q.flt (𝓝 s.len) := (s.horizon _ _ lt).comp s.fast.snd_atTop
  have lower : Tendsto (fun i => ∑ p ∈ s.samples i, weightP p) s.q.flt (𝓝 s.len) := by
    have e := s.unscale (fun _ => 1) (r := 1)
    simp only [mul_one,one_mul] at e
    exact e (s.fast.sample_mass s.horizon s.X)
  have other := (upper.sub lower).add h
  rw [sub_self,zero_add] at other
  suffices e : Tendsto (fun i : Probe.Index => ∑ p ∈ s.wider i.2, weightP p * f p)
      s.q.flt (𝓝 c) by
    intro x hx
    obtain ⟨_,hl⟩ := (Probe.eventually_iff.mp (e hx)).exists
    exact hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h other (fun i => ?_) (fun i => ?_)
  · exact Finset.sum_le_sum_of_subset_of_nonneg (s.subset i) (fun p hp _ =>
      mul_nonneg (weightP_pos p).le (hf _ ((mem_primesIn ..).mp hp).1).1)
  · rw [← Finset.sum_sdiff_eq_sub (s.subset i), ← sub_le_iff_le_add,
      ← Finset.sum_sdiff_eq_sub (s.subset i)]
    exact Finset.sum_le_sum (fun p hp => mul_le_of_le_one_right (weightP_pos p).le
      (hf _ ((mem_primesIn ..).mp (Finset.mem_sdiff.mp hp).1).1).2)

public theorem session (h : s.Ready) : Session s.b s.fast s.X := by
  obtain ⟨b⟩ := s.start
  obtain ⟨L,e⟩ := h.low b
  obtain ⟨H,k⟩ := h.high b
  let r : D.Pair :=
    { ambient := b.room
      low := L
      high := H
      bridge := bridge b
      low_sf x := (e _).trans (floor_sf b x)
      high_sf x := (k _).trans (roof_sf b x)
      horizontal x := by
        rw [e,k]
        exact (floor_sf b (D.hs x)).trans
          ((congrArg (bridge b).app (funext fun p => (D.horizontal p 1 x).symm)).trans
            (roof_sf b (D.hs x)).symm)
      bound := bound b
      central z _ x := central b z x
      switch_low z _ _ _ hs := by
        dsimp only
        rw [e,k,k]
        exact signal_floor b z hs
      switch_high z _ _ _ hs := by
        dsimp only
        rw [k,e,e]
        exact signal_roof b z hs }
  refine ⟨r,?_,?_⟩
  · intro y g hg
    refine s.widen g ?_ (s.unscale _ (sample_limit b y g hg))
    intro p hp
    rw [hg ⟨p,hp⟩]
    exact ⟨(D.wheel _).rk_nonneg _, (rk_mono le_top).trans (by simp)⟩
  · intro x y
    change Tendsto _ _ (𝓝 (rk (L x ⊓ H y) * s.μ))
    rw [e,k, ← b.lift.cls_inf]
    refine (horn_volume b _).congr' (s.live.mono fun i hi => ?_)
    exact (s.meter_eq (a := Mat.one) hi s.b.valid x y).symm

end OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Act
