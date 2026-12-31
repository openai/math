module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.StationDrum
public import OAI.NumberTheory.Langlands.GaloisReciprocity.OnAir
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pins
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Density
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.GaloisReciprocity.Checkpoint

/-!
# Evaluated fractions: age argument
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Drum
open ArithmeticIntersections Arith Filter
open scoped Ac Topology
variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Terrain}
  {T : ETape P L} {p : Nat.Primes}
variable (D : Drum t T p) (e : (P.place p).Eval)
variable [AgeReach P] (I : AgeCanvas t L) {x y z : ℝ}
local notation "loc" => Place.isLocal_reduce _ _ _ _

lemma super (hx : 0 < x) (hy : 0 < y) (lt : x+y<z) :
    D.beat e (I.frame x) + D.beat e (I.frame y) ≤ D.beat e (I.frame z) := by
  have hz : 0 < z := (add_pos hx hy).trans lt
  have xz := I.mono hx (show x ≤ z by linarith)
  have yz := I.mono hy (show y ≤ z by linarith)
  let δ := (z - (x+y))/3
  let d := δ / I.margin p
  have de : d * I.margin p = δ := div_mul_cancel₀ _ (I.margin_pos p).ne'
  have hd : 0 < d := div_pos (by unfold δ; positivity) (I.margin_pos p)
  let w := 0 + I.jump p x d
  have hw : 0 ≤ w := add_nonneg le_rfl (I.jump_nonneg p hx hd.le)
  let f := T.resR p (I.frame z) (I.frame x) w 0 d
  let g := T.resR p (I.frame z) (I.frame y) 0 0 d
  let h := T.radSR p p (I.frame z) 0 w 0 d
  have k : f.range ≤ h.ker := by
    rw [Mor.range_le_ker_iff]
    unfold f h
    rw [D.valid.res_radSR p p xz hw,D.valid.fit.jump_zero I p hx hd.le,Mor.zero_seq]
  have cover : g.range ≤ h.range := by
    refine AgeReach.include_range D.valid p _ hw (s := x+δ) ?_ hd.le (δ := δ) ?_ yz rfl ?_
    · simp only [w, AgeCanvas.jump,de,add_sub_cancel_left]
    · rw [sub_zero]
      exact (I.margin_le p).mp de.le
    · rw [I.age hy,I.age hz]
      unfold δ
      exact le_of_eq (by ring)
  have le := EvalGap.deletion e loc loc loc loc f g h k cover (D.send _ hw hd.le)
  have fx : f.pull _ = _ := D.flat.res w xz hd.le
  have gy : g.pull _ = _ := D.flat.res 0 yz hd.le
  rw [fx,gy] at le
  change D.hit .. + D.hit .. ≤ D.hit .. at le
  simp only [D.hit_eq _ _ _ hd.le,sub_zero, ← mul_add] at le
  exact le_of_mul_le_mul_left le hd

lemma add_age (hx : 0 < x) (hy : 0 < y) :
    D.beat e (I.frame (x+y)) = D.beat e (I.frame x) + D.beat e (I.frame y) := by
  refine congrFun ((D.pulse _).merge ((D.pulse _).add (D.pulse _)) ?_
    ((T.mult - D.r) * I.band.len) ?_) e
  · rw [I.mass (add_pos hx hy),I.mass hx,I.mass hy]
    ring
  · intro z hz
    refine ⟨fun e => D.beat e (I.frame (x+y+z)), ?_,
      fun e => D.mono e (I.mono (add_pos hx hy) (le_add_of_nonneg_right hz.le)),
      fun e => D.super e I hx hy (lt_add_of_pos_right _ hz)⟩
    convert D.pulse (I.frame (x+y+z)) using 1
    rw [I.mass (add_pos hx hy), I.mass (add_pos (add_pos hx hy) hz)]
    ring

lemma age (hx : 0 < x) :
    D.beat e (I.frame x) = x * D.beat e (I.frame 1) :=
  EvalBeat.cauchy (f := fun x => D.beat e (I.frame x)) (fun _ _ => D.nn ..)
    (fun _ _ => D.add_age e I) _ hx

omit [AgeReach P] in
/-- Evaluated *length* density (per band); uses slot mass of the box itself,
not also the tape multiplier. -/
def profile (I : AgeCanvas t L) :=
  T.mult - D.beat e (I.frame 1) / I.band.len

lemma beat_eq (X : t.Frame L) :
    D.beat e X = (T.mult - D.profile e (canvas X)) * X.val.mass := by
  rw [profile, sub_sub_cancel]
  have k := D.age e (canvas X) X.val.pos
  rw [AgeCanvas.recover] at k
  rw [k]
  have m := (canvas X).mass X.val.pos
  rw [AgeCanvas.recover] at m
  rw [m]
  have := (canvas X).band.len_pos
  field_simp

lemma value (X : t.Frame L) (w) {a b} (ab : a ≤ b) :
    e.len (D.test X w a b).obj =
      D.profile e (canvas X) * ((b-a) * X.val.mass) := by
  have k := D.gap_hit e X w ab
  rw [D.hit_eq e _ _ ab,D.beat_eq] at k
  linear_combination k

lemma profile_nonneg : 0 ≤ D.profile e I := by
  have k := e.len_nonneg (D.test (I.frame 1) 0 0 1).obj
  rw [D.value _ _ _ zero_le_one, AgeCanvas.recover', sub_zero,one_mul] at k
  exact nonneg_of_mul_nonneg_left k (I.frame 1).val.mass_pos

omit [AgeReach P] in
lemma profile_le : D.profile e I ≤ T.mult := by
  exact sub_le_self _ (div_nonneg (D.nn ..) I.band.len_pos.le)

omit [AgeReach P] in
lemma continuous_profile : Continuous (fun e => D.profile e I) :=
  continuous_const.sub ((D.pulse (I.frame 1)).cont.div_const _)

lemma constant (h : ∀ K u, D.profile e (K.shift u) = D.profile e K)
    (J : AgeCanvas t L) : D.profile e I = D.profile e J := by
  have k : Floats (fun X _ => T.mult - D.profile e (canvas X)) := by
    refine ⟨fun X _ _ => sub_nonneg.mpr (D.profile_le ..),
      ⟨T.mult,fun _ _ _ => sub_le_self _ (D.profile_nonneg ..)⟩, ?_, ?_⟩
    · intro B C _ _ eq _ _
      rw [show canvas B = canvas C from by ext1; exact eq]
    · intro B C E _ s _
      have eq := D.halves e s
      simp only [D.beat_eq,Box.mass,s.cage,s.dage] at eq
      unfold breadth
      apply mul_left_cancel₀ B.val.pos.ne'
      linear_combination eq
  have same := k.still (fun X _ _ u => congrArg _ (h (canvas X) u))
    (I.frame 1) (J.frame 1) _ _ one_pos one_pos
  simpa [AgeCanvas.recover'] using same

lemma sway (A : Drum t T p) (i j : ℤ)
    (hop : ∀ {X Y : t.Frame L} {a b}, Cross p (j-i) X.val Y.val a b →
      (T.cross p X Y 0 a b).pull (D.test X 0 a b) = A.test Y 0 a b) :
    D.profile e (I.pitch p i) ≤ A.profile e (I.pitch p j) := by
  let X := I.pitch p i
  let Y := I.pitch p j
  have le (x : ℝ) (hx : 1 < x) :
      T.mult - A.profile e Y ≤ (T.mult - D.profile e X)*x := by
    have small (c : ℝ) : ∀ᶠ d in 𝓝[>] (0:ℝ), (d-0)*c ≤ x-1 := by
      have l : Tendsto (fun d => (d-0)*c) (𝓝[>] (0:ℝ)) (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds
          ((tendsto_id (x := 𝓝 (0:ℝ))).sub_const 0)).mul_const c
      exact l.eventually (ge_mem_nhds (by linarith))
    obtain ⟨d,hd,a,b⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
      ((small (X.margin p)).and (small (Y.margin p)))).exists
    have hd' : 0 < d := hd
    have hcross := I.crossing p i j one_pos hx hd'.le a b
    have k : A.hit e (Y.frame 1) 0 0 d ≤ D.hit e (X.frame x) 0 0 d := by
      rw [hit, hit, ← hop hcross, ← EvalGap.range e loc loc]
      exact e.gap_mono loc le_top le_rfl
    rw [A.hit_eq _ _ _ hd'.le,D.hit_eq _ _ _ hd'.le,sub_zero,
      mul_le_mul_iff_right₀ hd',A.beat_eq,D.beat_eq,
      AgeCanvas.recover',AgeCanvas.recover',X.mass (one_pos.trans hx),
      Y.mass one_pos] at k
    unfold X Y at k
    rwa [AgeCanvas.pitch_len,AgeCanvas.pitch_len,one_mul, ← mul_assoc,
      mul_le_mul_iff_left₀ I.band.len_pos] at k
  have l : Tendsto (fun x => (T.mult-D.profile e X)*x) (𝓝[>] (1:ℝ))
      (𝓝 (T.mult-D.profile e X)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (1:ℝ))
      (tendsto_id (x := 𝓝 (1:ℝ)))).const_mul (T.mult-D.profile e X)
  exact (sub_le_sub_iff_left _).mp (ge_of_tendsto l (eventually_nhdsWithin_of_forall le))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Drum

/-!
# Evaluated wheel-event lengths; deterministic for single pitch
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Arith
open scoped Ac
variable {L : ℝ} {t : Terrain} {f : Fixture L} {v : Venue f}
  {D : Desk t} (s : Broadcast v D) {p : t.good}


lemma Desk.IsEvent.fixed {x} (hx : D.IsEvent p x) : D.turn p 0 x = x := by
  induction hx with
  | read => rw [D.turn_read,zero_add]
  | top => exact (D.turn p 0).app_top
  | bot => exact (D.turn p 0).app_bot
  | sup _ _ h k => rw [(D.turn p 0).app_sup,h,k]
  | inf _ _ h k => rw [(D.turn p 0).app_inf,h,k]


namespace Broadcast

abbrev single (x : D.F.Single) : Glyph t s.T := s.showAt.glyph x

theorem uniform (x) : Slot.Uniform (s.single x) (rk x) where
  toPure := s.laws.warm.pure x
  rank X w := s.laws.rank x X w

theorem fixed_single (x X w) : Slot.Fixed s.T X.val w (s.single x X w) := by
  intro p q v le
  exact (((s.uniform x).stable.flow s.valid.fit p X).pull le).trans
    (((s.uniform x).stable.flow s.valid.fit q X).pull le).symm

def white (p : t.good) (x : D.F.Single) : Slot.Test t s.T p :=
  fun X w a b => v.B.P.sp p a b _ (s.single x X w)

theorem white_tight (p : t.good) (x X w a b) :
    Slot.Tight s.T p w a b X.val (s.white p x X w a b) :=
  .sp _ _ (s.fixed_single x X w)

theorem white_local [EvalRank] (p : t.good) (x) :
    Slot.Local (s.white p x) (fun _ => rk x) where
  tight X w a b _ := s.white_tight p x X w a b
  away X q u w a b ne le _ :=
    (s.valid.fit.away_sp ne ((s.uniform x).stable.flow s.valid.fit q X) a b).pull le
  continuous := continuous_const
  eval e X w a b ab := by
    have := s.valid.places.spec (p := p) trivial
    refine (e.len_sp (v.B.P.spec p) a b _ (s.single x X w)).trans ?_
    change _ * rk (s.single x X w) = _
    rw [(s.uniform x).rank, width,max_eq_left (sub_nonneg.mpr ab)]
    ring

abbrev black (p : t.good) (x : (D.wheel p).Single) : Slot.Test t s.T p :=
  s.showAt.joint p x

variable {x : (D.wheel p).Single} {a b c d : ℝ}

lemma black_rule (hx : D.IsEvent p x) (P : Slot.Test t s.T p → Prop)
    (read : ∀ i u, P (s.black p (D.read p i u)))
    (inf : ∀ {x y}, P x → P y → P (fun X w a b => x X w a b ⊓ y X w a b))
    (sup : ∀ {x y}, P x → P y → P (fun X w a b => x X w a b ⊔ y X w a b)) :
    P (s.black p x) := by
  induction hx with
  | read => exact read _ _
  | top => rw [← (D.read p 0).app_top]; exact read _ _
  | bot => rw [← (D.read p 0).app_bot]; exact read _ _
  | @inf x y _ _ h k =>
    refine Eq.mp (congrArg P ?_) (inf h k)
    exact (funext fun X => funext fun w => funext fun a => funext fun b =>
      ((s.showAt.localAt p X w a b).app_inf x y).symm)
  | @sup x y _ _ h k =>
    refine Eq.mp (congrArg P ?_) (sup h k)
    exact (funext fun X => funext fun w => funext fun a => funext fun b =>
      ((s.showAt.localAt p X w a b).app_sup x y).symm)

abbrev reader (p : t.good) (u : D.S.Single) : Ink t s.T p := s.showAt.ink p u
lemma reader_for (p : t.good) (u) : (s.reader p u).For .full (s.single (D.sf u)) :=
  s.laws.warm.for_ink p u

lemma black_tight (hx : D.IsEvent p x) (Y : t.Frame L) (w) (ab : a ≤ b) :
    Slot.Tight s.T p w a b Y.val (s.black p x Y w a b) := by
  refine s.black_rule hx (fun h => Slot.Tight s.T p w a b Y.val (h Y w a b))
    (fun i u => ?_) (fun h k => .inf ?_ ?_) (fun h k => .sup ?_ ?_)
  · obtain ⟨X,c⟩ := frame_cross p (-i) Y ab
    change Slot.Tight _ _ _ _ _ _ (s.reader p u i Y w a b)
    rw [← (s.reader_for p u).cross i trivial trivial c]
    apply Slot.Tight.cross c
    rw [add_neg_cancel,(s.reader_for p u).zero trivial ab]
    exact s.white_tight ..
  all_goals assumption

lemma black_halo (hx : D.IsEvent p x) (X : t.Frame L) (w) (ab : a ≤ b) (k : d-c=b-a) :
    Halo (s.black p x X w a b) (s.black p x X w c d) := by
  have := s.valid.places.spec (p := p) trivial
  exact s.black_rule hx (fun x => Halo (x X w a b) (x X w c d))
    (fun i u => (s.reader_for p u).halo s.valid.fit i X w ab k)
    (fun h k => Halo.inf h k) (fun h k => Halo.sup h k)

lemma black_send (hx : D.IsEvent p x) (X : t.Frame L) {u w} (le : u ≤ w) (ab : a ≤ b) :
    (s.T.radSR p p X u w a b).push (s.black p x X w a b) ≤ s.black p x X u a b := by
  refine s.black_rule hx (fun x => (s.T.radSR p p X u w a b).push (x X w a b) ≤ x X u a b)
    (fun i y => ?_) (fun h k => ?_) (fun h k => ?_)
  · exact ((s.reader_for p y).sends).rad_le s.valid.fit (s.uniform _).stable p i X ab le
  · exact le_inf ((Mor.push_mono _ inf_le_left).trans h) ((Mor.push_mono _ inf_le_right).trans k)
  · dsimp only
    rw [Mor.push_sup]
    exact sup_le_sup h k

abbrev sweep (p : t.good) (x : (D.wheel p).Single) : Ink t s.T p := fun i => s.black p (D.turn p i x)

lemma spin (p : t.good) (x) : (s.sweep p x).Pure .full := s.laws.turning p x

lemma zero_sweep (hx : D.IsEvent p x) : s.sweep p x 0 = s.black p x := by
  rw [sweep,hx.fixed]

def drum (hx : D.IsEvent p x) : Drum t s.T p where
  valid := s.valid
  test := s.black p x
  flat := by
    rw [← s.zero_sweep hx]
    exact ⟨fun w => (s.spin p x).restrict 0 trivial trivial,
      fun X w => (s.spin p x).pre 0 trivial⟩
  low X w := by rw [← s.zero_sweep hx]; exact (s.spin p x).suf 0 trivial
  halo X w _ _ _ _ := s.black_halo hx X w
  away X _ _ _ _ _ ne := by rw [← s.zero_sweep hx]; exact (s.spin p x).away 0 ne trivial trivial
  send X _ _ _ _ := s.black_send hx X
  r := rk x
  len X w a b ab := by simpa only [s.unit,one_mul] using! s.laws.length p x X w ab

lemma black_flat (hx : D.IsEvent p x) : Slot.Flat (s.black p x) := (s.drum hx).flat

variable [AgeReach v.B.P]

lemma black_local (hx : D.IsEvent p x) (α) (cont : Continuous α)
    (pr : ∀ e I, (s.drum hx).profile e I = α e) :
    Slot.Local (s.black p x) α where
  tight X w := s.black_tight hx X w
  away X q u w a b ne le ab := by
    have k := (s.drum hx).away X ne le ab
    change (s.T.radSR p q X u w a b).pull ((s.drum hx).test ..) = (s.drum hx).test ..
    rw [← k, Mor.pull_push,(s.valid.fit.radR_iso ne X le ..).monic.ker,sup_bot_eq]
  continuous := cont
  eval e X w a b ab := by
    rw [s.unit,one_mul,← pr e (canvas X)]
    exact (s.drum hx).value e X w ab

abbrev singleDrum (p : t.good) (u : D.S.Single) (i : ℤ) := s.drum (.read (p := p) i u)

variable [EvalRank] (p : t.good) (u : D.S.Single) (e : (v.B.P.place p).Eval)

lemma single_zero (I : AgeCanvas t L) : (s.singleDrum p u 0).profile e I = rk u := by
  let X := I.frame 1
  let D₀ := s.singleDrum p u 0
  have z : D₀.test X 0 0 1 = s.white p (D.sf u) X 0 0 1 :=
    (s.reader_for p u).zero trivial zero_le_one
  have k := D₀.value e X 0 zero_le_one
  rw [z,(s.white_local p _).eval e X 0 zero_le_one,s.unit,one_mul,
    sub_zero, one_mul, D.sf.rk_app, show canvas X = I from I.recover' _] at k
  exact mul_right_cancel₀ X.val.mass_pos.ne' k.symm

lemma single_profile (i : ℤ) (I : AgeCanvas t L) : (s.singleDrum p u i).profile e I = rk u := by
  let X := s.singleDrum p u i
  let Y := s.singleDrum p u 0
  rw [← I.pitch_zero (p := p), ← s.single_zero p u e (I.pitch p i)]
  apply le_antisymm
  · refine X.sway e I Y 0 i (fun h => ?_)
    have k := (s.reader_for p u).cross (w := 0) 0 trivial trivial h
    rw [show 0 + (i-0) = i by omega] at k
    exact k
  · refine Y.sway e I X i 0 (fun h => ?_)
    have k := (s.reader_for p u).cross (w := 0) i trivial trivial h
    rw [show i + (0-i) = 0 by omega] at k
    exact k

lemma reader_local (i : ℤ) : Slot.Local (s.reader p u i) (fun _ => rk u) :=
  s.black_local (.read i u) _ continuous_const (fun e => s.single_profile p u e i)

end Broadcast

end OAI.NumberTheory.Langlands.GaloisReciprocity
