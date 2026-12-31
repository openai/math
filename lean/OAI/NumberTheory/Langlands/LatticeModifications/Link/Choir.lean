module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Ruler
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Booking
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Wrap.Picture
import OAI.NumberTheory.Langlands.LatticeModifications.DigitTest

@[expose] public noncomputable section

/-!
## Hear

A witnessed leap on the one-slot shape gives a duplex channel.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Wall FieldSetup Scope Quake Real


section

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
    {J C I : Type} {f : Fan S} {D : Dialect J C S.Panel I}
    {x y : Slide S F} {δ : R.meadow S.Rung F.ring}
    {sail : S.sailSpace F.ring} {u : ℝ} {s : Spring F}

local notation "z" => D.stepZ f u s δ
local notation "d" => s.wind (D.range f u (-1))

structure Pluck (x y : Slide S F) (p : S.Depths)
    (e : Bridle sail δ) (freq : S.Panel → ℝ) : Prop where
  native : p.Native
  box (i) : Tags.Framed.Box F.depth (p i) (x i) (y i)
  ne (j) : e.m j ≠ 0
  prim (j) : ∃ i, IsUnit (e.vec j i)
  diff (i j) :
    (y i).data.before j =
      (x i).data.before j * ((S.profile i).step j).upper
        (fun k => WittVector.teichmuller R.p (e.m ⟨i,j⟩ * e.vec ⟨i,j⟩ k))
  cost (j) : -Real.log ‖(e.m j : unitBall F.K)‖ = freq j

lemma Leap.pluck [HarnessLaw S] (leap : Leap x y δ) (e : Bridle sail δ)
    (tiny : 0 < u) (high : 1 < D.D) (hz : ∀ i, z i ∈ Set.Icc (-1) 1) :
    Pluck x y d e (fun i => (s.v*u)*(f.speed i * (D.D + z i))) := by
  have n := s.wind_native (D.range_native f tiny (neg_lt_neg high))
  have hdeep (i) := (Dialect.le_stepZ (D:=D) (f:=f) s tiny
    ((by norm_num : (-1:ℝ)≤1).trans high.le) i).mp (hz i).1
  have hi (i) : Profile.InBox (fun t => (F.depth t).comap (algebraMap F.W F.Frame))
      (d i) (strokes δ i) := by
    intro c
    dsimp only
    rw [Tags.comap_depth]
    exact Tags.teich_integralDepth.mpr ((s.hazy ..).mp (hdeep ⟨i,c.1⟩ c.2))
  have he (i) := Dialect.outlet_exact (D:=D) (f:=f) s e tiny i ((hz i).2.trans_lt high)
  refine ⟨n, fun i => ?_,fun i => (he i).1,HarnessLaw.unit s.env sail e.toHarness,?_,?_⟩
  · rw [leap.eq]
    exact (x i).perturb_box (Slide.latent i).toDepthOK (n i) (hi i)
  · intro i j
    rw [leap.eq,
      (x i).perturb_data (Slide.latent i).toDepthOK (n i) (hi i),
      Profile.VertexData.before_shift]
    have ec (k) : strokes δ i ⟨j,k⟩ =
        WittVector.teichmuller R.p (e.m ⟨i,j⟩ * e.vec ⟨i,j⟩ k) :=
      congrArg _ (e.eqn ..)
    rw [funext ec]
  · intro i
    have cost := (he i).2
    rw [D.outlet_range] at cost
    change -Real.log ‖(e.m i : unitBall F.K)‖ / s.v = _ at cost
    rw [(div_eq_iff s.pos.ne').mp cost]
    ring

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

variable {h : Neutral l.perm (a.profile false).word}
    {w : S.clock.Panel → ℝ}
    {f : Fan (a.one false h)}

def TracksSpeed (w : S.clock.Panel → ℝ) (f : Fan (a.one false h)) : Prop :=
  ∀ k, (f.vec () k : ℝ) = (a.arr false).boxSpeed p w k * f.W

local notation "S₁" => a.one false h

lemma TracksSpeed.speed (ht : TracksSpeed w f) (j : (a.profile false).Panel) :
    f.speed ⟨(),j⟩ = w ((a.arr false).panelEquiv j) := by
  change (f.vec () ((a.arr false).profile.outIdx j) : ℝ) / _ = _
  rw [ht, mul_div_cancel_right₀ _ f.W_pos.ne']
  exact (a.arr false).boxSpeed_out p w j

variable {J C I : Type}
    {D : Dialect J C (a.one false h).Panel I}
    {x y : Slide (a.one false h) l.field}
    {δ : (l.roster Unit).meadow (a.one false h).Rung l.field.ring}
    {sail : (a.one false h).sailSpace l.field.ring}
    {u : ℝ} {s : Spring l.field}

lemma TracksSpeed.range (ht : TracksSpeed w f) :
    s.wind (D.range f u (-1)) () = pitchBand p a w D.D (s.v*u) := by
  funext k
  change ((f.vec () k : ℝ) * (((D.D + -1)*u) / f.W)) * s.v = _
  rw [ht]
  dsimp [pitchBand]
  have := f.W_pos
  field_simp
  ring

variable [HarnessLaw (a.one false h)]

lemma Leap.duplex (leap : Leap x y δ) (ht : TracksSpeed w f)
    (e : Bridle sail δ)
    (tiny : 0 < u) (high : 1 < D.D)
    (hz : ∀ i, D.stepZ f u s δ i ∈ Set.Icc (-1) 1) :
    ∃ b : Duplex (l:=l) (a:=a) w D.D (s.v*u) (x ()) (y ())
      (fun j => D.stepZ f u s δ ⟨(),j⟩),
      ∀ j, (b.st j).v = e.vec ⟨(),j⟩ := by
  have p := leap.pluck (D:=D) (f:=f) (s:=s) e tiny high hz
  let st (j) : Stroke (q:=l.dawn a) (s:=false) (x ()) (y ()) j := {
    α := e.m ⟨(),j⟩
    v := e.vec ⟨(),j⟩
    ne := p.ne _
    prim := p.prim ⟨(),j⟩
    diff := p.diff _ _
  }
  have hb := p.box ()
  have n := p.native ()
  rw [ht.range] at hb n
  refine ⟨⟨n,hb,mul_pos s.pos tiny,st,fun j => ?_,fun _ => hz _⟩,fun _ => rfl⟩
  have h := p.cost ⟨(),j⟩
  rw [ht.speed] at h
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Choir — Choir on the sail

Weave the lace on the sail farm at given staffing. Any inspecting
forest now carries prices. Record also the energy margin (for
future scale setting), and the ability to pay any Frame-jumps.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Wall AG Space _root_.CategoryTheory

lemma nonempty_sail_special {R : Roster} {S : Shape R}
    {O : Layer S} [IsIso O.forget] [HarnessLaw S]
    {f : Fan S} (w : f.Wrap) (h : (1:ℕ∞) ≤ O.level)
    (A : ValEnv R.k) (alg : IsAlgClosed A.K) :
    Nonempty (w.sailModel O h).special.space.Pt := by
  obtain ⟨y,-⟩ := HarnessLaw.lift (S:=S) A alg (fun _ => (0 : R.Coord A.R))
  let a : S.atlas O.level A.R := (1 : S.Matrices _)
  obtain ⟨z,e⟩ := ((isIso_iff_bijective O.forget).mp inferInstance A.R).surjective
    ((0 : R.Coord A.R),a)
  exact ⟨A.center ⟨((z,y),⟨z,congrArg Prod.fst e⟩),rfl⟩⟩

open FieldSetup Scope Quake Pie Crochet Insertion

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
    {h : Neutral l.perm (a.profile false).word}
    {ι : Type} {T : Tiara a ι}
    {O : Layer (a.one false h)} [IsIso O.forget]
    {f : Fan (a.one false h)}
    (w : f.Wrap) (h₁ : (1:ℕ∞) ≤ O.level)

local notation "X" => w.sailModel O h₁

structure Choir (T : Tiara a ι) (w : f.Wrap) (h₁ : (1:ℕ∞) ≤ O.level) (b : ℕ) (I : Type) where
  song : I → T.marks.Song b
  lace : Lace (w.sailModel O h₁).special.gd (Option (Pin h)) I

variable [Fintype ι] {b : ℕ} {I : Type}

set_option backward.isDefEq.respectTransparency.types false in
def Payable (U : Staffing h T)
    (m : Bean (X).farm.param.Touch (Option (Pin h)) I)
    (song : I → T.marks.Song b) (N : ℕ) (E : ℝ) : Prop :=
  ∀ (s : Spring (G:=(l.roster Unit).toGround) l.field)
    (x : (Scene.residual (a.one false h) l.field).Framed)
    (y : (a.one false h).sailSpace l.field.ring)
    (e : Harness y),
    m.Redeems U.χ E (s.mark w h₁ x.pilot.data y) (fun i f d =>
      Played T.marks N (Marks.first a) x (song i) (s.v • f) (s.v*d) ∧
      ∀ j, PlayedPair N x (song i) (s.v • f) (s.v*d) j (e.vec ⟨(),j⟩))

namespace Choir

structure Valid [LinearOrder I] {w h₁}
    (U : Staffing h T) (rank : T.marks.Ranking b) (N : ℕ)
    (c : Choir T (O:=O) (f:=f) w h₁ b I) : Prop where
  anti : StrictAnti (rank.score ∘ c.song)
  valid : c.lace.Valid
  horiz (v) : c.lace.horiz v = w.billS O h₁ (extent h T U.y) (U.s.slope U.tempo v)
  pays {m} : Bean.Inspects m c.lace →
    ∃ E > 0, Payable w h₁ U m c.song N E

lemma enlist [HarnessLaw (a.one false h)] [MintPlane l]
    [PerfectLocal p.val (X).special.space]
    [PerfectLocal p.val (X).special.gd.arr]
    (walk : Walkup (X).farm)
    {N ℓ} (deal : Deal l N b ℓ) (level : (ℓ:ℕ∞) ≤ O.level)
    (U : Staffing h T) (pos : ∀ v i, 0 < U.χ v i) (cash : ∀ v i, Till.Cash (U.χ v i))
    (rank : T.marks.Ranking b) :
    ∃ (I : Type) (_ : LinearOrder I) (_ : Fintype I) (_ : Nonempty I)
      (c : Choir T w h₁ b I), c.Valid U rank N := by
  obtain ⟨pict,match_⟩ := MintPlane.twin walk (w.pictorial O h₁) deal level
  obtain ⟨I,fin,lin,song,range,back,anti⟩ := match_.valid.spin rank.score
    (rank.strict.monotone.monotoneOn _) (rank.injective.injOn)
  have full := match_.valid.nonempty
    (nonempty_sail_special w h₁ l.field.naturalEnv (IsAlgClosed.of_ringEquiv _ _
      (RingEquiv.refl l.field.K)))
  rw [← range] at full
  obtain ⟨_,i,_⟩ := full
  obtain ⟨lace,woven⟩ := match_.valid.weave song U.χ range back pos
    (fun v i => let ⟨q,hq⟩ := cash v i; ⟨q,hq.symm⟩)
  refine ⟨I,lin,fin,⟨i⟩,⟨song,lace⟩,anti,woven.valid, ?_, ?_⟩
  · intro v
    refine (woven.horiz v).trans ?_
    exact U.total (X).farm.hrz (w.ellS O h₁) pict.horiz match_.usual
      (fun j => (match_.pair j.2).trans (neg_neg _).symm) v
  · intro m ins
    obtain ⟨E,low,t⟩ := woven.delivers ins
    refine ⟨E,low,fun s x y e => t (s.mark w h₁ x.pilot.data y)
      (fun sig f d =>
        Played T.marks N (Marks.first a) x sig (s.v • f) (s.v*d) ∧
        ∀ j, PlayedPair N x sig (s.v • f) (s.v*d) j (e.vec ⟨(),j⟩))
      ?_⟩
    let z := s.mark w h₁ x.pilot.data y
    let v := s.plate O x.pilot.data
    let e' (j) : ((w.pictorial O h₁).Line ⟨(),j⟩).val.Frame (v,y) := ⟨(e.e ⟨(),j⟩).coeffL⟩
    refine match_.sings s.pos (v,y) x ?_ e' z.hx z.norm
    change (a.one false h |>.forget level).app (O.base.app (s.plate O _)) = _
    rw [Spring.plate_base,lensBase,Shape.forget_forget]

end Choir

variable {w h₁} {U : Staffing h T}
    {J C : Type} {D : Dialect J C (Pin h) I}
    {q : Pitch U D b}

set_option backward.isDefEq.respectTransparency.types false in
lemma Payable.pays {m} {N E}
    (pay : Payable w h₁ U m q.song N E)
    (s : Spring (G:=(l.roster Unit).toGround) l.field)
    (x : (Scene.residual (a.one false h) l.field).Framed)
    {y : (a.one false h).sailSpace l.field.ring}
    (e : Harness y) :
    m.Redeems U.χ E (s.mark w h₁ x.pilot.data y)
      (q.test N s.v (x ()) (fun j => e.vec ⟨(),j⟩)) :=
  pay s x y e

variable [LinearOrder I] [Fintype I] [Nonempty I]
    [Fintype J] [LinearOrder J] [Nonempty J]
    [Fintype C] [LinearOrder C] [Nonempty C]

structure Airplay (q : Pitch U D b) (speech : Speech (Pin h) I)
    (N : ℕ) (ρ : ℝ) (x y : DayFrame l a) : Prop where
  duplex : Nonempty (Duplex U.w D.D ρ x y (speech.z ∘ (pins h).symm))
  certifies {plates : T.Plates l} : Pitch.Duo x y plates →
    ∀ k, ∃ value exact_,
      Tiara.Read N q.K (q.order k) q.rank ρ plates exact_ value ∧
      speech.offer D - (speech.tip D k).apex - q.balance k ≤ value ∧
      (¬ (speech.tip D k).Flat →
        speech.offer D - (speech.tip D k).apex - q.balance k = value ∧ exact_ = true ∧ 0 ≤ value)

variable {v : Wax w h₁ D}

/-- Broadcasting at Albedo E -/
structure Broadcast (v : Wax w h₁ D) (q : Pitch U D b) (N : ℕ) (E : ℝ) : Prop where
  ready : v.Ready
  pitch : q.InTune v.m E v.P
  pay : Payable w h₁ U v.m q.song N E
  speed : TracksSpeed U.w f

lemma Broadcast.play [HaveRep] [HaveBridge] [HarnessLaw (a.one false h)]
    {N E} (bc : Broadcast v q N E)
    (cl : CastelLaw)
    (s : Spring (G:=(l.roster Unit).toGround) l.field)
    {x y : Slide (a.one false h) l.field} {δ} (leap : Leap x y δ)
    {sail} (e : Bridle sail δ) {cap : ℝ}
    (lit : (v.tone s x δ sail cap).Lit D) :
    Airplay q (v.tone s x δ sail cap) N (s.v*v.u) (x ()) (y ()) := by
  obtain ⟨ch,vec⟩ := leap.duplex (D:=D) (s:=s) bc.speed e bc.ready.clean.trial.money
    (lt_of_lt_of_le (by norm_num) bc.ready.clean.depth) lit.spot.1
  refine ⟨⟨ch⟩,fun duo => bc.pitch.certifies cl bc.ready.clean bc.ready.law
    ch (z:=s.mark w h₁ x.pilot.data sail) rfl ?_ duo lit⟩
  rw [funext vec]
  exact bc.pay.pays s x e.toHarness

end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Velocity

Velocity fan & beams.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link
open Wall Till FieldSetup Scope


lemma denom {A : Type} [Fintype A] {r : A → ℝ} (c : ∀ i, Cash (r i))
    (pos : ∀ i, 0 < r i) :
    ∃ (n : ℕ+) (b : A → ℕ+), ∀ i, (b i : ℝ) = r i * n := by
  choose q eq using c
  let n : ℕ+ := ⟨∏ i, (q i).den, Finset.prod_pos (fun _ _ => Rat.den_pos _)⟩
  have h (i) : ∃ b : ℕ+, (b : ℝ) = r i * n := by
    obtain ⟨d,hd⟩ : (q i).den ∣ (n : ℕ) :=
      Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
    let z : ℤ := (q i).num * d
    have e : r i * n = (z : ℝ) := by
      rw [← eq,hd,Nat.cast_mul,← mul_assoc]
      unfold z
      rw [Int.cast_mul,Int.cast_natCast]
      congr 1
      exact_mod_cast (q i).mul_den_eq_num
    have p : 0 < z := by exact_mod_cast ((mul_pos (pos i) (by positivity)).trans_eq e)
    refine ⟨⟨z.toNat, by omega⟩, Eq.trans ?_ e.symm⟩
    exact_mod_cast Int.toNat_of_nonneg p.le
  choose b e using h
  exact ⟨n,b,e⟩

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
    (h : Neutral l.perm (a.profile false).word)

local notation "B" => a.one false h

lemma beam_dim (i) : S.clock.dim (beams h i) = (B).panelDim i :=
  ((a.arr false).panelDim_eq i.2).symm

lemma beam_rank : (B).RankOne := by
  rintro ⟨⟩ s hs
  change s ∈ (a.arr false).profile.word at hs
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hs
  rw [Arrangement.word_get,Arrangement.rank_one]

lemma beam_total : (B).dim = S.clock.totalDim :=
  (Fintype.sum_unique (fun _ : Unit => (a.profile false).totalDim)).trans
    (a.arr false).totalDim_eq

lemma velocity {w : S.clock.Panel → ℝ}
    (native : S.clock.Native p (a.order false) w)
    (rat : ∀ i, Cash (w i)) :
    ∃ f : Fan (B), TracksSpeed w f := by
  have c (i) : Cash ((a.arr false).boxSpeed p w i) := by
    unfold Arrangement.boxSpeed
    cases i with
    | inl i =>
      cases i using Fin.cases with
      | zero =>
        rcases Profile.boxWeight_frame (a.arr false).profile p
            (w ∘ (a.arr false).panelEquiv) with ⟨_,e⟩|⟨_,_,e⟩
        · rw [e]; exact Cash.one
        · rw [e]; exact (Cash.nat _).mul (rat _)
      | succ i => exact rat _
    | inr i => exact rat _
  have b := (a.arr false).boxSpeed_fast p.property.pos native
  obtain ⟨n,v,eq⟩ := denom c b.pos
  refine ⟨⟨n,fun _ => v,fun _ => ?_⟩,eq⟩
  simp_rw [eq]
  exact b.scale (by positivity)

end OAI.NumberTheory.Langlands.LatticeModifications.Link
