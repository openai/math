module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.House
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Luminous
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Kindled
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Visibility
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.HouseTerms
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Festival.FestivalDuet
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Festival.FestivalProof
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.ReadAlong
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.BobbinUse
import OAI.NumberTheory.Langlands.LatticeModifications.WorthBasic

/-!
# Lift assembly
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open Worth

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Mask S}

open PIT Custodian Supply Filter

variable {I : Type} {M : Machine I} {L : Lamps M}
  {h : Holders L} {r : PIT.Station I} {A : Atlas r h}
  {e : Eagle s Ω}

open scoped _root_.Topology

namespace House

section
variable (w : House A e) (v : Vista e) (H J : Qty) (a δ : ℚ)

abbrev fest : Festival A s.q.Pair (Mask S) where
  x := w.x
  y := w.y
  z := w.z
  S := lx s
  T := ly s
  H := H
  u := δ • H
  v := δ • J
  ux := δ
  vy := δ
  g := v.g
  Ω := Ω
  μ := Worth.mass Ω
  K := v.b.k
  mass := v.g.mass Ω a
  a n := (yaw n : ℝ) * a
  τ := e.depth
  target n c b := e.coupon n c a (fun _ => if b then A.W else 0)
  safe := w.safe

end

variable {w : House A e} {v : Vista e} {H J : Qty} {a δ : ℚ}

local notation "φ" => fest w v H J a δ

variable (w v H J a δ) in
structure Permit (n : ℕ) (pilot : Mask S → Stencil s.q.Pair) : Prop where
  k : w.Standing
  j : w.Awards v H J
  clear : w.Clearance v H J a δ
  crosses : w.Crossings v H J
  apert (b) : 0 < (φ).aperture n b ∧ (φ).aperture n b ≤ a
  matchFees (c b) : A.Match w.z ((φ).fee n c b) ((φ).target n c b)
  adm (c) : (pilot c).Admissible w.safe
  reads {F G m} (d : Duet r (lx s) (ly s) F G m) (c) :
    (A.joint w.z F G).Backs (pilot c) ((φ).fee n c false) ∧
    (A.joint w.z F G).Detects (pilot c) 0 ((φ).fee n c false)

lemma permit [PrintingKit] (k : w.Standing) (j : w.Awards v H J)
    (clear : w.Clearance v H J a δ) (cr : w.Crossings v H J) :
    ∀ᶠ n in atTop, ∃ pilot, Permit w v H J a δ n pilot := by
  have ha : 0 < (a : ℝ) := by exact_mod_cast clear.pos
  have hw := k.valid.instruments.pos
  filter_upwards [yaw_tendsto.eventually_const_lt zero_lt_one,
    k.eagle.air.margin_tendsto.eventually (eventually_ge_atTop (A.W / a)),
    k.story.displace ha 0 le_rfl, k.story.displace ha _ hw.le,
    k.story.pilot ha] with n hn size lo hi hp
  have ht := k.eagle.air.depth_pos n
  have plays (c) :
      A.Play w.z w.safe 0 ((φ).fee n c false) ((φ).fee n c false) := by
    unfold Festival.fee
    rw [v.mark]
    exact hp c
  choose pilot adm read using plays
  refine ⟨pilot,k,j,clear,cr,?_,?_,adm,fun d c => read c _ _ (k.mounted d)⟩
  · have le : (φ).a n + A.W / (φ).τ n ≤ a := by
      show (yaw n : ℝ)*a + _ ≤ _
      apply le_sub_iff_add_le'.mp
      refine (div_le_iff₀ ht).mpr ?_
      linarith only [(div_le_iff₀ ha).mp size]
    rintro (_|_)
    · exact ⟨mul_pos hn ha,(le_add_of_nonneg_right (div_pos hw ht).le).trans le⟩
    · exact ⟨add_pos (mul_pos hn ha) (div_pos hw ht),le⟩
  · intro c b
    unfold Festival.fee
    rw [v.mark]
    cases b
    · simpa only [zero_div,add_zero] using! lo c
    · exact hi c

namespace Permit

variable {n : ℕ} {pilot : Mask S → Stencil s.q.Pair}
variable (u : Permit w v H J a δ n pilot)
include u

lemma room : v.b.k * (φ).a n ≤ δ :=
  (mul_le_mul_of_nonneg_left (u.apert false).2 u.j.sunny.K_pos.le).trans u.clear.margin

lemma pos : 0 < δ := by
  exact_mod_cast (mul_pos u.j.sunny.K_pos (u.apert false).1).trans_le u.room

lemma time : 0 < (φ).τ n := u.k.eagle.air.depth_pos n

variable [PrintingKit] {q : Call I} (c : (fest w v H J a δ).CallOK q)
include c

lemma valid : ((φ).seed q n pilot).Valid v.g v.b.k := by
  have wx := u.j.root (F := (φ).V q) u.pos c.plus rfl
  have we := u.j.satellite (G := (φ).early q) u.pos c.trial.east rfl
  have t := u.k.pair u.j c.trial u.pos u.pos rfl rfl
  refine {
    a_pos := (u.apert false).1
    T_pos := u.time
    W_pos := u.k.valid.instruments.pos
    v_room := u.room
    y_room := u.room
    y := u.j.satellite u.pos c.satellite rfl
    inc := wx.toGood
    v := wx.weighs
    alt := we.toGood
    ym := we.weighs
    safe := ?_
    switches := u.crosses.switch u.pos q c
    trial := t.toGood
    rectangle := t.rectangle
    falls := fun h => u.k.falls_paid c.trial h.2 _
    sweeps := ?_
    admissible := u.adm
    backs := fun i => (u.reads c.trial i).1
  }
  · intro f _ p
    obtain ⟨g,hg,rfl⟩ := v.paid p
    exact u.k.safe g hg.valid
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := v.paid hf.2
    exact fun l₁ l₂ l₃ =>
      (u.clear.drains le_rfl c.trial rfl rfl).sweeps g (.inr hg)
        l₁ l₂ (l₃.trans (u.apert false).2)

lemma deck {F x} (f : (φ).RootOK q F x) :
    (φ).Decked q n pilot F x := by
  have d := c.pair f
  have wd : ((φ).R q F).x = (x+δ) • H := by
    change F.x + δ • H = _
    rw [add_smul]
    exact congrArg (· + _) f.width
  have drain := u.clear.drains (le_add_of_nonneg_left f.pos.le) d wd rfl
  have px := add_pos f.pos u.pos
  have hroot := u.j.root px d.west wd
  have trades := u.crosses.trades (F := F) (G := (φ).V q)
    ⟨f.pos,u.pos,f.red,c.plus,d.west,c.fits f,f.width,rfl⟩
  refine {
    ready := ?_
    offset := fun i => u.k.offset v d i (u.apert false).1.le u.time
    close := fun i b => (u.k.mounted d).match_pay (u.matchFees i b).symm
    null := fun i hi b => drain.null i hi (u.apert b).1 (u.apert b).2 u.time
  }
  refine {
    root := u.j.root f.pos f.red f.width
    thick := hroot.toGood
    weighs := ?_
    par := .rfl
    blend := trades.blend
    wins := fun h₁ h₂ h₃ => trades.wins h₁ h₂ h₃
    pair := u.k.pair u.j d px u.pos wd rfl
    falls := u.k.falls_zero v d _
    falls_paid := fun _ p h => u.k.falls_twice v d p h.2 _
    sweeps := ?_
    detects := fun i => (u.reads d i).2
    deep := ?_
  }
  · simpa only [Rat.cast_add] using! hroot.weighs
  · exact fun b₁ b₂ b₃ => drain.sweeps 0 (.inl rfl) b₁ b₂ (b₃.trans (u.apert true).2)
  · exact ⟨map e.depth atTop,inferInstance,u.k.eagle.air.depth_tendsto,
      fun _ _ _ _ p h t _ => u.k.deeper v c.trial d p h.2 t⟩

lemma stall : (φ).Stall q n pilot := by
  refine ⟨?_,u.valid c,u.deck c⟩
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (u.apert false).1.le (u.apert false).2 v.g.dim)
    (mul_nonneg u.j.sunny.factor_pos.le (u.j.sunny.area_nn Ω))

end Permit

lemma license [PrintingKit] (k : w.Standing) (j : w.Awards v H J)
    (cross : w.Crossings v H J) (clear : w.Clearance v H J a δ)
    (pos : 0 < Worth.mass Ω Ω) :
    (φ).License where
  ok := k.valid
  slots := k.split.bisects
  sunny := j.sunny
  positive := by
    have av : (0:ℝ) < a := by exact_mod_cast clear.pos
    exact mul_pos (mul_pos j.sunny.factor_pos (v.area.symm ▸ pos))
      (pow_pos av v.g.dim)
  nominal := by
    have t : Tendsto (φ).a atTop (𝓝 (a:ℝ)) := by
      simpa only [one_mul] using! yaw_tendsto.mul_const (a : ℝ)
    exact tendsto_const_nhds.mul (t.pow v.g.dim)
  stalls q c := by
    filter_upwards [permit k j clear cross] with n p
    obtain ⟨pilot,u⟩ := p
    exact ⟨_,u.stall c⟩

public theorem Standing.kindled [PrintingKit] [Visibility]
    (k : w.Standing) (j : w.Awards v H J) (cross : w.Crossings v H J)
    (clear : w.Clearance v H J a δ) (σ : LongBridge.Scope (Worth.mass Ω) Ω) :
    Kindled r (lx s) (ly s) H (glow σ e w.z A.D.epoch.inn A.W a)
      (δ • H) (δ • J)
      (S.clock.kappa 0 s.w * Worth.mass Ω Ω * (a:ℝ)^S.clock.totalDim) := by
  rw [← v.mass]
  exact (license k j cross clear σ.pos).kindles σ

end House
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
