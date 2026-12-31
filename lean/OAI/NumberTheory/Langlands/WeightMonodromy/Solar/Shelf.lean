module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Shop
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Roll
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.License
public import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Sell
public import OAI.NumberTheory.Langlands.LMS.HaveScreen.ScreenAPI
public import OAI.NumberTheory.Langlands.LMS.Stage.GaussianExtension.ExtensionAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.SensorAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Compass
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Blade.PulseBand
import OAI.NumberTheory.Langlands.WeightMonodromy.Solar.Visor

/-!
# Main assembly for Solar Shop
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Solar


open EN Thread LMS Analysis.Langlands.Square

section

variable {R : Type} [CommRing R] {G : Geo finiteKit}

abbrev Pipe (P : Port R) (G : Geo finiteKit) := Beam finiteReg area P.M.sys P.M.square G

namespace Pipe

variable {P P' : Port R}

def input (f : Pipe P G) : Input P.T G := ⟨P.M,f⟩

def still (f : Pipe P G) (A : Lab finiteKit) (o : A → R) (g : MT.Image) :=
  f.input.ray A 0 g (P.tint o)

def glass (f : Pipe P G) (A : Lab finiteKit) (B : Bose.Body) :=
  f.wk A (P.M.poly _ B)

def atPort (f : Pipe P G) (e : P = P') : Pipe P' G := e ▸ f

lemma still_eq (f : Pipe P G) (e : P = P') :
    (f.atPort e).still = f.still := by cases e; rfl

lemma glass_eq (f : Pipe P G) (e : P = P') :
    (f.atPort e).glass = f.glass := by cases e; rfl

lemma jensen {C : Ac.{0}} [Tensor C] [Rows C] {S : LMS C}
    {F : SGFun finiteKit.groupoid (Row.core C)} {L : LiftGeo G S F}
    (f : Pipe P G) (e : P = P') (h : f.Jensen L) : (f.atPort e).Jensen L := by
  cases e
  exact h

end Pipe
end

section

variable {R : Type} [CommRing R]
  {P : Port R} [SensorAPI] [PictureAPI]
  (A : Lab finiteKit) {y : A → R} (b : Blade)

lemma flash_dist {q} (hq : 2 ≤ q) (h : P.T.Slot q (P.tint y))
    {s t} (hs : 0 ≤ s) :
    dist ((P.flash A y b s).pt P.M) (P.M.square _ t)^2 =
      logCard A * (0 : Bose.Body).energy (.square t) +
      Bose.excessEnergy 0 (.square t) (s • b.pulse) 0 := by
  rw [Port.flash, Model.square, ← PictureAPI.body_poly,
    ← P.T.sensorOne_zero A _ (P.tint y)]
  exact P.M.sensorLaw.metricOne A h _ _ (b.band hq hs) (.zero b.a_pos _)

lemma flash_scale {q} (hq : 2 ≤ q) (h : P.T.Slot q (P.tint y))
    {s t r} (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 ≤ r) :
    dist ((P.flash A y b (r*s)).pt P.M) (P.M.square _ (r*t)) =
      r * dist ((P.flash A y b s).pt P.M) (P.M.square _ t) := by
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [mul_pow, flash_dist A b hq h (mul_nonneg hr hs), flash_dist A b hq h hs]
  have t' := mul_nonneg hr ht
  have ex : Bose.excessEnergy 0 (.square (r*t)) ((r*s) • b.pulse) 0 =
      r^2 * Bose.excessEnergy 0 (.square t) (s • b.pulse) 0 := by
    rw [Bose.excessEnergy, Bose.excessEnergy, ← MeasureTheory.integral_const_mul]
    congr 1
    funext z
    simp only [Bose.Body.square_apply _ t', Bose.Body.square_apply _ ht, Bose.Body.zero_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  have sq {u : ℝ} (hu : 0 ≤ u) :
      (0 : Bose.Body).energy (.square u) = area*u^2 := by
    simpa using Bose.Body.energy_square le_rfl hu
  rw [ex, sq t', sq ht]
  ring

end

variable {P : GField} {s : Finset (FinPlace P)}
variable {emb : ∀ v : FinPlace P, P →+* Cp v.p}

structure Shelf (a : License P s emb) where
  D : Shop P s
  pipe (v) : Pipe (a.O v) (D.W.loc v)
  still (A : Lab finiteKit) (o : A → a.R) (v) (hv : v ∈ s) (g : MT.Image)
      (c : A → Cp v.p) (hc : (a.here v hv).port.tint o = fun _ => c) :
    (pipe v).still A o g =
      (D.input v hv).ray A 0 g (fun _ => c)
  polished : Polished D
  sell (A : Lab finiteKit) (y : A → a.R) (L) (hy : Shoot a.O A y L) (b : Blade) :
    ∃ x : State D.W.gen A,
      D.W.height x ≤ ↑(b.fee L / area : ℝ) ∧
      ∀ v {t}, 0 ≤ t → D.W.sun v (dilate t x) =
        (pipe v).input.showPanel ((a.O v).flash A y b t)

lemma Shelf.paid [DaybreakAPI] [Bose.FreshAPI] [TradingAPI] [PictureAPI]
    {a : License P s emb} (S : Shelf a) : S.D.Paid emb where
  disk A y L hL hy house q v hv := by
    obtain ⟨o, B, z, loc, star, abs, shoot⟩ := a.pad A y L hL hy house q v hv
    let mix : A.prod B → a.R := fun p => o p.1 + z p.2
    have add (j) : (a.O j).tint mix = fun t p => (a.O j).tint o t p.1 + (a.O j).tint z t p.2 :=
      funext fun t => funext fun p => map_add ((a.O j).cast t) _ _
    have eq (j) (hj : j ∈ s) :
        (a.here j hj).port.tint o = fun _ x => emb j (y x) :=
      funext fun t => funext (loc j hj t)
    let c (j) : Combo (S.D.W.loc j) A B := {
      K := (a.O j).K
      T := (a.O j).T
      input := (S.pipe j).input
      y := (a.O j).tint o
      z := (a.O j).tint z
      sz := abs j
      joint := by rw [← add j]; exact shoot.slot j }
    refine DaybreakAPI.disk {
      cel := c
      nonneg := hL
      base := ⟨a.O.base, hv.two_le, star⟩
      local_hit := ?_
      local_still := ?_
      budget := ?_ }
    · intro j hj k slot
      refine ⟨slot.two_le, ?_⟩
      change (a.O j).T.Slot k ((a.O j).tint o)
      rw [a.eq j hj, eq j hj]
      exact (a.here j hj).rated.slot slot
    · intro j hj g t
      exact S.still A o j hj _ _ (eq j hj)
    · intro b
      obtain ⟨x, hx, he⟩ := S.sell _ mix _ shoot b
      refine ⟨x,hx,?_⟩
      intro j t ht
      rw [he j ht, Port.flash, add]
      rfl
  lens A := free_lens A S.polished

variable [SensorAPI] [PictureAPI] [ThreadAPI] [PolygonAPI] [HomogeneityAPI]
  [MundaneAPI] [DetectorAPI]

lemma ofScreen (a : License P s emb) (o : Optics a.O)
    {W : World finiteKit (FinPlace P)}
    (S : o.compass.Screen finiteReg area W)
    (gw : GoodWorld W)
    (rate : ∀ p, HasRate (W.geo p) 1)
    {n} (hn : n = fun v : FinPlace P => v.toPlace.weight)
    {C : Ac.{0}} [Tensor C] [Rows C] {T : Stage C n}
    (st : T.Stable) {F} (L : Lift W T F) (iso : L.Isometric) (mix : L.Mixes)
    (jensen : ∀ v, (S.beam v).Jensen (L.loc v)) : Nonempty (Shelf a) := by
  subst n
  let pipe (v) : Pipe (a.O v) (W.loc v) := S.beam v
  let atHere (v) (hv) := (pipe v).atPort (a.eq v hv)
  let D : Shop P s := {
    W := W
    good := gw
    rate := rate
    C := C
    S := T
    stable := st
    F := F
    lift := L
    isometric := iso
    mixes := mix
    T := fun v hv => (a.here v hv).T
    rated := fun v hv => (a.here v hv).rated
    input := fun v hv => (atHere v hv).input
    jensen := fun v hv => Pipe.jensen (pipe v) (a.eq v hv) (jensen v) }
  refine ⟨D,pipe,?_,?_,?_⟩
  · intro A o v hv g c hc
    change (pipe v).still _ _ _ = _
    rw [← (pipe v).still_eq (a.eq v hv), Pipe.still, hc]
    rfl
  · intro A B
    obtain ⟨x,hx,he⟩ := S.realize A (o.cap_poly _ B) (o.flat_poly _ B)
      (a.O.star.M.rk_poly ..)
    rw [zero_div, EReal.coe_zero] at hx
    refine ⟨x,hx,?_⟩
    intro v hv t ht
    change W.sun v (dilate t x) =
      ((pipe v).atPort (a.eq v hv)).glass A (t • B)
    rw [Pipe.glass_eq]
    exact he v ht
  · intro A y L hy b
    apply S.realize A (DetectorAPI.blade o hy b)
    · intro j s t r hs ht hr
      obtain ⟨q,hq,h⟩ := hy.slot j
      exact flash_scale A b hq h hs ht hr
    · obtain ⟨q,hq,h⟩ := hy.slot a.O.base
      exact (a.O.star.M.sensorLaw.validOne A h _ (b.band hq zero_le_one)).rank

public theorem shop [LicenseAPI] [OpticsAPI] [Bose.FreshAPI] [TradingAPI] [DaybreakAPI]
    [HaveScreen] [Stage.GaussianExtension]
    (control : ∀ G : Geo finiteKit, Control G) : ShopAPI where
  make P s emb he := by
    obtain ⟨a⟩ := LicenseAPI.license P s emb he
    obtain ⟨o⟩ := OpticsAPI.optics a.O
    have pos (v) : 0 < a.O.wt v := by rw [a.wt]; exact v.toPlace.weight_pos
    obtain ⟨S, angel, _, get⟩ :=
      HaveScreen.mkStage o.compass pos finiteReg o.triangular area_pos
    obtain ⟨C, _, _, T, st, j, hp, getOutput⟩ := Stage.GaussianExtension.extend S
    obtain ⟨O⟩ := getOutput _ angel
    obtain ⟨scr, jen⟩ := get j hp O
    have rate (p) : HasRate (O.W.geo p) 1 := by
      let i := a.O.base
      let inp : Input (a.O i).T (O.W.loc i) := ⟨(a.O i).M,scr.beam i⟩
      intro A
      rw [one_mul, O.rate, ← O.rate (.loc i)]
      exact inp.pictureLaw.rate A
    obtain ⟨d⟩ := ofScreen a o scr (O.good (fun _ => control _)) rate a.wt
      st O.L O.isometric O.mixes jen
    exact ⟨d.D,d.paid⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Solar
