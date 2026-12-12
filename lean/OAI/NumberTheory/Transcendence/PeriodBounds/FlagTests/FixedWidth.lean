module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Admissibility
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.WidthDescent
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemplateIdentification

/-!
# One width

Spread metric information additively (rates), and recover at half rates.
Thus we are back in the dense-widths setting.

The halving step uses the centering formalism for *wires* (in Hall),
and Euclidean comparison to propagate across signed templates in
the larger space. In particular we compare to doubling with the
second copy reversed, to get exactness along the antidiagonals.

Builds on e.g. RelayRay, Summit (Compass.Compare back/axes),
Circuit.Center, Year extension of Conjecture.Template.Width.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.PairingV
open OAI.NumberTheory.Transcendence.Schanuel Circuit Screen Deck GHZ.Apartment CAT

variable [ColdSwitchLaws] [Slate] {ι : Type}
variable {C : PriceSystem ι} {b : ColdModel C.mood} {v : ι → Tensor.Flat.Profile}
variable (h : PairingV C b v) {X Y : Safe C.mood} (hx : X.Warm) (hy : Y.Warm)

private abbrev eye (X : Safe C.mood) (g : Color X) := (live C).camp X g

include h hx

private lemma exact_single (wx : (live C).Spot X) (g : Color X) :
    ∀ p q, Exact (eye X g).area (eye X g).single p q :=
  ((h.light.spring hx g).full ((camp_pos g).mpr wx)).single

variable (g : Color X) (k : Color Y)

omit h hx in
private abbrev duet (z : Duo × Duo) :=
  (solo X g z.1).prod (solo Y k z.2)

omit h hx in
private abbrev mapD (z : Duo × Duo) :=
  (live C).view (duet g k z)

omit h hx [Slate] in
private lemma diagMap (p : Duo) :
    mapD g k (p,p) = (eye (X ◇ Y) (fun i => prodAdd (g i) (k i))).single p :=
  (live C).view_eq (Track.lat_signed_prod ..)

section
include hy

private lemma duetCheap :
    Cheap Set.univ ((eye X g).area.add (eye Y k).area) (mapD g k) := by
  have freeze (z : Duo × Duo) : ColdFrame b (duet g k z) :=
    let x := h.toRealizesProfiles.frost hx (plays_solo X g z.1)
    let y := h.toRealizesProfiles.frost hy (plays_solo Y k z.2)
    ⟨x.lit.prod y.lit,x.frame.prod y.frame⟩
  rintro ⟨p,q⟩ ⟨r,s⟩ - -
  apply (pow_le_pow_left₀ dist_nonneg (h.dist_le (freeze _) (freeze _)) 2).trans
  have x := h.toRealizesProfiles.shiny.tentGeometryLaws.gem_solo hx g
  have y := h.toRealizesProfiles.shiny.tentGeometryLaws.gem_solo hy k
  exact ((x p).dist_prod_sq (x r) (y q) (y s)).trans
    (congrArg₂ _ (h.toRealizesProfiles.shiny.single_iso hx g p r)
      (h.toRealizesProfiles.shiny.single_iso hy k q s)) |>.le

omit h [Slate] in
private lemma diagValue (p q : Duo) :
    Exact ((eye X g).area.add (eye Y k).area) (mapD g k) (p,p) (q,q) ↔
    let T := eye (X ◇ Y) (fun i => prodAdd (g i) (k i))
    Exact T.area T.single p q := by
  simp only [Exact, diagMap, Form.add, Tent.area_d, eye, camp, (hx.hasRate.pair hy.hasRate).rate]
  constructor <;> intro w <;> rw [w] <;> ring

lemma spot_prod (wx : (live C).Spot X) (wy : (live C).Spot Y) :
    (live C).Spot (X ◇ Y) := by
  let g := hue X
  let k := hue Y
  have x := h.light.frame_solo hx g
  have y := h.light.frame_solo hy k
  apply (camp_pos (X := X ◇ Y) (fun i => prodAdd (g i) (k i))).mp
  intro p q _ _
  apply (diagValue hx hy g k p q).mp
  exact GHZ.Apartment.axes (h.duetCheap hx hy g k)
    (fun a d c => (congrArg (· ^ 2) ((x a).dist_prod (x d) (y c))).trans
      (h.exact_single hx wx g a d))
    (fun a d c => (congrArg (· ^ 2) ((x a).dist_left (y d) (y c))).trans
      (h.exact_single hy wy k d c))
    (p,p) (q,q)

end

-- Wire distances recovered via two known powers.

omit h hx in
private abbrev wirePoint (X : Safe C.mood) (t : ℝ) :=
  (live C).cell (Track.wireAt X t)

private lemma wirept_sharp (t : ℝ) : (live C).Sharp (Track.wireAt X t) :=
  sharp_wire (by rw [InFrame, ← (live C).display_diag]
                 exact Year.hot h hx.hasRate ⟨t,t,le_rfl⟩)

private lemma doubled (t : ℝ) : wirePoint (X ◇ X) t = wirePoint X t ⊠ wirePoint X t :=
  Zone.ext (((h.wirept_sharp (hx.pair hx) t).val.trans ((live C).display_wire_prod ..).symm).trans
    ((h.wirept_sharp hx t).val_prod (h.wirept_sharp hx t)).symm)

private lemma wirept_iff (a b : ℝ) :
    Exact (eye X g).area (eye X g).single (a,a) (b,b) ↔
      dist (wirePoint X a) (wirePoint X b)^2 = X.rate * (a-b)^2 := by
  unfold Exact eye wirePoint
  rw [(h.wirept_sharp hx a).dist (h.wirept_sharp hx b), single_diag,single_diag,Tent.area_d]
  ring_nf

private lemma wd (wx : (live C).Spot X) (a b : ℝ) :
    dist (wirePoint X a) (wirePoint X b)^2 = X.rate * (a-b)^2 :=
  (h.wirept_iff hx (hue X) ..).mp (h.exact_single hx wx _ _ _)

private lemma centered (wx : (live C).Spot X) (a b : ℝ) :
    Circuit.Balanced (wirePoint X a) (wirePoint X b) := by
  rw [Circuit.Balanced, ← h.doubled hx, ← h.doubled hx,
    h.wd (hx.pair hx) (h.spot_prod hx hx wx wx), h.wd hx wx,
    (hx.hasRate.pair hx.hasRate).rate]
  ring

section
variable (wx : (live C).Spot (X ◇ X))
include wx

private lemma main_diag (u t : ℝ) :
    Exact (eye X g).area (eye X g).single (u,u) (t,t) := by
  have k := h.centered (hx.pair hx) wx u t
  rw [balanced_iff,h.doubled hx,h.doubled hx,pairing_double,mul_eq_zero,
    ← balanced_iff] at k
  have z := k.resolve_left (by norm_num)
  rw [Circuit.Balanced, ← h.doubled hx, ← h.doubled hx, h.wd (hx.pair hx) wx,
    (hx.hasRate.pair hx.hasRate).rate] at z
  rw [h.wirept_iff hx]
  linarith

-- Using a gate flipping just the second factor, the doubled template
-- versus this reflected version reveals the reversal distance in X.
private lemma across (p : Duo) :
    Exact (eye X g).area (eye X g).single p p.swap := by
  let Q := (eye X g).area
  have diag (a b : Duo) : Exact (Q.add Q) (mapD g g) (a,a) (b,b) :=
    (diagValue hx hx g g a b).mpr (h.exact_single (hx.pair hx) wx _ _ _)
  have fr := h.light.frame_solo hx g
  have radial : Exact (Q.add Q) (mapD g g) (p,p.swap) (0,0) := by
    obtain ⟨l,F⟩ := (live C).has_reversal h.armed hx g
    have twist (a : Duo) : (live C).Link (duet g g (a,a)) (duet g g (a,a.swap)) (idG ⨷ l) :=
      ((live C).link_id _).prod (F ..)
    have e : dist (mapD g g (p,p.swap)) (mapD g g (0,0)) =
        dist (mapD g g (p,p)) (mapD g g (0,0)) :=
      (twist p).dist (twist 0) ((fr p).prod (fr p)) ((fr 0).prod (fr 0))
    rw [Exact,e,diag]
    simp [Q, Form.add, Tent.area_d, add_comm]
  have t := (h.duetCheap hx hx g g).back trivial trivial (diag p (mirror p 0))
    (z := (p,p.swap)) trivial halfTime (by norm_num) trivial
  rw [blend_pair,blend_mirror] at t
  have z := (t radial).symm
  erw [Exact,mapD,mapD,(fr p).dist_left (fr p) (fr p.swap)] at z
  simpa [Exact, Form.add, Form.self] using z

lemma spot_of_double : (live C).Spot X := by
  let g := hue X
  have cheap := (h.light.spring hx g).single
  have mid (p : Duo) :
      blend p p.swap halfTime = ((p.1+p.2)/2,(p.1+p.2)/2) := by
    ext <;> simp [blend] <;> ring
  apply (camp_pos g).mp
  intro p q _ _
  apply cheap.back trivial trivial (h.across hx g wx q) trivial halfTime (by norm_num) trivial
  rw [mid]
  apply Exact.symm
  apply cheap.back trivial trivial (h.across hx g wx p) trivial halfTime (by norm_num) trivial
  rw [mid]
  exact h.main_diag hx g wx _ _

end

private lemma half (w : (live C).Spot X) :
    ∃ Y : Safe C.mood, Y.Warm ∧ Y.rate = X.rate/2 ∧ (live C).Spot Y := by
  obtain ⟨Y,Z,hy,hz,r,-,⟨e⟩⟩ := Block.halves hx
  have hy' := hy.pair hy
  have hr := (((hy.hasRate.pair hy.hasRate).pair r).equiv e).rate
  refine ⟨Y,hy,by linarith,h.spot_of_double hy ((Year.spot_iff h hy').mpr ?_)⟩
  intro p q t
  let T := Year.test p q t h
  have k := T.pad hy' hz
  rw [r.rate,Real.sqrt_zero,mul_zero,T.equiv (hy'.pair hz) hx e,(Year.spot_iff h hx).mp w] at k
  exact dist_le_zero.mp k

private lemma shrink (w : (live C).Spot X) (n : ℕ) :
    ∃ Y : Safe C.mood, Y.Warm ∧ Y.rate = X.rate * (1/2)^n ∧ (live C).Spot Y := by
  induction n with
  | zero => exact ⟨X,hx,by simp,w⟩
  | succ n ih =>
    obtain ⟨Y,hy,r,s⟩ := ih
    rw [pow_succ, ← mul_assoc, ← r,mul_one_div]
    exact h.half hy s

private lemma scale (w : (live C).Spot X) (n : ℕ) :
    ∃ Y : Safe C.mood, Y.Warm ∧ Y.rate = (n+1) • X.rate ∧ (live C).Spot Y := by
  induction n with
  | zero => exact ⟨X,hx,by simp,w⟩
  | succ n ih =>
    obtain ⟨Y,hy,r,s⟩ := ih
    rw [succ_nsmul, ← r]
    exact ⟨_,hy.pair hx,(hy.hasRate.pair hx.hasRate).rate,h.spot_prod hy hx s w⟩

theorem admissibleTracks {L : ℕ} (ha : C.fire.Allows L) (hl : 1 < L)
    (hx0 : 0 < X.rate) : AdmissibleTracks C X where
  frame hab := Year.hot h hx.hasRate ⟨_,_,hab⟩
  win w := by
    apply h.league_of_spot
    refine Year.all h ha hl ?_
    intro a d h0 lt
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
      (div_pos (sub_pos.mpr lt) hx0) (show (1:ℝ)/2 < 1 by norm_num)
    obtain ⟨Y,hy,r,s⟩ := h.shrink hx w n
    have hr : Y.rate < d - a := r.trans_lt ((lt_div_iff₀' hx0).mp hn)
    have hy0 : 0 < Y.rate := r.symm ▸ (by positivity)
    obtain ⟨Z,hz,q,u⟩ := h.scale hy s ⌊a / Y.rate⌋₊
    refine ⟨Z,hz,?_,?_,u⟩ <;> rw [q,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    · exact ((div_lt_iff₀ hy0).mp (Nat.lt_floor_add_one _)).le
    · have := (le_div_iff₀ hy0).mp (Nat.floor_le (div_nonneg h0 hy0.le))
      linarith only [this,hr]

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.PairingV

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

theorem FlagAdmissibility.of_prerequisites [ColdSwitchLaws] [Slate] : FlagAdmissibility :=
  ⟨inferInstance, fun h ha hl _ hx => h.V.admissibleTracks hx ha hl⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
