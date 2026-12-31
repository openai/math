module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Wrap
import OAI.Analysis.Langlands.Growth.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.MeshMore

/-!
# Winding fee relay

On the **same** pad, use the angular tags to pay for the two tags
of chamber motion, with Gaussian clip and list entropy errors.

The column angular read gives heat. We need cold of its complement.
Work with cold of the whole duo label (not including pad!), as the
static adjustment.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Scale} {P : Season m}

lemma Copies.comp {X Y A B : Type} {c : ℝ} {f : X → A} {g : X → B}
    (h : Copies c f g) (r : Y → X) : Copies c (f ∘ r) (g ∘ r) := by
  obtain ⟨C,cf,b,t,e⟩ := h
  exact ⟨C,cf,b ∘ r,t,fun _ _ => e _ _⟩

open Angular Square

namespace Modem
variable (m s)
abbrev pad (A) := (circle (m.band s)).prod A
abbrev setup (A) := (both m.d (m.band s)).prod A
abbrev table (A) := (m.duo s).prod (m.pad s A)
variable {m s}

def seating (A) (w : m.Couple s) :
    (m.table s A).Gate ((m.pack s).Solo.prod (m.setup s A)) :=
  ⟨{ toFun := fun ((y,z),(n,a)) =>
       let v := w (z,n)
       (v.1, ((v.2,y),a))
     invFun := fun (z,((n,y),a)) =>
       let v := w.symm (z,n)
       ((y,v.1),(v.2,a))
     left_inv := by rintro ⟨⟨y,z⟩,n,a⟩; simp
     right_inv := by rintro ⟨z,⟨n,y⟩,a⟩; simp }, trivial⟩

def wire (A) (w : m.Couple s) : Port (m.setup s A) (m.table s A) :=
  (Port.right _ _).trans (seating A w).symm.port

end Modem

namespace Station
variable (r : Station m s)

def along (A : Alphabet) (i : r.g.Addr) :=
  r.T.tag ((row (m.band s) (r.f.book.a i)).trans (.left _ A)) 1

def across (A : Alphabet) (i : r.g.Addr) :=
  r.T.tag ((col (m.band s) (r.f.book.b i)).trans (.left _ A)) 1

def answer (i : r.g.Addr) :=
  r.T.tag (Thermal.stock (r.action .high i)) 1

lemma col_ping (i) : r.ping .high i = r.T.heat _ (-1) + r.answer i :=
  (r.T.stock_cold _ _).symm

namespace Valid
variable {r}
variable (v : r.Valid P) {w : m.Couple s} (h : m.Coupled s r.f.gear w)
  (A : Alphabet)
include v h

open Channel

lemma along_dist (i) :
    dist (r.g.S.run (.left _ (m.pad s A)) (r.ping .low i))
      (r.g.S.run (Modem.wire A w) (r.along A i)) ≤ 1/s.M^2 := by
  rw [ping, along, Thermal.run_tag, Thermal.run_tag]
  apply v.noise (k := 94) (by decide)
  apply v.bound.copies
  exact (h.row _ (v.play.sound.row i)).comp (fun x : m.table s A =>
    ((x.1.2,x.2.1),x.1.1))

lemma across_dist (i) :
    dist (r.g.S.run (.left _ (m.pad s A)) (r.answer i))
      (r.g.S.run (Modem.wire A w) (r.across A i)) ≤ 1/s.M^2 := by
  rw [answer, across, Thermal.run_tag, Thermal.run_tag]
  apply v.noise (k := 94) (by decide)
  apply v.bound.copies
  apply Few.copies
  change Few (broad.cost s) (fun x : m.table s A =>
    (x.1.1 + r.f.col i x.1.2) -
    (x.1.1 + Square.across (r.f.book.b i) (w (x.1.2,x.2.1)).2))
  simp only [add_sub_add_left_eq_sub]
  have e : Square.across (n := m.band s) (r.f.book.b i) = m.woundCol s (r.f.book.b i) := by
    funext z j
    unfold Square.across Modem.woundCol
    rw [mul_comm]
  rw [e]
  exact (h.col _ (v.play.sound.col i)).comp (fun x : m.table s A => (x.1.2,x.2.1))

end Valid

abbrev fee (b : Box) : Fee (r.low b).toScreen := r.g.F.fee (r.g.box .low b)
abbrev leftPad (b : Box) (A : Alphabet) (D : r.g.Addr → r.g.S.Flag (m.duo s)) :=
  (r.low b).run (.left _ (m.pad s A)) ((r.low b).draw D)

namespace Valid
variable {r} {A : Alphabet}
variable (v : r.Valid P)
include v

lemma transport (w : m.Couple s) {b : Box}
    {D : r.g.Addr → r.g.S.Flag (m.duo s)} {F : r.g.Addr → r.g.S.Flag (m.setup s A)}
    {a k e} (h : Coupon (r.fee b) ((r.low b).draw F) a k e)
    (d : ∀ i, dist (r.g.S.run (.left _ (m.pad s A)) (D i))
      (r.g.S.run (Modem.wire A w) (F i)) ≤ 1/s.M^2) :
    Coupon (r.fee b) (r.leftPad b A D) a k (1/s.M^2 + e) := by
  have x := v.low_sound b
  apply (h.run (Modem.wire A w)).near
  rw [leftPad, ← x.route_const, ← x.route_const, x.route_draw, x.route_draw]
  exact x.dist_draw_le _ _ (by positivity) (fun i _ => d i)

lemma relay {b : Box} {a k e}
    (row : Coupon (r.fee b) ((r.low b).draw (r.along A)) a k e)
    (col : Coupon (r.fee b) ((r.low b).draw (r.across A)) a k e)
    {k' e' : ℝ} (hk : 0 ≤ k') (he : 0 ≤ e')
    (cold : Coupon (r.fee b) ((r.low b).play (r.T.heat (m.duo s) (-1))) 0 k' e') (q) :
    Coupon (r.fee b) (r.leftPad b A (r.ping q)) a (k' + k) (e' + (1/s.M^2 + e)) := by
  obtain ⟨w,h⟩ := v.play.live.couple
  cases q
  · exact (v.transport w row (v.along_dist h A)).mono le_rfl
      (le_add_of_nonneg_left hk) (le_add_of_nonneg_left he)
  · rw [leftPad, funext (r.col_ping), (v.low_sound _).draw_add,
      (v.low_sound _).draw_const, Rack.run_add]
    rw [← zero_add a]
    exact (cold.run _).add (v.transport w col (v.across_dist h A))

end Valid
end Station

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

/-!
# Angular tags on the mesh

The actual (not encoded) antenna directions control square fees.
Use them with the station's mesh as the pixel.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open ArithmeticIntersections
open Pitch _root_.Filter
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Scale} {P : Season m}
open Real Angular

private theorem fits {b : Pitch.Box} (h : s.Mid b) (hm : 1024 ≤ s.M)
    (w : exp (-s.M^83) ≤ b.band.len) :
    FitsBox (s.M^83) b ∧ (∀ t ∈ b.band.region, |t| ≤ s.M^81) := by
  have m : 1 ≤ s.M := by linarith
  have mp : 0 < s.M := by linarith
  have p : 4*s.M^70 ≤ s.M^81 := by
    calc
      _ ≤ s.M * s.M^70 := by gcongr; linarith
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ m (by decide)
  have p' : s.M^81 ≤ s.M^83 := pow_le_pow_right₀ m (by decide)
  have lt := b.band.lt
  have lo := h.left
  have hi : b.band.hi ≤ 0 := h.right.trans (neg_nonpos.mpr (by positivity))
  refine ⟨⟨abs_le.mpr ⟨by linarith, by linarith⟩, w, ?_⟩,
    fun t ⟨ht,ht'⟩ => abs_le.mpr ⟨by linarith, by linarith⟩⟩
  have i := log_le_log (by positivity) h.lower
  have j := log_le_log (mul_pos b.band.upper_pos b.pos) h.upper

  rw [one_div, log_inv, log_mul b.band.lower_pos.ne' b.pos.ne',
    FBand.lower, log_exp] at i
  rw [log_mul b.band.upper_pos.ne' b.pos.ne', FBand.upper, log_exp] at j
  have p2 : s.M^2 ≤ s.M^70 := pow_le_pow_right₀ m (by decide)
  have q := log_le_sub_one_of_pos (pow_pos mp 2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

namespace Station

variable (r : Station m s)

abbrev panel (b : Pitch.Box) : Tiles.Pixel (r.g.box .low b) where
  pane := r.g.Addr
  ne := ⟨r.g.C.tag 1⟩
  shape := r.g.C.cell _
  partition := r.g.C.partition _

namespace Valid
variable {r} {b : Pitch.Box}
variable (v : r.Valid P)
include v

lemma paint {A : Alphabet} (d : r.g.Addr → r.g.S.Flag A) :
    (r.panel b).paint r.g.F d = (r.low b).draw d := by
  apply (r.panel b).flag_ext v.sound.toSlotLaw
  intro i
  rw [(r.panel b).proj_paint v.sound.toSlotLaw]
  exact ((v.low_sound b).res_draw d i).symm

end Valid

def slip (m : Modem E) (s : Scale) (a : ℕ) (R : ℝ) :=
  2 * (a * (√(s.M^83 / log (m.band s)) + R⁻¹))

/-- Angular coupons for the along/across endpoints. Uniform radius guarantee. -/
def Spun (a : ℕ) (A : Alphabet) : Prop :=
  ∀ {b}, s.Mid b → exp (-(s.M^83)) ≤ b.band.len →
    ∀ R ∈ Set.Icc 1 (exp (s.M^83)),
    Coupon (r.fee b) ((r.low b).draw (r.along A)) R (2*price a R b) (slip m s a R) ∧
    Coupon (r.fee b) ((r.low b).draw (r.across A)) R (2*price a R b) (slip m s a R)

variable {r}

structure BandOK (m : Modem E) (s : Scale) (a : ℕ) : Prop where
  lo : a*s.M^83 ≤ log (m.band s)
  hi : log (m.band s) ≤ exp (s.M^83)
  twist : exp (-(s.M^110)) ≤ 1/(m.band s : ℝ)^3
  ratio : m.ratio s ≤ 2

section
variable (v : r.Valid P) {a : ℕ} (band : BandOK m s a)
  {C : Climate r.g.S}
  (tag : ∀ {A B} (p : Port A B) (t), r.T.tag p t = C.tag p (t/√(m.size s)))

include v band tag

open Square

private theorem cheap_coupon {A B : Alphabet} {α : r.g.K.Z → m.Note}
    {read : m.Note → Port B (both m.d (m.band s))}
    (cheap : Cheap r.g.F C (m.band s) α a (s.M^83) A read)
    (f : r.g.Addr → m.Note)
    (tune : ∀ z, |z.1.toAdd| ≤ s.M^81 → Tunes s (α z) (f (r.g.C.tag z)))
    {b : Pitch.Box} (hb : s.Mid b) (w : exp (-(s.M^83)) ≤ b.band.len)
    {R} (hR : R ∈ Set.Icc 1 (exp (s.M^83))) :
    Coupon (r.fee b)
      ((r.low b).draw (fun i => r.T.tag ((read (f i)).trans (.left _ A)) 1))
      R (2*price a R b) (slip m s a R) := by
  obtain ⟨fit,small⟩ := fits hb v.big w
  let d := √(m.ratio s)
  have dl : 1 ≤ d := (sqrt_one.symm.trans_le (sqrt_le_sqrt (m.ratio_lo s)))
  have dp : 0 < d := zero_lt_one.trans_le dl
  have dh : d ≤ 2 := (sqrt_le_sqrt band.ratio).trans (by norm_num)
  let F i := C.tag (read (f i)) (1/√(log (m.band s)))
  have cheap' : Coupon (r.fee b) ((r.low b).run (.left _ A) ((r.low b).draw F))
      R (price a R b) (a * (√(s.M^83 / log (m.band s)) + R⁻¹)) := by
    rw [← v.paint]
    exact ⟨R,le_rfl, cheap b fit .low (r.panel b) f (by
      intro i z hz j
      obtain ⟨hz',hz''⟩ := (r.g.C.mem_cell _ i z).mp hz

      subst i
      exact ((tune z (small _ ((mem_box ..).mp hz''))).error j).trans band.twist) R hR⟩
  have step := cheap'.scale dp.le
  have eq (i) : r.g.S.run (.left _ A) ((F i).scale d) =
      r.T.tag ((read (f i)).trans (.left _ A)) 1 := by
    have eq : F i = r.T.tag (read (f i)) d⁻¹ := by
      have de : d * √(m.size s) = √(log (m.band s)) := by
        rw [← sqrt_mul (zero_le_one.trans (m.ratio_lo s)), Modem.ratio,
          div_mul_cancel₀ _ (m.size_pos s).ne']
      rw [tag, ← one_div, ← div_mul_eq_div_div, de]
    rw [eq, Thermal.scale_tag _ _ _ dp.le, mul_inv_cancel₀ dp.ne', Thermal.run_tag]
  have x := v.low_sound b
  rw [← Rack.run_scale, ← x.draw_scale, ← x.route_const, x.route_draw, funext eq] at step
  have pr := zero_lt_one.trans_le hR.1
  refine step.mono (le_mul_of_one_le_left pr.le dl) ?_ ?_
  · refine mul_le_mul_of_nonneg_right dh ?_
    unfold price
    have := b.mass_pos
    have := b.band.lower_pos
    have := b.pos
    have := b.band.len_pos
    positivity
  · exact mul_le_mul_of_nonneg_right dh (by positivity)

end

lemma Valid.spun (v : r.Valid P) {a} (b : BandOK m s a) (h : r.Antenna a) :
    ∃ A, r.Spun a A := by
  obtain ⟨C,α,β,t,arm,tu⟩ := h
  obtain ⟨A,row,col⟩ := arm (m.band s) b.lo b.hi
  exact ⟨A,fun hb w _ hR =>
    ⟨cheap_coupon v b t row r.f.book.a (fun z h => (tu z h).1) hb w hR,
      cheap_coupon v b t col r.f.book.b (fun z h => (tu z h).2) hb w hR⟩⟩

end Station
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

/-! Wrapping the network. -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter Real
open Station Angular
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E}

section
variable {s : Scale} {P : Season m}

private lemma format_lower (b : Box) :
    b.mass * b.age * b.band.lower ≤ formatCost b := by
  rw [formatCost, mul_right_comm]
  apply le_mul_of_one_le_right
  · exact (mul_pos (mul_pos b.mass_pos b.band.lower_pos) b.pos).le
  rw [← exp_le_exp, exp_log (div_pos (by norm_num) b.band.len_pos)]
  apply (Real.exp_one_lt_d9.le).trans
  rw [le_div_iff₀ b.band.len_pos]
  exact (mul_le_mul_of_nonneg_left b.band.len_le (by norm_num)).trans
    (by norm_num [bandwidth])

private lemma price_le {l R} (lpos : 0 < l) (rp : 1 ≤ R) {b : Box} (lb : l ≤ b.band.len) (a) :
    2 * price a R b ≤ (2*((1+R)/l)^a) * formatCost b := by
  have r0 : 0 < R := zero_lt_one.trans_le rp
  rw [mul_assoc 2 _ (formatCost b), mul_comm _ (formatCost b), price]
  refine mul_le_mul_of_nonneg_left (mul_le_mul (format_lower b) ?_ ?_
    (formatCost_pos b).le) (by norm_num)
  · have := b.band.len_pos
    gcongr
  · have := b.band.len_pos
    positivity

private lemma offer {r : Station m s} (v : r.Valid P) {a : ℕ} {A}
    (sp : r.Spun a A) (ra : m.ratio s ≤ 2) {d} (fd : r.Funded d)
    {l k ε R t : ℝ} (lpos : exp (-(s.M^83)) ≤ l) (kp : 1 ≤ k) (Rk : k ≤ R)
    (cap : R ≤ exp (s.M^83)) (tp : 0 < t) (tall : (m.d:ℝ) * 2 + 1 ≤ t^2)
    (err : √(12*t^2*exp (-R)) + (1/s.M^2 + slip m s a R) ≤ ε) :
    r.Offers (m.pad s A) l k (2*(R*t)*d + 2*((1+R)/l)^a) ε := by
  intro q b hb lb
  have lp := (exp_pos _).trans_le lpos
  have rp := kp.trans Rk
  have r0 := zero_lt_one.trans_le rp
  obtain ⟨row,col⟩ := sp hb (lpos.trans lb) R ⟨rp, cap⟩
  have hc := r.T.hum_heat (m.duo s) (-1)
  rw [Modem.duo, Thermal.mass_prod, m.mass_foyer _ _ v.rate, v.mass,
    neg_sq, one_pow, one_mul] at hc
  have cold := Coupon.play_hum (r.fee b) _ hc t R tp
    ((add_le_add (mul_le_mul_of_nonneg_left ra (by positivity)) le_rfl).trans tall) r0.le
  have ht := (r.fee b).total_nonneg
  refine (v.relay row col (by positivity : 0 ≤ 2*(R*t)*(r.fee b).total)
    (Real.sqrt_nonneg _) (cold.mono (by positivity) le_rfl le_rfl) q).mono Rk ?_ err
  rw [add_mul, mul_assoc (2*(R*t))]
  exact add_le_add (mul_le_mul_of_nonneg_left (fd b) (by positivity))
    (price_le lp rp lb a)

end

variable {I : Type} {U : UFrame I} {s : Frame U}

lemma high (m : Modem E) (s : Frame U) :
    ∀ᶠ i in U.f, (s i).M^99 ≤ log (m.band (s i)) := by
  filter_upwards [m.size_big s] with i h
  exact h.trans ((one_le_div (m.size_pos _)).mp (m.ratio_lo _))

lemma band_ok (m : Modem E) (s : Frame U) (a : ℕ) :
    ∀ᶠ i in U.f, BandOK m (s i) a := by
  have cap : ∀ᶠ i in U.f, log (m.band (s i)) ≤
      ((s i).M^100+1)*log (Nat.card m.R) + (s i).M^90 + log 2 :=
    .of_forall (fun i => by rw [← m.size_eq]; exact m.band_est _)
  have h : ∀ᶠ i in U.f,
      (a:ℝ)*(s i).M^83 ≤ log (m.band (s i)) ∧
      log (m.band (s i)) ≤ exp ((s i).M^83) ∧
      3 * log (m.band (s i)) ≤ (s i).M^110 := by
    rw [eventually_and, eventually_and]
    refine ⟨?_,?_,?_⟩ <;> growth [cap, high m s, s.huge]
  filter_upwards [h,m.ratio_hi s,
    (show ∀ᶠ i in U.f, 1/(s i).M^8 ≤ 1 by growth [s.huge])] with i ⟨f,g,k⟩ r l
  refine ⟨f,g,?_,by linarith⟩
  rw [exp_neg, ← one_div]
  have p : 0 < (m.band (s i) : ℝ)^3 := pow_pos (by exact_mod_cast (m.band (s i)).pos) _
  apply one_div_le_one_div_of_le p
  rw [← log_le_log_iff p (exp_pos _), log_pow, log_exp]
  exact_mod_cast k

lemma radius {k t ε : ℝ} (h : 0 < ε) (a : ℕ) :
    ∃ R ≥ k, ∀ᶠ i in U.f,
      √(12*t^2*exp (-R)) + (1/(s i).M^2 + slip m (s i) a R) ≤ ε := by
  obtain ⟨R,kp,b⟩ : ∃ R ≥ k, √(12*t^2*exp (-R)) + 2*(a*R⁻¹) ≤ ε/2 := by
    -- use huge frame element
    have : ∀ᶠ i in U.f, √(12*t^2*exp (-(s i).M)) + 2*(a*(s i).M⁻¹) ≤ ε/2 := by
      growth [s.huge,h]
    obtain ⟨i,f,g⟩ := (this.and (show ∀ᶠ i in U.f, k ≤ (s i).M by growth [s.huge])).exists
    exact ⟨_,g,f⟩
  refine ⟨R,kp,?_⟩
  have : ∀ᶠ i in U.f,
      1/(s i).M^2 + 2*(a*√((s i).M^83 / log (m.band (s i)))) ≤ ε/2 := by
    growth [s.huge,high m s,h]
  filter_upwards [this] with i q
  unfold slip
  linarith only [q,b]

public theorem winding : Winding where
  wrap {E} _ _ {m I U s z} v a d dp h := by
    have b := band_ok m s a
    have pick : ∀ᶠ i in U.f, ∃ A, (z.r i).Spun a A := by
      filter_upwards [b,v.valid,h] with i bi vi hi
      exact vi.spun bi hi.1
    have : Nonempty Alphabet := ⟨Lab.ofFinite Unit⟩
    obtain ⟨A,sp⟩ := U.eventually_exists.mp pick
    refine ⟨fun i => m.pad (s i) (A i), ?_⟩
    intro l k ε lp kp ep
    let t := √((m.d:ℝ)*2 + 1)
    have tp : 0 < t := by unfold t; positivity
    obtain ⟨R,Rk,bnd⟩ := radius (s := s) (m := m) (k := k) (t := t) ep a
    have rp := (lt_of_lt_of_le zero_lt_one kp).trans_le Rk
    refine ⟨2*(R*t)*d + 2*((1+R)/l)^a, by positivity, ?_⟩
    have width : ∀ᶠ i in U.f, exp (-((s i).M^83)) ≤ l := by growth [lp,s.huge]
    have height : ∀ᶠ i in U.f, R ≤ exp ((s i).M^83) := by growth [s.huge]
    filter_upwards [v.valid,sp,h,b,width,height,bnd] with i vi spi hi bi wi ci ei
    exact offer vi spi bi.ratio hi.2 wi kp Rk ci tp (Real.sq_sqrt (by positivity)).ge ei

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
