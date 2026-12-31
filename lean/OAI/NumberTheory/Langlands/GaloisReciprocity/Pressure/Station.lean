module

import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Holds
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Port
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Showroom
public import OAI.ArithmeticGeometry.Langlands.BranchAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Velocity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Hit

/-!
# Wave service of a port on a marked station
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open ArithmeticGeometry.Langlands


open ArithmeticIntersections Arith Mixed Meters EN Annuli Patch
open scoped _root_.NumberField

variable [HaveSun]

/-- The arithmetic inputs. -/
structure Campus (B : Base) [B.R.Full] where
  T : PlaceTower
  s : Spindle B.R
  d : Flow B s
  N : Sky finiteKit B.R
  G : GLift N
  M : Sky.Screen B N (Physical.script T)

variable {B : Base} [B.R.Full]

namespace Campus

variable (c : Campus B)

def mark : Marking B := c.d.marking c.T ⊔ c.M.mark c.G Physical.stencil

structure Good : Prop where
  slots : c.s.Valid B.pal Set.univ 1
  flow : c.d.Good c.T
  sky : c.G.Good
  screen : c.M.Valid Set.univ Physical.rate 1
  joint : c.mark.Joint

end Campus

/-- One evaluation, one width. -/
structure Station (c : Campus B) (p : Nat.Primes) (F : GField) where
  e : (B.prime p).Eval
  w : ℝ
  pos : 0 < (c.s.X w).rank
  addr : F →+* Cp p
  copies : ℕ




variable {p : Nat.Primes} {F : GField} {I : Type}

namespace Patch
omit [HaveSun]

section
variable {Z : Type} (k : Patch F Z I)

def request (ℓ L : ℝ) (π : 𝓞 F) (i : I) : Request F where
  g := k.g i
  π := π
  x := k.x
  ℓ := ℓ
  a := k.amp * L
  b := k.amp * L
  A := 0

variable {k} {σ : F →+* Cp p} {z π n}

lemma Roots.depth (h : k.Roots σ z π n) (i : I) :
    Depth p (z i) (n:ℝ)⁻¹ := by
  unfold Depth
  rw [← Tilt.norm_sharp, h.sharp, (h.uniform i).norm, one_div]

lemma Roots.hits [BoxBranchAPI] (h : k.Roots σ z π n) (ℓ L) (i j : I) (d) :
    (k.request ℓ L π i).Hits σ 0 (k.g j) (cpTeich (z j)) d := by
  have hr : (k.request ℓ L π i).Return σ 0 (k.g j) := by
    unfold Request.Return Request.sheet
    rw [neg_zero, (BoxBranchAPI.branch ..).sheet_iff _ _ le_rfl]
    simpa [request] using h.congr j i
  have hn := (h.uniform i).pos
  rw [hr.hits_iff ⟨n, h.uniform i⟩ (Counter.isRoot hn (h.depth j))]

  have hz : ‖z j‖ ≤ 1 := by
    rw [← pRad_zero p]
    exact (h.depth j).trans_le (pRad_le_pRad.mpr (by positivity))
  unfold Request.error
  rw [neg_zero, Ainf.thetaIterate_zero, cpTeich_eq hz, Ainf.theta_teichmuller]
  change ‖Mixed.σ _ _ (π : F) - (z j).sharp‖ ≤ _
  rw [h.sharp, sub_self, norm_zero]
  exact pRad_nonneg ..

variable (k) (p) (ℓ L : ℝ) (π : 𝓞 F) (i : I)

lemma rate : (k.request ℓ L π i).rate p = k.rod p * L := by
  simp [request, Request.rate, rod, scale]
  ring

lemma level (j : I) (s : ℝ) :
    (k.request ℓ L π i).level p 0 (k.g j) s =
      k.rail ℓ j (L*(1-s)) := by
  simp [Request.level, request, Request.leg, rail, Price.leg, ← mul_assoc, mul_sub]

lemma fits {w} (ha : 0 < k.amp) (hl : 0 < L)
    (hp : 0 < ℓ) (hs : ℓ ≤ Real.log (p : ℕ)) (hw : k.u ℓ * L < w) :
    (k.request ℓ L π i).Fits p w := by
  refine ⟨Profile.Step.zero, mul_pos ha hl, le_rfl, hp, hs, ?_⟩
  simpa [request, Request.area, u, grain, mul_comm, mul_left_comm, mul_assoc] using hw

end

private lemma choose_length {u Q h w : ℝ} (hu : 0 < u) (hh : 0 < h)
    (hw : u * Q < w) : ∃ L, Q < L ∧ u*L < w ∧ w-u*L ≤ h*u := by
  have hq : Q < w/u := (lt_div_iff₀' hu).mpr hw
  obtain ⟨L,hl,hl'⟩ := exists_between (max_lt hq (sub_lt_self (w/u) hh))
  refine ⟨L, (max_lt_iff.mp hl).1, (lt_div_iff₀' hu).mp hl', ?_⟩
  have := (div_lt_iff₀ hu).mp (sub_lt_iff_lt_add.mp (max_lt_iff.mp hl).2)
  linarith

end Patch

variable [EvalRank] [EvalConvolution]
  {c : Campus B}
namespace Station

variable (s : Station c p F) (ι W : Type) [Fintype ι] [AddCommGroup W] [Finite W]

abbrev X := (c.s.X s.w).row s.pos
abbrev Y := tagRow c.G ι W s.copies

@[instance_reducible]
def port : Port p F ι W where
  a := field s.e s.X (s.Y ι W) (c.G.dim ..)
  w := s.w
  copies := s.copies
  venue := Showroom.venue s.e c.G c.mark
  addr := s.addr
  slot := c.s.slot s.w F
  ink := tagScore c.G s.copies

variable {ι W} {k : Patch F (Marker.Tag ι W) I}

/-- One checked voucher with choices. -/
structure Cast (k : Patch F (Marker.Tag ι W) I) (ℓ : ℝ) where
  i : I
  h : ℝ
  z : I → RootSpace p
  t : Ticket (RootSpace p) I (s.port ι W).StateSpace
  L : ℝ
  π : 𝓞 F
  n : ℕ

variable {s} {ℓ : ℝ}

namespace Cast

variable (d : s.Cast k ℓ)

def req := k.request ℓ d.L d.π d.i

def counter : Counter p s.e s.X (s.Y ι W) F I (s.port ι W).StateSpace where
  t := d.t
  put := Showroom.put s.e c.G
  stream := c.d.stream s.w p s.addr d.req
  u := k.u ℓ
  σ := k.rod p
  L := d.L
  z := d.z
  δ := k.δ
  color := k.g
  ι := s.addr
  r := d.req
  q := c.s.target s.w p d.req
  ram := d.n


variable [Fintype I]

structure Ok (S : Study (RootSpace p)) (T H D C η : ℝ) : Prop where
  campus : c.Good
  valid : (s.port ι W).Valid k T H D C η d.h d.z d.t
  roots : k.Roots s.addr d.z d.π d.n
  line : S.Domain Set.univ
  coord : S.RegOn Set.univ id
  allowed : Flow.Allowed B c.T s.w s.e s.addr d.req
  unit : 0 < k.u ℓ
  height : 0 < k.rod p
  length : 0 < d.L
  more : 3*T < d.L
  excess : s.w - k.u ℓ * d.L ∈ Set.Icc 0 (d.h*k.u ℓ)
  cap : 0 < C
  eta : 0 < η

variable {d} {S : Study (RootSpace p)} {T H D C η : ℝ}

namespace Ok
variable (g : d.Ok S T H D C η)
include g

private theorem visible :
    d.counter.Visible S (c.mark p s.e) where
  line := g.line
  coord := g.coord
  joint := g.campus.joint p s.e
  active a := by
    intro V U hu path hp
    have h : c.d.marking c.T ≤ c.mark := le_sup_left
    apply h p s.e V U _
    exact c.d.visible g.allowed s.pos a hu hp
  passive j hj x hx := g.valid.admits j hj x hx S g.coord
  open_dom := g.valid.ticket.open_dom


private lemma spare : d.counter.spare = s.w - k.u ℓ * d.L := by
  have hv := g.campus.slots.holds
    ((mul_pos g.unit g.length).le.trans (sub_nonneg.mp g.excess.1))
  change (c.s.X s.w).rank - k.u ℓ * d.L = _
  rw [hv.rank, one_mul]

variable [BoxBranchAPI] [BT.AptAPI.{0}]

private theorem stock :
    d.counter.Stock ((s.port ι W).boat k ℓ).rail d.h T := by
  have hn := (g.roots.uniform d.i).pos
  have dep (z : RootSpace p) (hz : BLine.pt z ∈ d.t.market.dom) :
      Depth p z (d.n:ℝ)⁻¹ := by
    have hz' := g.valid.dom d.i _ hz
    rw [BLine.pt_apply, dist_zero_right] at hz'
    exact hz'.trans (g.roots.depth d.i)
  refine {
    u := g.unit
    scale := g.height
    width := g.length
    more := g.more
    excess := by rw [g.spare]; exact g.excess
    tol := g.valid.h_pos
    rate := k.rate ..
    at_loc := g.roots.uniform d.i
    ram := hn
    radius := dep _
    hits i r := g.roots.hits ..
    level := ?_
    fulfills := g.campus.flow.fulfills g.campus.slots g.allowed
    ray z hz := g.visible.act_ray hn (dep z hz)
    velocity := ?_ }
  · intro i v _
    exact congrArg (c.s.slot s.w F)
      (Patch.level (p:=p) (k:=k) ℓ d.L d.π d.i i v)

  · intro z hz
    have joint : (c.d.marking c.T).JointAt p :=
      (g.campus.joint p).mono ((show c.d.marking c.T ≤ c.mark from le_sup_left) p)
    refine (g.campus.flow.velocity g.campus.slots joint g.allowed s.pos ⟨_, g.line⟩
      (Counter.isRoot hn (dep z hz))).trans ?_
    rw [g.spare]
    change _ = unitSlope (s.w - k.u ℓ * d.L) (k.u ℓ * d.L) 0
    simp [req, request, u, grain, Request.area, mul_comm, mul_left_comm, mul_assoc]

variable [Request.PoleAPI] [WordRankLaw]

private theorem supports :
    Kiosk.Supports ((s.port ι W).boat k ℓ) (d.counter.kiosk (c.G.dim ..)) p
      d.h T ((s.port ι W).raw k) H D η C (Set.rangeFactorization d.t.plate) := by
  classical
  have := g.campus.sky
  refine {
    δ := rfl
    u := rfl
    σ := rfl
    good := g.stock.kiosk_good _ g.visible g.valid.ticket (Showroom.iso _ _)
      (Showroom.zero ..) (Showroom.rank _ _)
    advances := g.stock.advances _ g.valid.ticket.orders_allowed
    eta := g.eta
    cap := g.cap
    fruit := {
      eq_if _ _ h := congrArg Subtype.val h
      onto := Set.rangeFactorization_surjective
      sees i t ht := Showroom.sends_tag _ _ _ _ ht
      centered y := Showroom.centered _ _ y }
    outside := ?_ }
  intro i
  refine Eq.trans_le (Finset.sum_congr ?_ (fun _ _ => rfl)) (g.valid.outside i)
  ext j
  simp [ne_eq, Subtype.ext_iff]

end Ok
end Cast

variable (ι W)

theorem physical [Digit.API] (s : Station c p F) (g : c.Good) :
    (s.port ι W).venue.Physical := by
  have := g.sky
  exact Showroom.physical _ _ _ g.screen le_sup_right

/-- The wave service. -/
theorem serves [BoxBranchAPI] [BT.AptAPI.{0}] [WordRankLaw] [FruitLaw] [Request.PoleAPI]
    (s : Station c p F) (g : c.Good) (hm : B.Matches c.T s.e s.addr)
    {S : Study (RootSpace p)} (hs : S.Domain Set.univ) (hc : S.RegOn Set.univ id) :
    (s.port ι W).Serves := by
  classical
  intro I _ _ k r rate ρ ℓ R H D ε η C chk w bal hw
  obtain ⟨h,z,t,hv⟩ := chk.voucher
  obtain ⟨π,n,roots⟩ := hv.roots
  have hu : 0 < k.u ℓ := mul_pos chk.amp (grain_pos _ chk.len)
  obtain ⟨L,hl,wide,excess⟩ := Patch.choose_length hu hv.h_pos chk.wide
  have hL : 0 < L := lt_of_le_of_lt (mul_nonneg (by norm_num) chk.mesh.T₀) hl
  let d : s.Cast k ℓ := ⟨Classical.arbitrary I, h, z, t, L, π, n⟩
  have ok : d.Ok S r.T H D C η := {
    campus := g
    valid := hv
    roots := roots
    line := hs
    coord := hc
    allowed := ⟨hm, Patch.fits _ _ _ _ _ _ chk.amp hL chk.len chk.short wide, ⟨_, roots.uniform _⟩⟩
    unit := hu
    height := mul_pos chk.amp (scale_pos ..)
    length := hL
    more := hl
    excess := ⟨sub_nonneg.mpr wide.le, excess⟩
    cap := chk.cap
    eta := chk.eta }
  let : Fintype (Set.range d.t.plate) := Fintype.ofFinite _
  exact ok.supports.insured bal hw chk.curve chk.mesh chk.clip chk.pay

end Station
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
