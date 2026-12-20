/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Pendant
public import OAI.NumberTheory.RankCircuits.Collision.Ticket
public import OAI.NumberTheory.RankCircuits.SQ.VerBill

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open Param St ScaleSeq Filter

namespace Cab

local notation "V" => z.main.X boot
local notation "ν" => z.main.G.res boot.nu
local notation "body" => z.torque.body boot 0
local notation "m" => deskScale

variable {F : Cab z}

open Collision Pas
local notation "μ" => HDist.unif z.Spect
local notation "ave" => rexpect μ

variable {k : Steps z} {p : Param}

/-- z-angle squared. -/
def toll (z : Archive) (k : Steps z) (i) :=
  z.main.G.res (phase 1 (k i)) ^ 2

def postage (z : Archive) (p : Param) (k : Steps z) :=
  z.main.G.ofReal (rate z p) * rexpect (HDist.unif z.Spect) (toll z k)

omit [PlaceAPI] in
lemma legal_toll (hk : LoadsRaw k) : Legal (toll z k) := by
  have t (f : z.Spect → z.main.G.R) (l : Legal f) : Legal (fun i => f i ^ 2) := by legal
  exact t _ (z.main.G.legal_res_of_mod (f:=fun i => phase 1 (k i)) (by legal)
    (fun i => by unfold phase; trop only [hk i]))

def bill (z : Archive) (p : Param) (k : Steps z) (i) :=
  z.main.G.ofReal (rate z p) * toll z k i

omit [PlaceAPI] in
lemma bill_postage (hk : LoadsRaw k) : ave (bill z p k) = postage z p k :=
  reval_mul (HDist.measure μ) (z.main.G.ofReal (rate z p)) (legal_toll hk)


/-- Anchor flag under packed mast. -/
def spine (F : Cab z) (p : Param) (k : Steps z) :=
  F.torch.mast boot k • F.lamp boot (std p)

def binder (F : Cab z) (p : Param) (k : Steps z) (d : z.Spect ⟶ᵢ z.Spect) :=
  F.spine p (icomp k d)

lemma binder_const (F : Cab z) (i) :
    F.binder p k (iconst z.Spect i) = F.mastLamp p (k i) := by
  rw [binder,show icomp k (iconst z.Spect i) = iconst _ (k i) by standardize; rfl]
  rfl

lemma binder_id (F : Cab z) :
    F.binder p k (iid z.Spect) = F.spine p k := by
  rw [binder,show icomp k (iid z.Spect) = k by standardize; rfl]

lemma binder_book (F : Cab z) (hk : LoadsRaw k) :
    Book gS (z.helm boot) (F.binder p k) := by
  have h : boot.Good gS := by trop only [boot_good]
  have l : File gS (z.helm boot) (F.lamp boot (std p)) :=
    ⟨(F.lamp_box _ (ns_std p)).fits (by trop only),
      fun _ hP => F.hears_lamp h (ns_std p) hP⟩
  have load (d : z.Spect ⟶ᵢ z.Spect) : LoadsRaw (icomp k d) :=
    fun i => by rw [icomp_apply]; exact hk _
  unfold binder spine
  refine l.book.smul (by legal) ?_
  intro d e P hz hf
  exact (F.torch.trio (by trop)).mast.fits (by trop) (load d) (load e) (hf.map k)

def binderFolio (F : Cab z) (hk : LoadsRaw k) {cap : ℝˢ} (r : Quoin z.main.G cap)
    (hc : gS.Mod cap) (p) :
    Laminate.Folio (body) gS (ν)⁻¹ r.mesh (F.binder p k) (bill z p k) where
  board := z.helm boot
  venue := {
    toRoom := (F.venue (by trop only [boot_good])).toRoom
    seats := ⟨by unfold PackLog; rtrop only [z.spect_mod],
      (z.cold_fueled (by trop only [boot_good])).toCovers.slim⟩
  }
  book := F.binder_book hk
  free P hz := by
    have price : z.main.price (z.hawser.map P) = 0 := by
      trop only [hz,z.hawser.price P]
    have t := z.torque.slot_ver_price (s:=boot)
      (by trop only [boot_good]) z.main.u.mod_zero z.torque.ready_coat
      (A:=z.hawser.map P) (by trop only [price])
    rw [price, mul_zero, zero_mul] at t
    exact t.coarsen (by trop only)
  le := by trop only
  q_ok := by rtrop only [boot_good]
  mesh := by rw [r.lo,r.hi]; exact ⟨hc.neg,hc⟩
  reg := by
    have t (f : z.Spect → z.main.G.R) (l : Legal f) :
        Legal (fun i => z.main.G.ofReal (rate z p) * f i) := by legal
    exact t _ (legal_toll hk)


section
omit [PlaceAPI]

lemma toll_nn (k : Steps z) (i) : 0 ≤ toll z k i := sq_nonneg _

lemma ave_toll_bounds (hk : LoadsRaw k) {u} (h : ∀ i, toll z k i ≤ u) :
    0 ≤ ave (toll z k) ∧ ave (toll z k) ≤ u := by
  constructor
  · rw [← rexpect_const μ (0 : z.main.G.R)]
    unfold rexpect
    apply reval_mono
    · legal
    · exact legal_toll hk
    exact toll_nn k
  · rw [← rexpect_const μ u]
    unfold rexpect
    apply reval_mono
    · exact legal_toll hk
    · legal
    exact h

lemma boot_floor_rate_nn (p) : 0 < z.main.G.ofReal (rate z p) :=
  (cast_lt ..).mpr (rate_pos ..)

lemma incline_pos : 0 < incline z :=
  (cast_lt ..).mpr (Real.sqrt_pos.2 (b_pos z.rankR_pos))

lemma postage_bdd (hk : LoadsRaw k) {u}
    (hu : u ≼ 1) (h : ∀ i, toll z k i ≤ u) :
    postage z p k ≼ 1 := by
  unfold postage
  trop only [hu,ave_toll_bounds hk h]

end
