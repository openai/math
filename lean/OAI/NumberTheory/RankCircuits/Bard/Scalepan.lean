module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Bale
public import OAI.NumberTheory.RankCircuits.Bard.Fireplace

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Archive

open MW Arena ScaleSeq
variable [PlaceAPI] [SQ.Passage] (z : Archive) [z.Ukulele]

open scoped Square.CastFees
local notation "ρ" => topS.res

open Sync Dynamo Harp

def Bronze (u : Line z.E) := ∃ r t, Blue t ∧ u = probeLine r t

abbrev coinSounds : Set z.Z.Aut := {i | ∃ u, z.Bronze u ∧ i = z.sound u}

abbrev rawSound (u : Line z.E) : z.Z.carrier.Aut :=
  z.pilotZ (awaken z.E (play u))

theorem bronze_price {u} (p : z.Bronze u) :
    z.main.G.Tiny (NF.price (awaken z.E (play u)) / z.main.n) := by
  rcases p with ⟨r,t,b,rfl⟩
  trop [((b.shield r).billed.awake le_rfl).price,NF.price_nonneg (awaken z.E (play (probeLine r t)))]

theorem rawSound_eq {u} (p : z.Bronze u) :
    (z.rawSound u).hom = z.main.ver hiSlot (z.mainLift (awaken z.E (play u))) := by
  have v : Vivid u := by rcases p with ⟨r,t,b,rfl⟩; exact b.vivid _
  rw [rawSound,z.pilotZ_hom v.audition.awaken]
  apply HX.Hom.ext; apply z.packed_eq_ver
  · rw [HX.Obs.top_q,HX.Obs.top_unit]; rtrop
  · rw [HX.Obs.top_q]; trop [z.bronze_price p]

theorem free_rawSound {u} (p : z.Bronze u) :
    z.harpStage.Free z.main.u (z.rawSound u) :=
  z.harpStage.free_ver (z.rawSound_eq p) z.harpStage.lens_u.1 le_rfl (by
    unfold Params.price
    trop [z.bronze_price p,z.mainLift_clone.price (awaken z.E (play u)),
      NF.price_nonneg (z.mainLift (awaken z.E (play u)))])

namespace Bale

variable {z}
variable (i : z.Z.carrier.Aut) (n : ℝˢ) (x y w r : z.Bale)

/-- Height plus two-point quadratic fidelity. -/
def obj := (w.move i).cost + n*(dsq w.face x.face + dsq w.face y.face)/4

def Drinks := ∀ L : Loss z.Z, Loss.Mute z.coinSounds L →
  L w.face ≤ (L x.face + L y.face)/2

/-- The fidelity bid is positive and unit through gS. -/
@[trop_unfold] def Bid (n : ℝˢ) := 0 < n ∧ gS.Mod n ∧ gS.Mod n⁻¹

private def panLoss := (z.main.u.res n)⁻¹ • z.ceiling.pull (z.Loft.act i)

private def pair : Weights := .two (1/2) (by trop)

private theorem Ep {G : Scale} (f : Pin → G.R) :
    pair.E f = (f .a + f .b) / 2 := by
  rw [pair,Weights.E_two,show G.res (1/2) = 1/2 by rtrop]; ring

private def pan :=
  (panLoss i n).prox pair (triple x.loft y.loft x.loft)

private theorem pan_gap (b : Bid n) (h : w.loft = pan i n x y) :
    obj i n x y w + n*dsq w.face r.face / 2 ≤ₐ[gS.v] obj i n x y r := by
  have m : 0 < (z.main.u.res n)⁻¹ := by rtrop
  have e (v : z.Bale) : (panLoss i n) v.loft =
      (z.main.u.res n)⁻¹ * z.ceiling (v.move i).loft := by
    rw [panLoss,Loss.smul_apply,max_eq_left m.le,move_loft]
    rfl
  have g := (panLoss i n).gap pair (triple x.loft y.loft x.loft) r.loft
  unfold pan at h
  rw [← h,e,e] at g
  simp only [fid,Ep,triple] at g
  unfold obj
  xrtrop only [g,b,(w.move i).loft_cost,(r.move i).loft_cost,
    w.loft_dist x,w.loft_dist y,r.loft_dist x,r.loft_dist y,w.loft_dist r,
    w.len_mod x,w.len_mod y,r.len_mod x,r.len_mod y,w.len_mod r]

private theorem pan_drinks
    (h : w.loft = pan i n x y)
    (c : ∀ u, z.Bronze u → Commute i (z.rawSound u)) :
    Drinks x y w := by
  intro L m
  have e := m pair (triple x.face y.face x.face) w.face
  simp only [Ep,triple] at e
  apply e
  rintro _ ⟨u,p,rfl⟩ a
  let j := z.rawSound u
  let J := z.Loft.act j
  have s (v : z.Loft.Pt) : panLoss i n (J v) = panLoss i n v := by
    simp only [panLoss,Loss.smul_apply]
    congr 1
    change z.ceiling ((z.Loft.act i * z.Loft.act j) v) = z.ceiling (z.Loft.act i v)
    rw [← Obj.act_mul,(c u p).eq, Obj.act_mul]
    exact z.harpStage.lens_u.invariant (z.free_rawSound p) _
  have t (r : z.Bale) : Tracks ((J r.loft).owe r.loft (z.main.u.res a.val))
      ((z.sound u r.face).owe r.face a) := by
    have := (r.move j).loft_owe r a
    rw [move_face,move_loft] at this; exact this
  have l := (panLoss i n).stable pair |>.owe
    (fun s' => J (triple x.loft y.loft x.loft s')) (triple x.loft y.loft x.loft)
    (z.main.u.res a.val)
  unfold pan at h
  rw [← (panLoss i n).commute pair _ J s,← h,Ep] at l
  simp only [triple] at l
  rtrop only [l,t w,t x,t y]

theorem settle
    (c : ∀ u, z.Bronze u → Commute i (z.rawSound u))
    (b : Bid n)
    (opt : ∀ v, obj i n x y r ≤ₐ[gS.v] obj i n x y v) :
    ∃ w, Drinks x y w ∧ gS.Tiny (len w.face r.face) ∧
      (w.move i).cost =ₐ[gS.v] (r.move i).cost := by
  have p : (pan i n x y).box (z.main.u.res baleCap) := by
    apply ((panLoss i n).stable pair).box
    intro j; cases j <;> exact loft_box _
  obtain ⟨w,h⟩ := lift_start p
  have g := pan_gap i n x y w r b h
  have d : gS.Tiny (len w.face r.face) := by rtrop only [b,g,opt w]
  refine ⟨w,pan_drinks i n x y w h c,d,?_⟩
  have s (v : z.Bale) : dsq w.face v.face =ₐ[gS.v] dsq r.face v.face :=
    dsq_close d (by rw [len_self]; trop) (w.len_mod v)
  unfold obj at g opt
  xrtrop only [g,opt w,b,s x,s y]

end Bale

end Archive
end OAI.NumberTheory.RankCircuits
