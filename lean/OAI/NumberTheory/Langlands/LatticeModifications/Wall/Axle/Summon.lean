module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.DeputyLaw.Deputy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Curl

/-!
# Deputy by lifting one tap and cabin transport
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}


open Scene Filter

variable {F : FieldOver R.toGround} {C : Scene S F} {s : ℝ} {L m : ℕ}

lemma sound_zero (near : C.TagsNear (residual S F) s) : Sound C s L 0 := by
  intro j
  have e : inkW (F := F) 0 j = R.p := by
    unfold inkW
    rw [show (0 : S.inputs F.ring) j = 0 from rfl, map_zero,
      WittVector.teichmuller_zero, sub_zero]
  rw [e]
  exact Submodule.mem_sup_left (near j)

lemma low_inv {c : S.Actor ⊤ R.home}
    (h : Actor.lower (m := m) le_top c = 1) (le : L ≤ m) :
    Actor.lower (m := L) le_top c⁻¹ = 1 := by
  rw [map_inv,← Actor.lower_lower _ le_top (show (L:ℕ∞) ≤ m by exact_mod_cast le),h,map_one,inv_one]

variable [CabinLaw S]

lemma Sews.circle [NeZero m] {x : C.Framed} {v : S.atlas m F.ring}
    (sw : Sews x s L v)
    (high : L ≤ m) (near : C.TagsNear (residual S F) s)
    {c : S.Actor m F.ring} (hc : c.Fits 0) (tiny : Actor.map F.red c = 1) :
    ∃ y : C.Framed, y.strings = x.strings ∧ y.pilot.badge = x.pilot.badge ∧
      Sews y s L (hc.act v) := by
  obtain ⟨u,su,ux,d,hd,bad,low⟩ :=
    CabinLaw.simulate sw (funext fun _ => map_zero (core.map R.p F.red).hom) (sound_zero near) hc
  obtain ⟨y,ey,yu,close⟩ := CabinLaw.restore u hd.inv
  exact ⟨y,yu.trans ux,by rw [ey,bad,Badge.act_inv],
    fun z hz => (close L (low_inv (low.trans tiny) high) s).trans (su z hz)⟩

def Takes (S : Shape R) : Prop :=
  ∀ {b : Badge S R.home} {f : land S ⟶ S.atlas ⊤} {m : ℕ} [NeZero m],
    Hair b f m →
    ∀ {F : FieldOver R.toGround} (x : S.atlas m F.ring),
      (S.atlas m).map F.red x = (curl m f).app (start S m) →
      ∃ w, (curl m f).app w = x ∧ (runway S m).map F.red w = start S m

lemma Takes.roll (take : Takes S)
    {b : Badge S R.home} {f : land S ⟶ S.atlas ⊤} [NeZero m]
    (hair : Hair b f m) (high : L ≤ m) (near : C.TagsNear (residual S F) s)
    {x : C.Framed} (red : x.pilot.badge = b) :
    ∃ (z : land S F.ring) (y : C.Framed),
      (land S).map F.red z = zero S ∧ y.strings = x.strings ∧ y.pilot.badge = b ∧
      Agrees (mixed F s L) y.data (S.full (f.app z)) := by
  obtain ⟨w,e,ew⟩ := take hair ((S.forget le_top).app x.pilot.data)
    (by rw [hair.first,← Hom.naturality,x.pilot.red,red]; rfl)
  have ew₂ : (S.loft m).map F.red w.2 = loft.zero := congrArg Prod.snd ew
  obtain ⟨y,ys,yb,sw⟩ := (CabinLaw.exactMatch x s high).circle high near (wing_fits _ w.2)
    (by rw [map_wingActor,ew₂,wingActor_zero])
  exact ⟨w.1,y,congrArg Prod.fst ew,ys,yb.trans red,sw _ ((Reframe.fan_eq ..).mp e)⟩

lemma Takes.deputy [RadioLaw S] [FlightLaw S] (take : Takes S) : DeputyLaw S where
  appoint b f fst iso {F C s} _ near x red r pos := by
    obtain ⟨L,stiff⟩ := RadioLaw.coast b pos
    obtain ⟨m,hair,hi⟩ := ((iso.hair fst).and (eventually_gt_atTop L)).exists
    have : NeZero m := ⟨by omega⟩
    obtain ⟨c,hc,h⟩ := Badge.exists_act red
    obtain ⟨x',e,same,-⟩ := CabinLaw.restore x hc
    obtain ⟨z,y,zero,str,bad,close⟩ := take.roll hair hi.le near (e.trans h)
    obtain ⟨w,ew⟩ := FlightLaw.realized (residual S F) ⟨f.app z,b,by
      rw [← f.naturality,zero,fst]⟩
    refine ⟨z,w,zero,by rw [ew],by rw [ew],?_⟩
    rw [← str.trans same]
    exact fun _ => stiff F s w y near (by rw [bad,ew]) (by
      rw [← w.pilot_full,ew]
      exact close)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
