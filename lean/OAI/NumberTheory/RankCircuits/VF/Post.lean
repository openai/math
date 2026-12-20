/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Inspection
public import OAI.NumberTheory.RankCircuits.SQ.Carrier

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

variable [PlaceAPI]

/-- Smaller SQ setup for downstream use. -/
structure Post (z : Archive) (k : SQ.Setup z.main) : Prop where
  same : k.toFixture = z.fixture
  big : QS 4400 ≤ k.g
  small : k.Ω ≤ gS

theorem torquePost (z : Archive) : Post z z.torque :=
  ⟨rfl, QS_strictMono.monotone (by decide), QS_strictMono.monotone (by decide)⟩

theorem vbPost (z : Archive) : Post z z.vb :=
  ⟨rfl, QS_strictMono.monotone (by decide), QS_strictMono.monotone (by decide)⟩

variable {z : Archive} {k : SQ.Setup z.main} {s : Slot} {g : Scale}

omit [PlaceAPI] in
lemma regular_slot (hs : s.Good gS) : Regular s.mu := by trop

namespace Post
variable (r : Post z k)
include r

lemma range : QS 4400 ≤ k.g ∧ k.g < k.f ∧ k.f < k.W ∧
    k.W < k.T ∧ k.T < k.J ∧ k.J < k.R ∧ k.R < k.Ω ∧ k.Ω ≤ gS :=
  ⟨r.big, k.gaps.2.1,k.gaps.2.2.1,k.gaps.2.2.2.1,k.gaps.2.2.2.2.1,
    k.gaps.2.2.2.2.2.1,k.gaps.2.2.2.2.2.2.1,r.small⟩

lemma f_gS : k.f ≤ gS := by trop -triggers only [r.range]
lemma f_big : QS 4400 ≤ k.f := r.big.trans k.gaps.2.1.le
lemma good (hs : s.Good k.f) : s.Good gS := by trop -triggers only [hs,r.f_gS]
lemma B_good : k.B.Good gS := by trop -triggers only [r.range,k.good_B]
lemma len : Regular k.B.mu := regular_slot r.B_good

lemma base : k.base = z.fixture.base := by rw [r.same]

end Post

omit [PlaceAPI] in
lemma allowance_mod (le : QS 4400 ≤ g) (hs : s.Good g) : g.Mod (allowance s) := by trop

variable {o : Output z}
namespace Dawn
variable (d : Dawn o)
include d
variable [SQ.Passage]

theorem base_budget (hs : s.Good pin) (u) :
    - ((z.main.slot s 0 z.fixture.base).d ((o.Y s).cut u)).val ≤ₐ[pin.v] allowance s := by
  have gf : s.Good z.vf.f := by trop -triggers only [hs,pin_f z]
  have a := d.budget hs u
  have m := allowance_mod (QS_strictMono.monotone (by decide)) hs
  have l := Scale.res_approx (m.mono (pin_G z))
  have p := (SQ.Passage.forward z.vf gf z.vf.f.mod_zero (U:= (o.Y s).cut u)
    (by rtrop -triggers only [a,l,m,pin_G z,pin_f z])).1
  change - ((z.main.slot s 0 z.vf.base).d _).val ≤ₐ[pin.v] _
  rtrop -triggers only [a,l,p,pin_G z,pin_f z]

theorem base_mod (lo : QS 4400 ≤ g) (hi : g ≤ pin) (hs : s.Good g) (u) :
    g.Mod ((z.main.slot s 0 z.fixture.base).d ((o.Y s).cut u)).val := by
  have good : s.Good pin := by trop -triggers only [hs,hi]
  have pu : pin ≤ z.main.u := (pin_f z).trans (f_u z)
  have e := z.fixture.base_upper (by trop -triggers only [good,pu]) z.main.u.mod_zero
    ((o.Y s).cut u)
  have m : g.Mod s.self := by trop only [hs]
  rw [z.fixture.tax_eq] at e
  trop -triggers only [e,z.fixture.K_bounds,m,d.base_budget good u,
    hi,pu,allowance_mod lo hs]

theorem post_base_mod (r : Post z k) (hs : s.Good k.f) (u) :
    k.f.Mod ((z.main.slot s 0 k.base).d ((o.Y s).cut u)).val := by
  rw [r.base]
  exact d.base_mod r.f_big (r.f_gS.trans gS_pin.le) hs u

theorem post_budget_eq (r : Post z k) (hs : s.Good k.f) (u) :
    ((k.body s 0).d ((o.Y s).cut u)).val =ₐ[k.f.v]
      ((z.main.slot s 0 k.base).d ((o.Y s).cut u)).val :=
  k.body_strong hs k.f.mod_zero
    ((d.stable (good_pin (r.good hs)) u).weaken (r.small.trans gS_pin.le))
    (d.post_base_mod r hs u)

theorem post_paid (r : Post z k) (hs : s.Good k.f) (u) :
    k.Paid s ((o.Y s).cut u) := by
  rtrop -triggers only [d.post_budget_eq r hs u,d.post_base_mod r hs u]

end Dawn
end OAI.NumberTheory.RankCircuits.VF
