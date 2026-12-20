/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Reads

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Tunnel
open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {κD : HX.Sig G} {D : HX G κD} {V : C.View g} {W : D.View g}

/-- Cut tariff and image line, as data only. -/
structure Bar (V : C.View g) (W : D.View g) where
  send : CutMap V.carrier W.carrier
  fee : V.carrier.Sub → G.R
  legal : Legal fee

namespace Bar

instance : Law (Bar V W)
    ((C.zoneSpace.hom D.zoneSpace).prod
     (C.zoneSpace.hom (Space.witness (internalSpace Dyn.{0})))) :=
  Law.pull fun b => (b.send,b.fee)

instance : AllLegal (Bar V W) := ⟨fun b I =>
  ⟨(show Legal b.send by legal) I,b.legal I⟩⟩

@[legal] theorem legal_mk : Legal (@mk G g _ C _ D) := by
  legal_intro I v _hv w _hw f hf c hc h _hh
  exact ⟨hf,hc⟩

@[legal] theorem legal_send : Legal (@send G g _ C _ D) := by
  legal_intro I v _hv w _hw b hb; exact hb.1
@[legal] theorem legal_fee : Legal (@fee G g _ C _ D) := by
  legal_intro I v _hv w _hw b hb; exact hb.2

variable (b : Bar V W)

def charge (X : V.carrier.Flag) := X.lift b.fee
@[legal] theorem legal_charge : Legal (@charge G g _ C _ D) := by unfold charge; legal

structure Good : Prop where
  gap : g < G
  top : b.fee ⊤ =ₐ[G.res g.v] 0
  bot : b.fee ⊥ =ₐ[G.res g.v] 0
  lower u : 0 ≤ₐ[G.res g.v] b.fee u
  sort {X Y : V.carrier.Flag} : X.Fits g → Y.Fits g →
    b.charge (X ⊓ Y) + b.charge (X ⊔ Y) ≤ₐ[G.res g.v] b.charge X + b.charge Y
  add {X Y : V.carrier.Flag} : X.Fits g → Y.Fits g →
    b.charge (X+Y) ≤ₐ[G.res g.v] b.charge X + b.charge Y
  leak : ∃ m : Scale, g < m ∧ m ≤ G ∧
    ∀ (u v : V.carrier.Sub), m.Mod (b.fee u) → m.Mod (b.fee v) →
      W.rel ((b.send u).leak (b.send v)) =ₐ[G.res g.v] V.rel (u.leak v)

def Ticket (x : V.Pt) (y : W.Pt) (c : g.R) : Prop :=
  ∃ X, V.Projects X x ∧ W.Projects (b.send.map X) y ∧
       (b.charge X).val ≤ₐ[g.v] c.val

theorem zero : b.Ticket 0 0 0 :=
  ⟨0,.zero V,by rw [CutMap.map_zero]; exact .zero W,by rw [charge,Flag.lift_zero]; rtrop⟩

variable {b} {X : V.carrier.Flag} {x : V.Pt} {y : W.Pt} {c d : g.R}

theorem raise (e : b.Ticket x y c) (le : c ≤ d) : b.Ticket x y d := by
  obtain ⟨X,p,q,t⟩ := e; exact ⟨X,p,q,by rtrop⟩

theorem distant (h : X.Fits g) {t} (l : ¬g.Mod t) :
    X.cut t = (0 : V.carrier.Flag).cut t := by
  obtain ⟨_,_,_,e⟩ := h.bound
  rw [Flag.cut_zero]; split
  · exact e.low (by trop)
  · exact e.high (by trop)

namespace Good
variable (k : b.Good)
include k

theorem floor (h : X.Fits g) : 0 ≤ₐ[G.res g.v] b.charge X := by
  unfold charge; layer t
  by_cases m : g.Mod t
  · right; refine ⟨?_,by rtrop [k.gap]⟩
    rw [Flag.cut_zero]; split <;> trop only [k.top,k.bot,k.lower (X.cut t)]
  · left; rw [distant h m]; simp

theorem nonneg (e : b.Ticket x y c) : 0 ≤ c :=
  let ⟨_,p,_,_⟩ := e; by rtrop [k.gap,k.floor p.fits]

theorem shift (e : b.Ticket x y c) (a) : b.Ticket (x.shift a) (y.shift a) c := by
  obtain ⟨X,p,q,t⟩ := e
  refine ⟨_,p.shift (by trop) (V.up_val a),by rw [CutMap.map_shift]; exact q.shift (by trop) _,?_⟩
  unfold charge at *
  rw [X.lift_shift _ _ _]
  rtrop [k.gap,k.top,k.bot]

theorem scale (e : b.Ticket x y c) {a} (n : 0 ≤ a) :
    b.Ticket (a • x) (a • y) (a*c) := by
  obtain ⟨X,p,q,t⟩ := e
  refine ⟨_,p.scale (by trop) (V.up_val a),by rw [CutMap.map_scale]; exact q.scale (by trop) _,?_⟩
  have w := k.floor p.fits
  unfold charge at *
  rw [X.lift_scale _ _ _]
  let u := max (G.res a.val) 0
  let v := X.lift b.fee
  change (u*v).val ≤ₐ[g.v] _
  have A : g.res u.val = a ∧ g.Mod u.val := by unfold u; rtrop [k.gap]
  have B : g.res v.val ≤ c ∧ g.Mod v.val := by unfold v; rtrop [k.gap]
  have C : g.res (u*v).val ≤ a*c := by
    rw [Scale.R.val_mul,Scale.res_mul A.2 B.2,A.1]
    exact mul_le_mul_of_nonneg_left B.1 n
  rtrop only [k.gap,A,B,C]

theorem clip_le (h : X.Fits g) {a} (m : g.Mod a) (ma : G.Mod a := by score_mod) :
    b.charge (X.clip a ma) ≤ₐ[G.res g.v] b.charge X := by
  unfold charge; layer t
  rw [Flag.cut_clip]
  split
  · by_cases u : g.Mod t
    · right; exact ⟨by trop only [k.bot,k.lower (X.cut t)],by rtrop [k.gap]⟩
    · left; rw [distant h u,Flag.cut_zero,ite_eq_right (by trop)]
  split
  · by_cases u : g.Mod t
    · right; exact ⟨by trop only [k.top,k.lower (X.cut t)],by rtrop [k.gap]⟩
    · left; rw [distant h u,Flag.cut_zero,ite_eq_left (by trop)]
  · left; exact le_rfl

/-- Clipped witnesses (also if neither side previously boxed). -/
theorem clipped (e : b.Ticket x y c) {a} (m : g.Mod a) (n : 0 ≤ a) :
    ∃ X, V.Projects X (x.clip (g.res a)) ∧
      W.Projects (b.send.map X) (y.clip (g.res a)) ∧ X.box a ∧
      (b.charge X).val ≤ₐ[g.v] c.val := by
  obtain ⟨X,p,q,t⟩ := e
  refine ⟨_,p.clip (by rtrop) (V.up m),by rw [CutMap.map_clip]; exact q.clip (by rtrop) _,
    X.clip_box n,?_⟩
  rtrop [k.gap,k.clip_le p.fits m (V.up m)]

end Good
end Bar
end OAI.NumberTheory.RankCircuits.Tunnel
