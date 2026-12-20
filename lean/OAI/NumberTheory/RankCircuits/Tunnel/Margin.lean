/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Tunnel.Bar
public import OAI.NumberTheory.RankCircuits.Flags.ViewCompact
public import OAI.NumberTheory.RankCircuits.Flags.MeanValue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Tunnel
open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {κD : HX.Sig G} {D : HX G κD} {V : C.View g} {W : D.View g}

namespace Bar
variable {b : Bar V W} {X : V.carrier.Flag}
variable {x x' : V.Pt} {y y' : W.Pt} {c d : g.R}

variable {s : Grain G}

theorem round
    (lo : g.Mod s.lo) (hi : g.Mod s.hi) {t} (tiny : g.Tiny t) (f : s.Fine t)
    (w : X.Within s.lo s.hi) (p : V.Projects X x) (q : W.Projects (b.send.map X) y)
    (z : (b.charge X).val ≤ₐ[g.v] c.val) :
    ∃ A, V.Projects A x ∧ W.Projects (b.send.map A) y ∧ A.On s ∧
      (b.charge A).val ≤ₐ[g.v] c.val := by
  obtain ⟨r,h⟩ := s.exists_pick_cut X b.fee
  refine ⟨_,?_,?_,X.round_on r,?_⟩
  · exact ⟨(X.round_on r).within.fits lo hi,(V.project_round w r tiny f).trans p.eq⟩
  · rw [CutMap.map_round]
    exact ⟨((b.send.map X).round_on r).within.fits lo hi,
      (W.project_round (w.map _) r tiny f).trans q.eq⟩
  · have : b.charge (X.round r) ≤ b.charge X := w.round_lift_le r _ h
    rtrop [V.le]

namespace Good
variable (k : b.Good)
include k

theorem grid {a} (m : g.Mod a) (lo : s.lo = -a) (hi : s.hi = a)
    {t} (tiny : g.Tiny t) (f : s.Fine t) (e : b.Ticket x y c) :
    ∃ A, V.Projects A (x.clip (g.res a)) ∧ W.Projects (b.send.map A) (y.clip (g.res a)) ∧
      A.On s ∧ (b.charge A).val ≤ₐ[g.v] c.val := by
  obtain ⟨X,p,q,w,z⟩ := k.clipped e m (by trop [s.lo_le_hi])
  exact round (by trop) (by trop) tiny f (by rw [lo,hi]; exact w) p q z

variable {m : Scale}

theorem brisk (e : b.Ticket x y c) (lt : g < m) (le : m ≤ G) :
    ∃ A, V.Projects A x ∧ W.Projects (b.send.map A) y ∧
      ∀ t, m.Mod (b.fee (A.cut t)) := by
  obtain ⟨X,p,q,z⟩ := e
  obtain ⟨a,n,r,w⟩ := p.fits.bound
  let s := Grain.mesh G (-(a+1)) (a+1) m.v⁻¹ (by trop) (by trop)
  have h : s.HasMesh (-(a+1)) (a+1) _ _ := Grain.mesh_spec
  have l := h.lo; have u := h.hi
  obtain ⟨A,p',q',o,z'⟩ := round (by trop) (by trop) (by trop) h.fine
    (by rw [l,u]; exact w.mono (by trop)) p q z
  refine ⟨A,p',q',fun t => ?_⟩
  rcases s.cases t with h₀ | h₁ | ⟨_,hit⟩
  · rw [o.low h₀]; rtrop only [k.top,lt,le]
  · rw [o.high h₁]; rtrop only [k.bot,lt,le]
  have floor v : -1 ≤ b.fee (A.cut v) := by rtrop only [k.lower (A.cut v),k.gap]
  have j := o.mass_le_lift h.massFloor b.fee (-1) (fun _ _ => floor _) hit.inside
  unfold charge at z'
  rtrop only [lt,le,k.top,k.bot,l,u,n,r,z',floor t,j]

theorem owe0 (e : b.Ticket x y c) (e' : b.Ticket x' y' d) :
    y.owe y' 0 = x.owe x' 0 := by
  obtain ⟨m,lt,le,L⟩ := k.leak
  obtain ⟨A,p,q,a⟩ := k.brisk e lt le
  obtain ⟨B,r,s,bm⟩ := k.brisk e' lt le
  have : W.rel ((b.send.map A).over (b.send.map B)) =ₐ[G.res g.v] V.rel (A.over B) := by
    unfold Chart.rel; layer t
    by_cases u : g.Mod t
    · right; exact ⟨L _ _ (a t) (bm t),by rtrop⟩
    · left; rw [distant q.fits u,distant s.fits u,distant p.fits u,distant r.fits u]; simp
  rtrop [q.over s,p.over r]

theorem owe (e : b.Ticket x y c) (e' : b.Ticket x' y' d) (t) :
    y.owe y' t = x.owe x' t := by
  simpa [Arena.Pt.owe_shift] using k.owe0 (k.shift e t) e'

open Arena

theorem le (e : b.Ticket x y c) (e' : b.Ticket x' y' d) :
    y ≤ y' ↔ x ≤ x' := by
  rw [show y ≤ y' ↔ y.owe y' 0 = 0 by simp,k.owe0 e e']; simp

theorem dist (e : b.Ticket x y c) (e' : b.Ticket x' y' d) :
    y.d y' = x.d x' := by
  apply le_antisymm <;> apply Pt.d_le_of_owe_le <;>
    intro <;> simp [k.owe e e',k.owe e' e]

theorem norm (e : b.Ticket x y c) : y.norm = x.norm := k.dist e b.zero

theorem pair (e : b.Ticket x y c) (e' : b.Ticket x' y' d) :
    y.pair y' = x.pair x' := by
  have := y.d_sq y'
  rw [k.dist e e',k.norm e,k.norm e',x.d_sq] at this; cash

theorem tr (e : b.Ticket x y c) : y.tr = x.tr := by
  simpa using k.pair e (k.shift b.zero 1)

variable {v : g.R} {z : W.Pt}

theorem add_eq (e : b.Ticket x y c) (e' : b.Ticket x' y' d)
    (t : b.Ticket (x+x') z v) : z = y+y' := by
  have p := z.pair_superadd_right y y'
  rw [k.pair t e,k.pair t e'] at p
  rw [← Pt.d_eq_zero]
  have s := z.d_sq (y+y')
  rw [Pt.norm_add_sq,k.norm t,k.norm e,k.norm e',k.pair e e',← Pt.norm_add_sq] at s
  rw [show (x+x').pair x + (x+x').pair x' = (x+x').norm^2 by flat x x'; cash] at p
  cash

theorem sup_tr (e : b.Ticket x y c) (e' : b.Ticket x' y' d) :
    (y ⊔ y').tr = (x ⊔ x').tr := by
  simpa [Pt.owe_eq,k.tr e'] using k.owe0 e e'

theorem inf_tr (e : b.Ticket x y c) (e' : b.Ticket x' y' d) :
    (y ⊓ y').tr = (x ⊓ x').tr := by
  cash [k.tr e,k.tr e',k.sup_tr e e',x.tr_inf_add_tr_sup x',y.tr_inf_add_tr_sup y']

theorem sup_eq (e : b.Ticket x y c) (e' : b.Ticket x' y' d)
    (t : b.Ticket (x ⊔ x') z v) : y ⊔ y' = z := by
  apply Pt.eq_of_le_of_tr_ge (sup_le ((k.le e t).mpr le_sup_left) ((k.le e' t).mpr le_sup_right))
  rw [k.sup_tr e e',k.tr t]

theorem inf_eq (e : b.Ticket x y c) (e' : b.Ticket x' y' d)
    (t : b.Ticket (x ⊓ x') z v) : z = y ⊓ y' := by
  apply Pt.eq_of_le_of_tr_ge (le_inf ((k.le t e).mpr inf_le_left) ((k.le t e').mpr inf_le_right))
  rw [k.inf_tr e e',k.tr t]

theorem ticket_add (e : b.Ticket x y c) (e' : b.Ticket x' y' d) :
    b.Ticket (x+x') (y+y') (c+d) := by
  obtain ⟨A,p,_,h⟩ := id e
  obtain ⟨B,q,_,l⟩ := id e'
  let z := W.project _ ((p.add q).fits.map b.send)
  have t : b.Ticket (x+x') z (c+d) :=
    ⟨_,p.add q,W.projects_project ..,by rtrop [k.add p.fits q.fits,k.gap]⟩
  rwa [← k.add_eq e e' t]

theorem ticket_sort (e : b.Ticket x y c) (e' : b.Ticket x' y' d) :
    ∃ i j, b.Ticket (x ⊓ x') (y ⊓ y') i ∧ b.Ticket (x ⊔ x') (y ⊔ y') j ∧ i+j ≤ c+d := by
  obtain ⟨A,p,_,h⟩ := id e
  obtain ⟨B,q,_,l⟩ := id e'
  have g₁ := k.floor (p.inf q).fits
  have g₂ := k.floor (p.sup q).fits
  have g₃ := k.sort p.fits q.fits
  have := k.gap
  have t : b.Ticket (x ⊓ x') (W.project _ ((p.inf q).fits.map b.send))
      (g.res (b.charge (A ⊓ B))) := ⟨_,p.inf q,W.projects_project ..,by rtrop⟩
  have u : b.Ticket (x ⊔ x') (W.project _ ((p.sup q).fits.map b.send))
      (g.res (b.charge (A ⊔ B))) := ⟨_,p.sup q,W.projects_project ..,by rtrop⟩
  rw [← k.inf_eq e e' t,k.sup_eq e e' u]
  exact ⟨_,_,t,u,by rtrop⟩

end Good
end Bar
end OAI.NumberTheory.RankCircuits.Tunnel
