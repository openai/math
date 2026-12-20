/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.CapMesh
public import OAI.NumberTheory.RankCircuits.Flags.ViewMove
public import OAI.NumberTheory.RankCircuits.Flags.Drop

/-!
# Comparing views
-/

public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena.Obj
open NSA Growth HX
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

open HX.Obj
variable {h : Scale} (V : (C.views g).Obj) (e : g ≤ h ∧ h ≤ G)

/-- Refine to an intermediate scale, same unit. -/
abbrev refine : C.View h :=
  ⟨V.carrier,V.unit,V.pos,by rtrop [V.bounded,e.1],e.2⟩

@[legal] theorem legal_refine : Legal (@refine G g κ C h) := by unfold refine; legal

@[simp] theorem carrier_refine : (V.refine e).carrier = V.carrier := rfl
@[simp] theorem unit_refine : (V.refine e).unit = V.unit := rfl

theorem tracks_refine {x a b} (p : (V.refine e).Reads x a) (q : V.Reads x b) :
    Tracks a b := by
  rw [reads_iff,Chart.rel,unit_refine] at p
  rtrop [e.1]

theorem Tiny.of_refine {x} (p : (V.refine e).Tiny x) : V.Tiny x := by
  rw [Chart.Tiny,Chart.rel,unit_refine] at p
  rtrop [e.1]

private theorem refine_exists {x : (V.refine e).Pt} (p : x.Fits g) :
    ∃ X, (V.refine e).Projects X x ∧ X.Fits g := by
  obtain ⟨a,n,m,b⟩ := p.bound
  obtain ⟨X,r,w⟩ := b.lift_raw (t := a.val) (by rtrop) (by rtrop)
  exact ⟨_,r,w.fits m⟩

open Classical in
private def shrink (x : (V.refine e).Pt) : V.Pt :=
  if p : x.Fits g then
    V.project _ (V.refine_exists e p).choose_spec.2
  else 0

variable {x y : (V.refine e).Pt} {X Y : V.carrier.Flag}

theorem fits_refine (r : (V.refine e).Projects X x) (f : X.Fits g) :
    x.Fits g :=
  let ⟨b,m,w⟩ := f
  ⟨h.res b,by rtrop [e.1],r.box (by rtrop [e.1]) w⟩

private theorem shrink_proj (r : (V.refine e).Projects X x) (f : X.Fits g) :
    V.Projects X (V.shrink e x) := by
  have p := V.fits_refine e r f
  rw [shrink,dite_eq_left p]
  exact ⟨f,V.project_eq.mpr (Tiny.of_refine V e
    ((r.eq_iff (V.refine_exists e p).choose_spec.1).mp rfl))⟩

private theorem shrink_close (p : x.Fits g) (q : y.Fits g) (u : g.Tiny (x.d₁ y).val) :
    V.shrink e x = V.shrink e y := by
  obtain ⟨_,a,f⟩ := V.refine_exists e p
  obtain ⟨_,b,k⟩ := V.refine_exists e q
  have t := V.tracks_refine e (a.d₁ b) ((V.shrink_proj e a f).d₁ (V.shrink_proj e b k))
  rw [← Pt.d₁_eq_zero]; rtrop

variable {A : Arena h}

private def price {U : A.Obj} (x : U.Pt) (t) :=
  let b := h.res' _ (h.capMesh_mod t)
  b + h.res h.v * x.d₁ (x.clip b)

private theorem ceiling_cheap {U : A.Obj} {z : U.Pt} {t}
    (l : g < h) (p : z.Fits g) (k : ∀ s, price z t ≤ price z s) :
    g.Mod (h.capMesh t) ∧ g.Tiny (z.d₁ (z.clip (h.res (h.capMesh t)))).val := by
  obtain ⟨b,n,m,w⟩ := p.bound
  obtain ⟨i,r⟩ := h.capMesh_res_surject (x := b) n (by rtrop)
  specialize k i
  unfold price Scale.res' at k
  dsimp only at k
  rw [r,w.clip,Pt.d₁_self] at k
  rtrop [h.capMesh_mod t,h.capMesh_nonneg t]

universe u

theorem _root_.OAI.NumberTheory.RankCircuits.Arena.Pt.fit_clips
    {I : NSA.Obj.{u}} [Testable I] {u : I → A.Obj} {z : ∀ i, (u i).Pt}
    (lu : Legal u) (lz : Legal z) (p : ∀ i, (z i).Fits g) :
    ∃ b : I → ℝˢ, Legal b ∧ (∀ i, g.Mod (b i)) ∧ (∀ i, 0 ≤ b i) ∧
      ∀ i, g.Tiny ((z i).d₁ ((z i).clip (h.res (b i)))).val := by
  rcases lt_or_ge g h with d | d
  · have lp : Legal (fun i => price (z i)) := by unfold price; legal
    obtain ⟨t,lt,k⟩ := lp.choose_min (by legal)
    exact ⟨fun i => h.capMesh (t i),by legal,
      fun i => (ceiling_cheap d (p i) (k i)).1, fun _ => h.capMesh_nonneg _,
      fun i => (ceiling_cheap d (p i) (k i)).2⟩
  · obtain ⟨b,n,m⟩ := Pt.bounded lu lz
    refine ⟨fun _ => b.val,by legal,fun _ => by rtrop,fun _ => by rtrop,fun i => ?_⟩
    rw [Scale.res_val,(m i).clip,Pt.d₁_self]; rtrop

private theorem legal_shrink {I : NSA.Obj.{u}} [Testable I] {v : I → C.View g}
    {z : ∀ i, ((v i).refine e).Pt}
    (lv : Legal v) (lz : Legal z) (p : ∀ i, (z i).Fits g) :
    Legal (fun i => (v i).shrink e (z i)) := by
  obtain ⟨b,lb,m,n,t⟩ := Pt.fit_clips (by legal) lz p
  obtain ⟨X,lx,r⟩ := projects_choose lz
  have up i := (v i).up (m i)
  have s i := (r i).clip (a := h.res (b i)) (by rtrop only [e.1,m i]) (up i)
  have f i : ((X i).clip _ (up i)).Fits g := Flag.fits_clip (m i) (n i)
  rw [funext fun i => ((v i).shrink_close e (p i) ((v i).fits_refine e (s i) (f i)) (t i)).trans
    ((v i).shrink_proj e (s i) (f i)).eq.symm]
  legal

def drop : (V.refine e).Drop V where
  map := V.shrink e
  legal := by
    legal_intro I z lz p lp
    exact plot_iff_legal.mpr (legal_shrink (v := fun _ => V) (z := z) e (by legal) lz.asLegal p)
  le := e.1
  pair p q := by
    obtain ⟨_,a,f⟩ := V.refine_exists e p
    obtain ⟨_,b,k⟩ := V.refine_exists e q
    exact V.tracks_refine e (a.pair b) ((V.shrink_proj e a f).pair (V.shrink_proj e b k))
  const {a b} t := by
    have m := V.up t.mod
    exact (V.shrink_proj e (Projects.const _ (by rtrop) m) (Flag.fits_const t.mod)).uniq
      (Projects.const _ t m)
  add p q := by
    obtain ⟨_,a,f⟩ := V.refine_exists e p
    obtain ⟨_,b,k⟩ := V.refine_exists e q
    exact (V.shrink_proj e (a.add b) (f.add k)).uniq
      ((V.shrink_proj e a f).add (V.shrink_proj e b k))
  sup p q := by
    obtain ⟨_,a,f⟩ := V.refine_exists e p
    obtain ⟨_,b,k⟩ := V.refine_exists e q
    exact (V.shrink_proj e (a.sup b) (f.sup k)).uniq
      ((V.shrink_proj e a f).sup (V.shrink_proj e b k))
  inf p q := by
    obtain ⟨_,a,f⟩ := V.refine_exists e p
    obtain ⟨_,b,k⟩ := V.refine_exists e q
    exact (V.shrink_proj e (a.inf b) (f.inf k)).uniq
      ((V.shrink_proj e a f).inf (V.shrink_proj e b k))
  smul p t := by
    obtain ⟨_,a,f⟩ := V.refine_exists e p
    exact (V.shrink_proj e (a.scale (by rtrop) (V.up t.mod)) (f.scale t.mod)).uniq
      ((V.shrink_proj e a f).scale t _)

@[legal] theorem legal_drop : Legal (@drop G g κ C h) := by
  legal_intro I v lv d ld
  change Plot (fun i x (_ : Pt.Fits x g) => (v i).shrink (d i) x)
  apply plot_iff_legal.mpr
  legal_intro J i li x lx p lp
  rcases isEmpty_or_nonempty J with _ | ⟨j⟩
  · rw [funext fun j => show (v (i j)).shrink (d (i j)) (x j) = 0 from isEmptyElim j]
    legal
  exact plot_iff_legal.mpr (legal_shrink (v := fun j => v (i j)) (z := x) (d (i j.some))
    (by legal) lx.asLegal p)

theorem drops (p : x.Fits g) :
    ∃ X, (V.refine e).Projects X x ∧ V.Projects X (V.drop e x) :=
  let ⟨_,r,f⟩ := V.refine_exists e p
  ⟨_,r,V.shrink_proj e r f⟩

theorem drop_rep (r : (V.refine e).Projects X x) (f : X.Fits g) :
    V.Projects X (V.drop e x) := V.shrink_proj e r f

theorem drop_project (f : X.Fits g) :
    V.drop e ((V.refine e).project X (f.up e.1)) = V.project X f :=
  (V.drop_rep e ((V.refine e).projects_project _ _) f).eq.symm

theorem drop_onto (p : V.Pt) :
    ∃ z, z.Fits g ∧ V.drop e z = p := by
  obtain ⟨_,f,rfl⟩ := V.exists_project p
  exact ⟨_,V.fits_refine e ((V.refine e).projects_project _ _) f,V.drop_project e f⟩

variable (W : (C.views g).Obj)

theorem drop_leak {z : (W.refine e).Pt} (p : x.Fits g)
    (u : V.carrier ⟶ₕ W.carrier) (q : z.Fits g) :
    Tracks (x.leak u z) ((V.drop e x).leak u (W.drop e z)) := by
  obtain ⟨_,a,f⟩ := V.drops e p
  obtain ⟨_,b,k⟩ := W.drops e q
  exact (V.jointUnit W).tracks_refine e (a.leak (V := V.refine e) (W := W.refine e) u b) (f.leak u k)

theorem drop_move (p : x.Fits g) (u : V.carrier ≃ₕ W.carrier) (d : V.unit = W.unit) :
    W.drop e ((V.refine e).move (W.refine e) u d x) = V.move W u d (V.drop e x) := by
  obtain ⟨_,a,f⟩ := V.drops e p
  exact (W.drop_rep e (a.move (V := V.refine e) (W := W.refine e) u d) (f.move u d).fits).uniq (f.move u d)

theorem drop_act (p : x.Fits g) (u : V.carrier.Aut) :
    V.drop e ((V.refine e).act u x) = V.act u (V.drop e x) := V.drop_move e V p u rfl

end OAI.NumberTheory.RankCircuits.Arena.Obj
