module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Pipe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Screen
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Outline

/-!
Thus on a rig, WK pulls via Journey recover the representative obtained
by Ferry and then carried up to that rig. Key hypothesis: the initial
representative comes from the layer.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open _root_.CategoryTheory AG Space Mint

variable {R : Roster} {S T : Shape R}

open Shape Lamp Canal

variable {A : Ordnance S} {m n : ℕ} {t : Trait T}
  {M : Model (.plain S m) A.T} {U : Space R.k} {src : U ⟶ M.space}
  {P : Arch M (.plain T n) t src} {dot : Bows S T}
  {X : Space R.k} {G : GD X} {Y : A.Rig} {ω : X ⟶ Y.M.special.space}
  {O : Layer T} {p : Scan A.D O.reed}

variable {anchor : GD.Map G Y.M.special.gd ω}

lemma Relief.pre {w h} {δ : GD.Map G (M.foyer src) w}
    {g : GD.Map G O.spAct.gd h} (r : Relief P dot anchor p δ g)
    {Z} {H : GD Z} {i} (u : GD.Map H G i) :
    Relief P dot (u.trans anchor) p (u.trans δ) (u.trans g) where
  back := let ⟨a,e,b⟩ := r.back; ⟨a,e,b.pre u⟩
  low := r.low
  base _ := r.base _
  actor _ := r.actor _
  bows := fun _ _ _ _ _ _ => r.bows _

section

variable {B : Ordnance T} {L : (mate A B).Cell O} {σ τ : Type} [Finite σ] [Finite τ]
  {E : (mate A B).Edition σ} {F : A.Edition τ}

def Tray.Surface (s : Tray E L) :=
  ∃ h, ∃ g : GD.Map O.spAct.gd s.node.gd h, Together s.win.map (L.M.special.gdMap.trans g)

lemma Tray.transfer {s : Tray E L} (o : s.Surface)
    {N : Node R.k} {f f'} {m : GD.Map N.gd L.M.special.gd f}
    {m' : GD.Map N.gd L.M.special.gd f'}
    (e : Nonempty (GD.Transform (m.trans L.M.special.gdMap) (m'.trans L.M.special.gdMap)))
    {x : N.K} (c : Carries m s.rep x) :
    Carries m' s.rep x := by
  obtain ⟨_,g,b⟩ := o
  obtain ⟨e⟩ := e
  apply carried s.win.gaze rfl
  exact (((carry s.win.gaze s.k).trans c).transform (b.pre m).transform |>.transform
    ⟨e.post g⟩).transform (b.pre m').symm.transform

variable [ClearSky R] [ChartedAPI R.k] [ScanAPI R] [WK.StackAPI R.k]
    {s : Tray E L} {t : Tray F Y.cell}
    {P : Arch M (.plain T n) B.T src} {c : Current S T}
    {g : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
    (o : s.Surface) (k : Backlit A P dot)
    (d : Across P dot c p Y.r.scan g s t)

include o k d

lemma Across.carries
    {N : Node R.k} {ω w h} {anchor : GD.Map N.gd Y.M.special.gd ω}
    {δ : GD.Map N.gd (M.foyer src) w} {f : GD.Map N.gd L.M.special.gd h}
    (r : Relief P dot anchor p δ (f.trans L.M.special.gdMap))
    {x : N.K} (cx : Carries anchor t.rep x) : Carries f s.rep x := by
  obtain ⟨_,L₂,t₂,_,⟨_,_,s₁,_,⟨a,da⟩,_,v,Q,F⟩,b,db⟩ := d
  obtain ⟨_,helm⟩ := F.helm
  have ca : Carries a.special.gdMap s.rep s₁.rep := da.rep
  have cb : Carries b.special.gdMap t₂.rep t.rep := db.rep
  refine descend_with (Z := t₂.win.view) Q.gate_surj (cb.trans cx) ?_
  intro W _ _ u edge t z ct
  have l := outline helm da.reads db.reads edge (anchor := u.trans anchor) z
  have e := l.unique (r.pre u) k (ScanAPI.sp L.holds.valid)
  refine Tray.transfer o (m := (edge.trans Q.spMap).trans a.special.gdMap) (m' := u.trans f) e ?_
  exact ca.trans (F.rep.trans ct)

lemma Across.port
    {Z : (mate A B).Rig} {a : L.Arrow Z.cell} (ha : a.layer.reed.Reads Z.r.scan p)
    {V} {v : V ⟶ Y.M.space} {Q : Portico Y.M Z.M v} {s'}
    (h : Helm P Q s' dot Y.r.scan Z.r.scan) :
    Carries (Q.spMap.trans a.special.gdMap) s.rep
      ((t.win.view.fromRestrict (Y.M.gate v)).kPull t.rep) := by
  let b := Cell.Arrow.refl Y.cell
  have hb : b.layer.reed.Reads Y.r.scan Y.r.scan := fun _ _ _ _ => rfl
  let anchor := Y.M.special.gd.restrictMap (Y.M.gate v)
  have z : Together ((GD.refl _).trans anchor) (anchor.trans b.special.gdMap) := by
    refine ⟨rfl,?_⟩
    ext _ x : 1
    exact Reframe.Arrow.ext rfl (Actor.lower_refl _).symm
  exact d.carries o k (outline h ha hb (GD.refl _) z) (carry _ _)

end

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
