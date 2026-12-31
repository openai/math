module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Transplant
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GreenThumb
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Padder

/-! # Chasing in a patch -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge

open DG _root_.CategoryTheory Filter Aglet Turnip

variable {I : Type} {M : Machine I}
  {C : Type} [Category.{0} C] [Preadditive C]
  {H : Hedge M} {X : H.grove.graph.Rep C}
  {P : Aglet I → Prop} {G : Guard M} {T : Turnip M}
  {peel : Prop} {A : Graph} {u : A.Map H.grove.graph}
  {a b c : H.Plot}

structure Garden (H : Hedge M) (P : Aglet I → Prop) (G : Guard M)
    (u : A.Map H.grove.graph) (X : H.grove.graph.Rep C)
    (T : Turnip M) (peel : Prop) extends H.Plotter P G u where
  patch : H.Patch P
  plants : H.grove.Plants X
  cooperates : H.grove.Cooperates X T
  strong : T.Strong H G peel

namespace Garden

variable (R : H.Garden P G u X T peel)

def chase : Graph.Chase X where
  rev e := ¬peel ∧ T.Sown H e.shoot
  unit h := R.cooperates.unit _ h.2
  id i :=
    ⟨Arrow.id R.toPlotter.toBasic.coherent i.val, R.plants.id _ rfl⟩
  comp e f :=
    ⟨e.seq R.toPlotter.toBasic.coherent f, R.plants.seq _ _ _ rfl⟩

section shift

variable (s : T.Transplant H G P)

def high (a) (h : s.On (a : H.Plot).val) : H.Plot :=
  ⟨_, (a.property.plus s.rx h.snd).plus s.ry (h.fst.add s.d)⟩

include R in
theorem high_ok (h : s.On a.val) (k : P a.val.ag) :
    P (high s a h).val.ag :=
  let p := R.patch
  p.add (a.property.ready.add s.rx h.snd) s.ry
    (p.add a.property.ready s.rx k s.px h.snd) s.py (h.fst.add s.d)

def rise (f : H.grove.edge a b) (h : s.On a.val) (j : s.On b.val) :
    H.grove.edge (high s a h) (high s b j) :=
  ⟨_,(f.legal.plus h.snd j.snd).plus (h.fst.add s.d) (j.fst.add s.d)⟩

theorem sum (z : Aglet I) : z+s.x+s.y = z+(s.y+s.x) := by
  rw [add_assoc,add_comm s.x s.y]

def climb (a : H.Plot) (h : s.On a.val) : H.grove.edge a (high s a h) :=
  ⟨_,s.nice.legal (sum s _) h⟩

theorem climb_permits (a : H.Plot) (h : s.On a.val) :
    permits H.st.U G (climb s a h).shoot :=
  s.permits.sow (sum s _) h

def stair (a : H.Plot) (h : s.On a.val) : X.obj a ≅ X.obj (high s a h) :=
  @asIso _ _ _ _ _ (R.cooperates.unit (climb s a h) (s.nice.sown (sum s _) h))


theorem rise_map (f : H.grove.edge a b) (h : s.On a.val) (j : s.On b.val)
    (k : s.Co f.shoot) :
    X.map (rise s f h j) =
      (R.stair s a h).inv ≫ X.map f ≫ (R.stair s b j).hom := by
  apply (cancel_epi (R.stair s a h).hom).mp
  rw [Iso.hom_inv_id_assoc]
  symm
  let g := R.toPlotter.toBasic.coherent
  exact (R.plants.seq f (climb s b j) (f.seq g (climb s b j)) rfl).symm.trans
    ((R.plants.same (f.seq g (climb s b j)) ((climb s a h).seq g (rise s f h j))
      (f.shoot.sow_square s.v k s.d h j)).trans (R.plants.seq (climb s a h) (rise s f h j) _ rfl))

/-- Transport relation pointing at the chosen stair. -/
inductive To (R : H.Garden P G u X T peel) (s : T.Transplant H G P) :
    {a b : H.Plot} → (X.obj a ≅ X.obj b) → Prop
  | mk (a : H.Plot) (h : s.On a.val) : To R s (R.stair s a h)

/-- Returning arrow belongs to small span. -/
theorem staircase_span {i j} (h : s.On (u.obj j).val)
    (e : H.grove.edge (u.obj i) (high s (u.obj j) h))
    (v : permits H.st.U G e.shoot) :
    (X.pre u).Span (X.map e ≫ (R.stair s (u.obj j) h).inv) := by
  obtain ⟨k,l⟩ := R.hits _ (R.high_ok s h (R.src j))
  have more (b) (q : u.obj k = b)
      (d : H.grove.edge (u.obj j) b) (t : permits H.st.U G d.shoot)
      (f : H.grove.edge (u.obj i) b) (v : permits H.st.U G f.shoot)
      (r : X.obj (u.obj j) ≅ X.obj b) (m : r.hom = X.map d) :
      (X.pre u).Span (X.map f ≫ r.inv) := by
    subst b
    exact .comp (R.toPlotter.span R.plants f v)
      (.inv (X := X.pre u) r (m.symm ▸ R.toPlotter.span R.plants d t))
  exact more _ l (climb s _ h) (climb_permits ..) e v _ rfl

end shift

variable {p : Petition M} (L : T.Batch H G P p)

def move : Graph.Chase.Move L.Ix X where
  tail := L.tail
  fresh := L.ok
  «to» i := R.To (L.s i)

theorem fresh : R.chase.Fresh u (R.move L) where
  hits a := (L.onPlots a).mono fun _ h => ⟨_,_,To.mk a h⟩
  small j := (L.onPlots (u.obj j)).mono fun i h => by
    obtain ⟨k,e⟩ := R.hits _ (R.high_ok (L.s i) h (R.src j))
    have more (b) (l : u.obj k = b) (d : H.grove.edge (u.obj j) b)
        (t : permits H.st.U G d.shoot)
        (w : X.obj (u.obj j) ≅ X.obj b)
        (m : w.hom = X.map d) (toB : R.To (L.s i) w) :
        ∃ r : X.obj (u.obj j) ≅ X.obj (u.obj k),
          R.To (L.s i) r ∧ (X.pre u).Span r.hom := by
      subst b
      exact ⟨w,toB,m.symm ▸ R.toPlotter.span R.plants d t⟩
    exact ⟨k,more _ e (climb (L.s i) _ h) (climb_permits ..)
      (R.stair (L.s i) _ h) rfl (.mk ..)⟩
  edge f := (L.co f.shoot).mono fun i k => by
    rintro _ _ _ _ ⟨h⟩ ⟨j⟩
    exact ⟨_,R.rise_map _ f h j k,
      fun v => ⟨v.1,(v.2.plus j.snd).plus (j.fst.add (L.s i).d)⟩⟩


section advancement
variable (s : T.Transplant H G P)

/-- Solution after climbing, normalized by returning along the stairs. -/
def Slips (f : H.grove.edge a b) (d : H.grove.edge c b) :=
  ∃ (h : s.On a.val) (j : s.On c.val) (r : A.Obj)
    (v : H.grove.edge (u.obj r) (high s a h)) (e : H.grove.edge (u.obj r) (high s c j)),
    T.Sown H v.shoot ∧ permits H.st.U G v.shoot ∧ permits H.st.U G e.shoot ∧
    X.map v ≫ (R.stair s a h).inv ≫ X.map f =
      X.map e ≫ (R.stair s c j).inv ≫ X.map d

private theorem slips (f : H.grove.edge a b) (d : H.grove.edge c b)
    (h : s.On a.val) (j : s.On c.val) (k : s.On b.val)
    (cf : s.Co f.shoot) (cd : s.Co d.shoot)
    (z : H.Plot) (ok : P z.val.ag)
    (v : H.grove.edge z (high s a h)) (e : H.grove.edge z (high s c j))
    (sv : T.Sown H v.shoot)
    (pv : permits H.st.U G v.shoot) (pe : permits H.st.U G e.shoot)
    (eq : T.agrees (v.shoot.seq (rise s f h k).shoot)
      (e.shoot.seq (rise s d j k).shoot)) :
    R.Slips s f d := by
  obtain ⟨r,rfl⟩ := R.hits z ok
  refine ⟨h,j,r,v,e,sv,pv,pe,?_⟩
  apply (cancel_mono (R.stair s _ k).hom).mp
  simp only [Category.assoc]
  rw [← R.rise_map s f h k cf, ← R.rise_map s d j k cd]
  let g := R.toPlotter.toBasic.coherent
  rw [← R.plants.seq v _ (v.seq g (rise s f h k)) rfl,
    ← R.plants.seq e _ (e.seq g (rise s d j k)) rfl]
  exact R.cooperates.agrees _ _ eq

end advancement

theorem advance (sa : H.Single a)
    (f : H.grove.edge a b) (d : H.grove.edge c b)
    (ok : (peel ∧ Identity d.shoot) ∨ R.chase.rev d) :
    ∃ p, ∃ L : T.Batch H G P p, ∀ᶠ i in L.tail, R.Slips (L.s i) f d := by
  rcases a with ⟨a,va⟩
  obtain ⟨a,e⟩ := sa
  dsimp at e
  subst_vars
  let z : H.Plot := ⟨_,va⟩
  let p : Petition M := ⟨a,c.val,b.val,f.shoot,d.shoot⟩
  have asks : T.Asks H peel p := ⟨va.ready,c.property,b.property,f.legal,ok⟩
  obtain ⟨L⟩ := R.strong.batch R.narrow asks R.patch R.bank
  refine ⟨p,L,?_⟩
  filter_upwards [L.onPlots z,L.onPlots c,L.onPlots b,L.co f.shoot,L.co d.shoot]
    with i h j k cf cd
  let s := L.s i
  obtain ⟨v,y,sv,pv,py,eq⟩ := R.strong.deliver R.narrow asks s.rx
    (L.width i) s.d h k j (L.paid i)
  have r : H.Ready (0+s.y) := by rw [zero_add]; exact s.ry
  have o : P (0+s.y) := by rw [zero_add]; exact s.py
  exact R.slips s f d h j k cf cd ⟨_,r.root⟩ o v y sv pv py eq

theorem clears {i} (h : H.Single (u.obj i)) (f : H.grove.edge (u.obj i) b)
    {d : H.grove.edge c b} (g : R.chase.rev d) :
    R.chase.Clears u f g := by
  obtain ⟨p,L,k⟩ := R.advance h f d (.inr g)
  refine ⟨_,R.move L,R.fresh L,k.mono ?_⟩
  rintro t ⟨onA,onC,r,v,e,sv,pv,_,eq⟩
  let s := L.s t
  have := R.cooperates.unit v sv
  refine
    ⟨r, asIso (X.map v) ≪≫ (R.stair s _ onA).symm,
      _, R.stair s _ onC, R.staircase_span s onA v pv,
      To.mk ..,e,?_⟩
  let ta := R.stair s _ onA
  let tc := R.stair s _ onC
  let z := R.chase.iso g
  change X.map e = (X.map v ≫ ta.inv) ≫ X.map f ≫ z.inv ≫ tc.hom
  change X.map v ≫ ta.inv ≫ X.map f = X.map e ≫ tc.inv ≫ z.hom at eq
  rw [← Category.assoc (X.map v ≫ ta.inv), Category.assoc (X.map v), eq,
    Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id,
    Category.comp_id]

include R in
theorem strip (w : peel) {i j} (h : H.Single (u.obj i))
    (f : H.grove.edge (u.obj i) (u.obj j)) :
    (X.pre u).Span (X.map f) := by
  let d : H.grove.edge (u.obj j) (u.obj j) := Arrow.id R.toPlotter.toBasic.coherent _
  obtain ⟨p,L,k⟩ := R.advance h f d (.inl ⟨w, .intro _⟩)
  have := L.ok
  obtain ⟨t,a,c,r,v,e,sv,pv,pe,eq⟩ := k.exists
  have := R.cooperates.unit v sv
  let s := L.s t
  let z := asIso (X.map v) ≪≫ (R.stair s _ a).symm
  have hz : (X.pre u).Span z.hom := R.staircase_span s a v pv
  rw [R.plants.id d rfl, Category.comp_id, ← Category.assoc] at eq
  change z.hom ≫ _ = _ at eq
  rw [← Iso.inv_hom_id_assoc z (X.map f), eq]
  exact .comp (.inv (X := X.pre u) z hz) (R.staircase_span s c e pe)

theorem kit (all : peel → ∀ a : H.Plot, P a.val.ag)
    (full : ¬peel → G = H.guard) :
    R.chase.Kit u (fun i => H.Single (u.obj i)) where
  cover a := by
    by_cases w : peel
    · obtain ⟨i,rfl⟩ := R.hits _ (all w a)
      exact ⟨i,.refl ..⟩
    obtain ⟨a',_,e,f,p,-,-,he,hf⟩ := R.strong.covers R.narrow R.patch R.bank a
    obtain ⟨i,rfl⟩ := R.hits a' p
    exact ⟨i,.trans (.edge (e := f) ⟨w,hf⟩) (.symm (.edge (e := e) ⟨w,he⟩))⟩
  pads := R.toPlotter.padded R.plants
  straight h e := by
    by_cases w : peel
    · exact R.strip w h e
    exact R.toPlotter.span R.plants e (by rw [full w]; exact e.legal.accepts)
  clears h e _ g := R.clears h e g


end Garden

/-- Resolution plus two-step coverage for the horizontal grove. -/
structure Shelters (H : Hedge M) (X : H.grove.graph.Rep C)
    (u : A.Map H.grove.graph) : Prop where
  resolves : X.Resolves u
  reach (a : H.Plot) :
    ∃ (i : A.Obj) (b : H.Plot)
      (e : H.grove.edge a b) (f : H.grove.edge (u.obj i) b),
      a.val.aux = b.val.aux ∧ a.val.width = b.val.width ∧
      (u.obj i).val.aux = b.val.aux ∧ (u.obj i).val.width = b.val.width ∧
      IsIso (X.map e) ∧ IsIso (X.map f)

/-- Resolving a sub-address patch; same guard. -/
theorem Plotter.shelters (π : H.Plotter P H.guard u)
    (patch : H.Patch P) (plants : H.grove.Plants X)
    (cop : H.grove.Cooperates X T) (strong : T.Strong H H.guard False) :
    H.Shelters X u where
  resolves :=
    let R : H.Garden P H.guard u X T False := ⟨π,patch,plants,cop,strong⟩
    (R.kit False.elim (fun _ => rfl)).resolves
  reach a := by
    obtain ⟨a',b,e,f,p,c,d,h,j⟩ := strong.covers π.narrow patch π.bank a
    obtain ⟨i,rfl⟩ := π.hits a' p
    exact ⟨i,b,e,f,c,h.width,d,j.width,cop.unit _ h,cop.unit _ j⟩

/-- Guard change. -/
theorem Plotter.strips (π : H.Plotter (fun _ => True) G u)
    (patch : H.Patch (fun _ => True)) (plants : H.grove.Plants X)
    (cop : H.grove.Cooperates X T) (strong : T.Strong H G True) :
    X.Resolves u :=
  let R : H.Garden _ G u X T True := ⟨π,patch,plants,cop,strong⟩
  (R.kit (fun _ _ => trivial) (fun h => (h trivial).elim)).resolves

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge
