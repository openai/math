module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.FrameDerivative

/-!
# Rigidification group

Given a biextension B of X and Y (by Gm),
over x in X take the torsor of rigidifications of its row (the
extension G_x of Y by Gm), i.e. splittings of Lie(G_x) ↠ Lie(Y).
We give a concrete representing object V as a vector extension of X.
No properness assumptions on X or Y here.

Using raw framing, giving a rigidification means giving a covector
c ∈ Lie(Y)*: namely lift v such that the frame is 1 + ε c(v).
Addition and transition are given by differentiating the corresponding
rules for frames.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory AlgebraicGeometry

open DualNumber

variable {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
variable {k : Type} [Field k] {X Y : AGp (Sp k)}
    {s : (Sp k).pt R} {t : (Sp k).pt S}

lemma covector_ext (φ : R →+* S) (h : s.map φ = t)
    {a b : X.Lie t →ₗ[S] S} (e : ∀ v, a (X.lieMap φ h v) = b (X.lieMap φ h v)) :
    a = b := (X.coBasis t).ext fun i => by simpa using e (X.coBasis s i)

lemma exists_co (f : Y ⟶ X) :
    ∃ g : X.coLie ⟶ Y.coLie,
      ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
        (a : X.coLie.pt s) (v : Y.Lie s),
        Y.coEval s (g.pt s a) v = X.coEval s a (f.d s v) := by
  obtain ⟨g,hg⟩ := exists_hom_of_local
    (fun s a => (Y.coEval s).symm (X.coEval s a ∘ₗ f.d s))
    (fun φ a => (Y.coEval _).injective (covector_ext φ rfl (by simp [coEval_map])))
    (by intros; rw [map_add,LinearMap.add_comp,map_add])
  exact ⟨g,by simp [hg]⟩

def rigCode (B : Biext X Y) : Y.coLie.Code X.alg :=
  (((X.prod Y).jetCode B.L).pull (inl X Y).alg).push (exists_co (inr X Y)).choose

lemma rig_zlt (B : Biext X Y) : (rigCode B).ZLT :=
  ((jetCode_zlt _ _).pull _).push _

lemma rigCode_val (B : Biext X Y) (φ : R →+* S) (h : s.map φ = t)
    (x : X.pt s) (v : Y.Lie s) :
    Y.coEval t ((rigCode B).val φ h (X.rawEquiv _ x)) (Y.lieMap φ h v) =
      tip B φ x v := by
  rw [rigCode,Code.push_val,(exists_co _).choose_spec,Code.pull_val]
  simp [-inl_pt]
  rw [tick_jet,shift_right]; rfl

/-- A representing group, with law for adding rigidifications. -/
structure Rig (B : Biext X Y) where
  G : AGp (Sp k)
  i : Y.coLie ⟶ G
  p : G ⟶ X
  rep : (rigCode B).ExtRep i p
  law {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (a b : G.pt s) :
    rep.val (a+b) = (Y.coEval s).symm (B.d (p.pt s a) (p.pt s b)) + rep.val a + rep.val b

lemma rig_exists (B : Biext X Y) : Nonempty (Rig B) := by
  obtain ⟨G,i,p,r,m⟩ := extension_exists (rig_zlt B)
    (fun a b => (Y.coEval _).symm (B.d a b))
    (fun φ h _ _ => (Y.coEval _).injective
      (covector_ext φ h (by simp [B.move_d,coEval_map,rigCode_val])))
    (by intros; rw [B.comm_d]) (by intros; rw [← map_add, ← map_add, B.assoc_d])
  exact ⟨⟨G,i,p,r,m⟩⟩

namespace Rig

variable {B : Biext X Y} (V : Rig B)

lemma seq : Extension V.i V.p := V.rep.seq

/-- As vector extension. -/
abbrev vec : X.VecExt := ⟨V.G,_,V.i,V.p,Y.isVector_coLie,V.seq⟩

/-- Raw coordinate. -/
def note (a : V.G.pt s) : Y.Lie s →ₗ[R] R :=
  Y.coEval s (V.rep.val a)

def pt (x : X.pt s) (c : Y.Lie s →ₗ[R] R) : V.G.pt s :=
  V.rep.pt x ((Y.coEval s).symm c)

@[simp] lemma p_pt (x : X.pt s) (c : Y.Lie s →ₗ[R] R) : V.p.pt s (V.pt x c) = x :=
  V.rep.p_pt ..

@[simp] lemma note_pt (x : X.pt s) (c : Y.Lie s →ₗ[R] R) : V.note (V.pt x c) = c := by
  simp [pt,note]

lemma ext_pt {a b : V.G.pt s} (e : V.p.pt s a = V.p.pt s b) (g : V.note a = V.note b) :
    a = b := V.rep.ext_pt e ((Y.coEval s).injective g)

lemma note_add (a b : V.G.pt s) :
    V.note (a+b) = B.d (V.p.pt s a) (V.p.pt s b) + V.note a + V.note b := by
  simp [note,V.law]

@[simp] lemma note_zero : V.note (0 : V.G.pt s) = 0 := by
  simpa using (V.note_add (0 : V.G.pt s) 0).symm

lemma note_act (a : V.G.pt s) (c : Y.coLie.pt s) :
    V.note (a + V.i.pt s c) = V.note a + Y.coEval s c := by
  simp [note,V.rep.act]

@[simp] lemma note_i (c : Y.coLie.pt s) : V.note (V.i.pt s c) = Y.coEval s c := by
  simpa using V.note_act 0 c

lemma note_map (φ : R →+* S) (h : s.map φ = t) (a : V.G.pt s) (v : Y.Lie s) :
    V.note (V.G.map φ h a) (Y.lieMap φ h v) =
      tip B φ (V.p.pt s a) v + φ (V.note a v) := by
  simp [note,V.rep.val_map,rigCode_val,coEval_map]

lemma note_local (φ : R →+* S) [IsLocalHom φ] (h : s.map φ = t) (a : V.G.pt s) (v : Y.Lie s) :
    V.note (V.G.map φ h a) (Y.lieMap φ h v) = φ (V.note a v) := by simp [V.note_map]

lemma note_rat (a : V.G.ratPt) (v : Y.ratLie) :
    V.note (V.G.ratMap s a) (Y.extend s v) = s.toRingHom (V.note a v) :=
  V.note_local ..

section
variable {X' Y' : AGp (Sp k)} {C : Biext X' Y'}
    {f : X ⟶ X'} {g : Y' ⟶ Y}
    (W : Rig C)

/-- The map of rigidification groups along an adjoint pair. -/
structure Over (σ : Slant B C f g) (l : V.G ⟶ W.G) : Prop where
  comm : l ≫ W.p = V.p ≫ f
  note {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
    (a : V.G.pt s) (v : Y'.Lie s) :
    W.note (l.pt s a) v = σ.d (V.p.pt s a) v + V.note a (g.d s v)

lemma exists_over (σ : Slant B C f g) : ∃ l, V.Over W σ l := by
  obtain ⟨l,hl⟩ := exists_hom_of_local (fun s a =>
      W.pt (f.pt s (V.p.pt s a)) (σ.d (V.p.pt s a) + V.note a ∘ₗ g.d s))
    (fun φ a => W.ext_pt (by simp) (covector_ext φ rfl (by
      intro v; simp [note_map,σ.move_d]; abel)))
    (fun s a b => W.ext_pt (by simp) (LinearMap.ext fun v => by
      simp [note_add,σ.d_add]; abel))
  exact ⟨l,Hom.ext_local (by intros; simp [hl]),by intros; simp [hl]⟩

namespace Over
variable {V W} {σ : Slant B C f g} {l l' : V.G ⟶ W.G} (h : V.Over W σ l)
include h

omit [IsLocalRing R] in
lemma p (a : V.G.pt s) : W.p.pt s (l.pt s a) = f.pt s (V.p.pt s a) :=
  congr_pt h.comm a

lemma unique (h' : V.Over W σ l') : l = l' :=
  Hom.ext_local (fun _ _ => W.ext_pt (by rw [h.p,h'.p])
    (LinearMap.ext fun _ => by rw [h.note,h'.note]))

end Over
end

section
variable {X' : AGp (Sp k)} {C : Biext X' Y} {W : Rig C} {V}
    {f : X ⟶ X'} {σ : Slant B C f (𝟙 _)} {l : V.G ⟶ W.G}

lemma Over.i (h : V.Over W σ l) : V.i ≫ l = W.i :=
  Hom.ext_local (fun _ _ => W.ext_pt (by simp [h.p,V.seq.zero_pt,W.seq.zero_pt])
    (LinearMap.ext fun _ => by simp [h.note,V.seq.zero_pt]))

lemma Over.pullback (h : V.Over W σ l) : IsPullback V.p l f W.p :=
  V.seq.isPullback_of_iso W.seq (h.i.trans (Category.id_comp _).symm) h.comm.symm

end

section
variable {k' : Type} [Field k'] {u : Sp k ⟶ Sp k'} {X' Y' : AGp (Sp k')}
  {C : Biext X' Y'} (W : Rig C)

/-- Identify rigidification groups under base change. -/
structure Under (a : Cart u X X') (b : Cart u Y Y') (c : Cart u V.G W.G) : Prop where
  comm : c.Comm a V.p W.p
  note {R : Type} [CommRing R] [IsLocalRing R]
    {s : (Sp k).pt R} {s' : (Sp k').pt R} (e : u.pt s = s')
    (z : V.G.pt s) (v : Y.Lie s) :
    W.note (c.pt e z) (b.d e v) = V.note z v

variable {a : Cart u X X'} {b : Cart u Y Y'}

lemma exists_under (hB : B = C.base a b) : ∃ c, V.Under W a b c := by
  subst B
  refine (cart_exists
    (fun z : V.G.pt _ => W.pt (a.pt rfl (V.p.pt _ z))
      (V.note z ∘ₗ (b.d rfl).symm.toLinearMap)) ?_ ?_ ?_).imp (fun c hc =>
      ⟨comm_of_local (by intros; simp [hc]),
        by rintro _ _ _ s _ rfl; simp [hc]⟩)
  · intro R S _ _ _ _ s t φ h z
    let g := along u φ h
    apply W.ext_pt (by simp [a.pt_map rfl rfl φ h g])
    apply covector_ext φ g
    intro v; obtain ⟨v,rfl⟩ := (b.d rfl).surjective v
    rw [note_map, ← b.d_lieMap rfl rfl φ h g]
    simp [note_map,tip_base _ _ _ rfl]
  · intro R _ _ s x y
    apply W.ext_pt (by simp)
    ext v; obtain ⟨v,rfl⟩ := (b.d rfl).surjective v
    simp [note_add,Biext.base_d _ _ _ rfl]
  · intro R _ _ s
    let f (z : W.G.pt (u.pt s)) : V.G.pt s :=
      V.pt ((a.pt rfl).symm (W.p.pt _ z)) (W.note z ∘ₗ (b.d rfl).toLinearMap)
    apply Function.bijective_iff_has_inverse.mpr
    exact ⟨f,fun x => V.ext_pt (by simp [f]) (by ext; simp [f]),
      fun x => W.ext_pt (by simp [f]) (by ext; simp [f])⟩

end
end Rig

/-! The coordinate really describes tangent lifts at every local x.

By the definition of frame, lifting v above the identity frame at 0
amounts to giving a unit in the dual numbers reducing to 1 (gap under
reduction is zero). Such units have additive coordinate Ink.tick
(coefficient of ε). When adding lifts using the right law there is
no shift in this coordinate. Thus a covector is precisely a linear
section, also respecting addition. Addition of sections using the left
law has the shift d by definition; transport has shift tip.
Hence note_add, note_map, note_pt and ext_pt give the representation
on local rings. -/

lemma Biext.tick_r (B : Biext X Y) (x : X.pt s) (v w : Y.Lie s) :
    Ink.tick (B.r (X.liftDual s x) v.dualPt w.dualPt) = 0 := by
  obtain ⟨b,h⟩ := right_form
    (fun a z => B.r a ((fst Y Y).pt _ z) ((snd Y Y).pt _ z))
    (by intros; simp [B.local_r]) x
  simpa [h] using map_add b ((inl Y Y).d s v) ((inr Y Y).d s w)

/-! ### The row at a rational x -/

def sliceMap (x : X.ratPt) (Y : AGp (Sp k)) : Y.alg.X ⟶ (X.prod Y).alg.X :=
  (inr X Y).alg.hom ≫ ((X.prod Y).ratTranslation (pairPt x 0)).hom

omit [IsLocalRing R] in
lemma sliceMap_pt (x : X.ratPt) (y : Y.pt s) :
    (sliceMap x Y).pt y.val = (pairPt (X.ratMap s x) y).val := by
  rw [sliceMap,Scheme.pt.pt_comp,alg_val,pt_ratTranslation]
  simp [ratMap,←pairPt_add]

def slice (L : Paper X Y) (x : X.ratPt) : Y.alg.X.Line := (sliceMap x Y).lineMap L

lemma tr_slice (L : Paper X Y) (φ : R →+* S) (x : X.ratPt) (y : Y.pt s) :
    tr (slice L x) φ y.val = gap L φ (X.ratMap s x) y := by
  rw [slice,tr_pull,sliceMap_pt]; rfl

lemma lineCode_slice (L : Paper X Y) (x : X.ratPt)
    (φ : R →+* S) (h : s.map φ = t) (y : Y.pt s) :
    Ink.toric t ((lineCode Y.alg (slice L x)).val φ h (Y.rawEquiv _ y)) =
      gap L φ (X.ratMap s x) y := by
  rw [lineCode_val, Ink.toric_gmOf]; exact tr_slice ..

structure Row (B : Biext X Y) (x : X.ratPt) where
  G : AGp (Sp k)
  i : GmGroup k ⟶ G
  p : G ⟶ Y
  rep : (lineCode Y.alg (slice B.L x)).ExtRep i p
  law {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (a b : G.pt s) :
    rep.val (a+b) = (Ink.toric s).symm (B.r (X.ratMap s x) (p.pt s a) (p.pt s b))
      + rep.val a + rep.val b

lemma row_exists (B : Biext X Y) (x : X.ratPt) : Nonempty (Row B x) := by
  obtain ⟨G,i,p,r,m⟩ := extension_exists (lineCode_zlt Y.alg (slice B.L x))
    (fun a b => (Ink.toric _).symm (B.r (X.ratMap _ x) a b))
    (fun φ h a b => (Ink.toric _).injective (by
      simpa [-lineCode_val,lineCode_slice] using B.move_r φ h (X.ratMap _ x) a b))
    (by intros; rw [B.comm_r]) (by intros; rw [← map_add, ← map_add, B.assoc_r])
  exact ⟨⟨G,i,p,r,m⟩⟩

namespace Row
variable {B : Biext X Y} {x : X.ratPt} (D : Row B x)

lemma seq : Extension D.i D.p := D.rep.seq

def ink (a : D.G.pt s) : Ink R := Ink.toric _ (D.rep.val a)

def pt (y : Y.pt s) (c : Ink R) : D.G.pt s :=
  D.rep.pt y ((Ink.toric _).symm c)

@[simp] lemma p_pt (y : Y.pt s) (c : Ink R) : D.p.pt s (D.pt y c) = y :=
  D.rep.p_pt ..

@[simp] lemma ink_pt (y : Y.pt s) (c : Ink R) : D.ink (D.pt y c) = c := by
  simp [ink,pt]

lemma ext_pt {a b : D.G.pt s} (e : D.p.pt s a = D.p.pt s b) (g : D.ink a = D.ink b) :
    a = b := D.rep.ext_pt e ((Ink.toric _).injective g)

lemma ink_add (a b : D.G.pt s) :
    D.ink (a+b) =
      B.r (X.ratMap s x) (D.p.pt s a) (D.p.pt s b) + D.ink a + D.ink b := by
  simp [ink,D.law]

@[simp] lemma ink_zero : D.ink (0 : D.G.pt s) = 0 := by
  simpa using (D.ink_add (0 : D.G.pt s) 0).symm

lemma ink_act (a : D.G.pt s) (c : (GmGroup k).pt s) :
    D.ink (a + D.i.pt s c) = D.ink a + Ink.toric _ c := by
  simp [ink,D.rep.act]

@[simp] lemma ink_i (c : (GmGroup k).pt s) : D.ink (D.i.pt s c) = Ink.toric _ c := by
  simpa using D.ink_act 0 c

@[simp] lemma pt_eta (a : D.G.pt s) : D.pt (D.p.pt s a) (D.ink a) = a :=
  D.ext_pt (by simp) (by simp)

lemma ink_map (φ : R →+* S) (h : s.map φ = t) (a : D.G.pt s) :
    D.ink (D.G.map φ h a) =
      gap B.L φ (X.ratMap s x) (D.p.pt s a) + Ink.map φ (D.ink a) := by
  simp [ink,D.rep.val_map,-lineCode_val,lineCode_slice]

lemma ink_local (φ : R →+* S) [IsLocalHom φ] (h : s.map φ = t) (a : D.G.pt s) :
    D.ink (D.G.map φ h a) = Ink.map φ (D.ink a) := by simp [D.ink_map]

lemma ink_rat (a : D.G.ratPt) :
    D.ink (D.G.ratMap s a) = Ink.map s.toRingHom (D.ink a) := D.ink_local ..

/-- Tautological frame. -/
def frame : D.G.alg.X.Rawˣ := D.rep.t.unit

lemma frame_sec :
    D.rep.t.d = lineCode D.G.alg (D.p.alg.hom.lineMap (slice B.L x)) := by
  rw [D.rep.sec, lineCode_pull]

lemma reg : (D.p.alg.hom.lineMap (slice B.L x)).Reg D.frame.val :=
  section_unit D.frame_sec

lemma hue_frame (a : D.G.pt s) : hue D.frame a = D.ink a :=
  Ink.un.injective ((locality_line D.frame_sec).unit_eval (D.G.rawEquiv _ a))

/-- Raw lie coordinate. -/
def tick (s : (Sp k).pt R) : D.G.Lie s →ₗ[R] R := logDerivRaw 0 D.frame

lemma tick_apply (w : D.G.Lie s) : D.tick s w = Ink.tick (D.ink w.dualPt) := by
  simp [tick,←tick_hue,D.hue_frame]

@[simp] lemma tick_i (w : (GmGroup k).Lie s) : D.tick s (D.i.d s w) = gmLie s w := by
  simp [tick_apply]

/-- ν on Lie(G_x) specified by rigidification c. -/
def nu (c : Y.Lie s →ₗ[R] R) : D.G.Lie s →ₗ[R] R :=
  D.tick s - c.comp (D.p.d s)

lemma nu_apply (c : Y.Lie s →ₗ[R] R) (w : D.G.Lie s) :
    D.nu c w = D.tick s w - c (D.p.d s w) := rfl

@[simp] lemma nu_i (c : Y.Lie s →ₗ[R] R) (w : (GmGroup k).Lie s) :
    D.nu c (D.i.d s w) = gmLie s w := by simp [nu_apply,D.seq.zero_d]

/-- Raw coordinate identifies the Lie extension with a product.
The linear sections are precisely graphs `tick = c`, i.e. `nu c = 0`. -/
lemma tick_product :
    Function.Bijective ((D.p.d s).prod (D.tick s)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro w h
    obtain ⟨u,rfl⟩ := (D.seq.exact_d s _).mp (congrArg Prod.fst h)
    have hu : u = 0 := by simpa using congrArg Prod.snd h
    simp [hu]
  · rintro ⟨v,t⟩
    obtain ⟨w,rfl⟩ := D.seq.surj_d s v
    refine ⟨w + D.i.d s ((gmLie s).symm (t - D.tick s w)),?_⟩
    simp [LinearMap.prod_apply,D.seq.zero_d]

lemma tick_local (φ : R →+* S) [IsLocalHom φ] (h : s.map φ = t) (w : D.G.Lie s) :
    D.tick t (D.G.lieMap φ h w) = φ (D.tick s w) := by
  simpa [tick] using logDerivRaw_local φ h 0 D.frame w

lemma tick_rat (w : D.G.ratLie) :
    D.tick s (D.G.extend s w) = s.toRingHom (D.tick _ w) :=
  D.tick_local ..

section
variable {X' Y' : AGp (Sp k)} {C : Biext X' Y'} {x' : X'.ratPt}
  {f : X ⟶ X'} {g : Y' ⟶ Y} (E : Row C x')

/-- Along an adjoint pair, with x and x' compatible. -/
structure Back (σ : Slant B C f g) (l : E.G ⟶ D.G) : Prop where
  comm : l ≫ D.p = E.p ≫ g
  ink {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R}
    (a : E.G.pt s) :
    D.ink (l.pt s a) = E.ink a - σ.val (X.ratMap s x) (E.p.pt s a)

lemma exists_back (σ : Slant B C f g) (hx : f.pt _ x = x') : ∃ l, D.Back E σ l := by
  subst x'
  obtain ⟨l,hl⟩ := exists_hom_of_local
    (fun s a => D.pt (g.pt s (E.p.pt s a)) (E.ink a - σ.val (X.ratMap s x) (E.p.pt s a)))
    (fun φ a => D.ext_pt (by simp) (by
      simp [ink_map]
      rw [← map_ratMap φ rfl, σ.move]
      simp; abel))
    (fun _ _ _ => D.ext_pt (by simp) (by simp [ink_add,σ.right]; abel))
  exact ⟨l,Hom.ext_local (by intros; simp [hl]),by intros; simp [hl]⟩

namespace Back
variable {D E} {σ : Slant B C f g} {l : E.G ⟶ D.G} (h : D.Back E σ l)
include h

omit [IsLocalRing R] in
lemma p (a : E.G.pt s) : D.p.pt s (l.pt s a) = g.pt s (E.p.pt s a) :=
  congr_pt h.comm a

lemma nu {c : Y.Lie s →ₗ[R] R} {c' : Y'.Lie s →ₗ[R] R}
    (e : ∀ v, c' v = σ.d (X.ratMap s x) v + c (g.d s v))
    (w : E.G.Lie s) :
    D.nu c (l.d s w) = E.nu c' w := by
  rw [nu_apply,nu_apply,show D.p.d s (l.d s w) = g.d s _ from
    by simpa using congr_d h.comm w,e,tick_apply,tick_apply,dualPt_d,h.ink]
  simp [Slant.d_apply,liftDual]
  abel

end Back
end

section
variable {x' z : X.ratPt}
  (E : Row B x') (F : Row B z)
  {H : AGp (Sp k)} (f : H ⟶ D.G) (g : H ⟶ E.G)

/-- Add rows, on any test group H over Y. -/
structure Join (l : H ⟶ F.G) : Prop where
  one : l ≫ F.p = f ≫ D.p
  two : l ≫ F.p = g ≫ E.p
  ink {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp k).pt R} (a : H.pt s) :
    F.ink (l.pt s a) =
      B.l (X.ratMap s x) (X.ratMap s x') (D.p.pt s (f.pt s a))
        + D.ink (f.pt s a) + E.ink (g.pt s a)

lemma exists_join (hx : x + x' = z) (h : f ≫ D.p = g ≫ E.p) : ∃ l, D.Join E F f g l := by
  subst z
  have eq {R : Type} [CommRing R] {s : (Sp k).pt R} (a : H.pt s) :
      E.p.pt s (g.pt s a) = D.p.pt s (f.pt s a) := congr_pt h.symm a
  obtain ⟨l,hl⟩ := exists_hom_of_local
    (fun s a => F.pt (D.p.pt s (f.pt s a))
      (B.l (X.ratMap s x) (X.ratMap s x') (D.p.pt s (f.pt s a)) +
        D.ink (f.pt s a) + E.ink (g.pt s a)))
    (fun φ a => F.ext_pt (by simp) (by
      simp [ink_map,eq]
      rw [← map_ratMap φ rfl, ← map_ratMap φ rfl x', B.move_l]; abel))
    (fun _ a b => F.ext_pt (by simp) (by
      simp [ink_add,eq]
      rw [eq_sub_iff_add_eq.mpr (eq_sub_iff_add_eq.mpr (B.quad ..))]
      abel))
  have e : l ≫ F.p = f ≫ D.p := Hom.ext_local (by intros; simp [hl])
  exact ⟨l,e,e.trans h,by intros; simp [hl]⟩

namespace Join
variable {D E F f g} {l : H ⟶ F.G} (h : D.Join E F f g l)
include h

lemma nu (c c' c'' : Y.Lie s →ₗ[R] R)
    (e : c'' = B.d (X.ratMap s x) (X.ratMap s x') + c + c')
    (w : H.Lie s) :
    F.nu c'' (l.d s w) = D.nu c (f.d s w) + E.nu c' (g.d s w) := by
  have ha := congr_d h.one w
  have hb := congr_d (h.two.symm.trans h.one) w
  simp at ha hb
  rw [nu_apply,nu_apply,nu_apply,e,ha,hb,tick_apply,tick_apply,tick_apply,dualPt_d,h.ink]
  simp [Biext.d_apply,liftDual]
  abel

end Join
end

variable {k' : Type} [Field k'] {u : Sp k ⟶ Sp k'} {X' Y' : AGp (Sp k')}
  {C : Biext X' Y'} {x' : X'.ratPt} (E : Row C x')

/-- Identify rows under base change. -/
structure Under (b : Cart u Y Y') (c : Cart u D.G E.G) : Prop where
  comm : c.Comm b D.p E.p
  ink {R : Type} [CommRing R] [IsLocalRing R]
    {s : (Sp k).pt R} {s' : (Sp k').pt R} (e : u.pt s = s') (z : D.G.pt s) :
    E.ink (c.pt e z) = D.ink z

variable {a : Cart u X X'} {b : Cart u Y Y'}

lemma exists_under (hB : B = C.base a b) (hx : x = a.liftRat x') :
    ∃ c, D.Under E b c := by
  subst B x
  refine (cart_exists
    (fun z => E.pt (b.pt rfl (D.p.pt _ z)) (D.ink z)) ?_ ?_ ?_).imp (fun c hc =>
      ⟨comm_of_local (by intros; simp [hc]), by rintro _ _ _ s _ rfl; simp [hc]⟩)
  · intro R S _ _ _ _ s t φ h z
    apply E.ext_pt (by simp [b.pt_map rfl rfl φ h (along u φ h)])
    simp [ink_map,gap_carry _ _ _ rfl,Cart.pt_ratMap_liftRat]
  · intro R _ _ s x y
    apply E.ext_pt (by simp)
    simp [ink_add,Biext.base_r _ _ _ rfl,Cart.pt_ratMap_liftRat]
  · intro R _ _ s
    exact Function.bijective_iff_has_inverse.mpr
      ⟨fun z => D.pt ((b.pt rfl).symm (E.p.pt _ z)) (E.ink z),
        fun z => by simp, fun z => by simp⟩

variable {D E} {c : Cart u D.G E.G} {s' : (Sp k').pt R}

lemma Under.nu (h : D.Under E b c) (e : u.pt s = s')
    {q : Y.Lie s →ₗ[R] R} {q' : Y'.Lie s' →ₗ[R] R}
    (t : ∀ v, q' (b.d e v) = q v)
    (w : D.G.Lie s) :
    E.nu q' (c.d e w) = D.nu q w := by
  rw [nu_apply, nu_apply, ← h.comm.d, t, tick_apply, tick_apply, Cart.dualPt_d, h.ink]

end Row

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
