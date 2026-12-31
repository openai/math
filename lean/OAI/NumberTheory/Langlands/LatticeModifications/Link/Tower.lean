module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LintelOrchard
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.RadioPost
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Wrap.Picture
import OAI.NumberTheory.Langlands.Fringe
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PlumbProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge.Radio
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Gloss
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Drift
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Framed.Pixel
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Pilot
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Pixel

@[expose] public noncomputable section

/-!
## DriveProof

Derive the drive rule from invariant marks.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link
open AG Space Wall Shape _root_.CategoryTheory Step
open scoped Matrix

variable {R : Roster} {S : Shape R} {O : Layer S} {h : (1:ℕ∞) ≤ O.level}
    {A : R.Alg}

private lemma vane {T} {M : Model O T} (P : M.Pictorial h)
    {g} {x y : M.space A} (move : M.gd.Edge g x y) (j : S.Panel)
    (e : (P.Line j).val.Frame x) :
    let u := Edge.src (S.fringeEdge j (P.toOne.arr.app g))
    ∃ e', P.v y j e' = (S.fringeStep j).rim u *ᵥ P.v x j e := by
  let e' : (P.Line j).val.Frame y :=
    ⟨((P.Line j).sheaf.actEquiv move).symm.trans e.coeffL⟩
  refine ⟨e',?_⟩
  have q (z : S.Seat j → A) :
      P.v y j e' ⬝ᵥ ((S.cotangent j).mat (P.toOne.arr.app g) *ᵥ z)
        = P.v x j e ⬝ᵥ z := by
    rw [← P.coeff_q,← P.coeff_q]
    exact (congrArg _ ((P.q j).app_act move z)).trans
      (congrArg e.coeff ((P.Line j).sheaf.actEquiv move |>.symm_apply_apply _))
  have n : P.v x j e = ((S.cotangent j).mat (P.toOne.arr.app g))ᵀ *ᵥ P.v y j e' := by
    rw [Matrix.mulVec_transpose]
    ext i
    have := q (Pi.single i 1)
    rw [Matrix.dotProduct_mulVec,dotProduct_single,dotProduct_single,mul_one,mul_one] at this
    exact this.symm
  rw [n,fringe_cotangent,Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    ← map_inv, ← Edge.rim_mul,map_inv,mul_inv_cancel,rim_one,Matrix.one_mulVec]

variable {f : Fan S} {w : f.Wrap}

-- The pushed-down transition is the first coefficient of the top transition.
private lemma rotate
    {g : (w.sailModel O h).gd.arr A} {x y} {z z' : S.sailSpace A}
    (move : (w.sailModel O h).gd.Edge g (x,z) (y,z'))
    {a : S.Actor ⊤ A} (down : g.actor = Actor.lower le_top a)
    (e : Harness z) :
    ∃ e' : Harness z', ∀ j, e'.vec j = rotor a j *ᵥ e.vec j := by
  let P := w.pictorial O h
  choose e' h' using fun j => vane P move j ⟨(e.e j).coeffL⟩
  refine ⟨⟨fun j => ⟨(e' j).coeffL⟩⟩, fun j => (h' j).trans ?_⟩
  suffices u : Edge.src (S.fringeEdge j (P.toOne.arr.app g)) = cog a j by rw [u]; rfl
  change Gauge.map (R.res₁ A)
    (Gauge.map (JetRing.lower h) ((S.srcLead j.1 j.2).act g.actor)) = _
  rw [down]
  have eq : WittVector.constantCoeff.comp (R.unjet A) =
      ((R.res₁ A).comp (JetRing.lower h)).comp (JetRing.lower le_top) := by
    apply RingHom.ext
    intro x
    obtain ⟨x,rfl⟩ := JetRing.of_surjective x
    simp [Ground.res₁, WittVector.constantCoeff_apply, Ground.unjet_of, JetRing.residue_of]
  exact congrArg (fun r => Gauge.map r ((S.srcLead j.1 j.2).act a)) eq.symm

variable [IsIso O.forget] {F : FieldOver R.toGround}

private lemma swing
    (w : f.Wrap) (s : Spring F) (x : Lens S F.ring) {a : S.Actor ⊤ F.ring} (ha : a.Fits 0)
    (y : S.sailSpace F.ring) :
    ∃ y' g, (w.sailModel O h).gd.Edge g (s.plate O x,y) (s.plate O (ha.act x),y') ∧
      g.actor = Actor.lower le_top a := by
  let M := w.sailModel O h
  let z : M.space F.ring := (s.plate O x,y)
  let b : S.Actor O.level F.ring := Actor.lower le_top a
  have fits : b.Fits (M.input.app z) := by
    rw [← (M.yacht_one h).inputs]
    exact ha.lower _
  let z' := M.act.act b z fits
  refine ⟨z'.2, ⟨z,b,fits⟩, ⟨rfl,Prod.ext ?_ rfl⟩,rfl⟩
  change M.map.app (M.act.act b z fits) = s.plate O _
  rw [s.pinpoint]
  constructor
  · rw [M.equivariant.act]
    exact (O.t_lift ..).trans (s.plate_t O x)
  · have eqv := M.equivariant.trans O.yacht_base
    rw [← Space.comp_app,eqv.act]
    unfold lensBase
    rw [Actor.Fits.forget_act]
    exact congrArg (ha.lower le_top).act (s.plate_base O x)

variable {J C I : Type} {D : Dialect J C S.Panel I} (v : Wax w h D)

lemma Wax.drive (reed : ∀ b i, ∃ (K : QIdeal (w.sailModel O h).space) (r : ℝ),
      (∀ z, v.m.x z b i = r * z.A.vIdeal (K.val z.x)) ∧
      ∀ {A} (g : (w.sailModel O h).gd.arr A),
        K.val ((w.sailModel O h).gd.src.app g) = K.val ((w.sailModel O h).gd.tgt.app g)) :
    v.Drive := by
  intro F s x a ha y e
  obtain ⟨y',g,move,down⟩ := swing (h:=h) w s x ha y
  obtain ⟨e',q⟩ := rotate move down e
  refine ⟨y',e',?_,q⟩
  funext b i
  obtain ⟨K,r,read,inv⟩ := reed b i
  unfold pitch marks
  rw [read,read]
  exact congrArg (fun k => r * s.env.vIdeal k / v.u)
    ((congrArg K.val move.1.symm).trans ((inv g).trans (congrArg K.val move.2)))

end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## DustProof — Stability after play

We can also read the *grid*, up to Through, from normalized angular
vectors evaluated on the cone polynomials. Normalized means unit,
not involving the deep radial factor of Δ. This decouples the depth
needed for polynomials from contact length.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open AG Space Wall Shape _root_.CategoryTheory Insertion

attribute [local instance_reducible] FieldOver.valEnv

variable {R : Roster} {S : Shape R}
    {F : FieldOver R.toGround} {O : Layer S}

lemma Harness.breath {y : S.sailSpace F.ring} (e : Harness y) :
    ∃ δ : R.meadow S.Rung F.ring, ∀ j i, cell δ j i = e.vec j i := by
  classical
  have proj := (ConcreteCategory.bijective_of_isIso (core.proj R.p F.ring)).surjective
  let r := Equiv.ofBijective (toRung (S:=S)) bijective_toRung
  let v (a : S.Rung) : F.ring :=
    e.vec ⟨(r.symm a).1,(r.symm a).2.1⟩ (r.symm a).2.2
  choose δ h using fun a => proj (v a)
  refine ⟨δ, fun j i => (h (r ⟨j.1,j.2,i⟩)).trans ?_⟩
  unfold v; rw [Equiv.symm_apply_apply]

lemma Spring.key {y y' : S.sailSpace F.ring} (e : Harness y) (e' : Harness y')
    (s : Spring F) {d} {δ δ' : R.meadow S.Rung F.ring}
    (h : ∀ j i, cell δ j i = e.vec j i) (h' : ∀ j i, cell δ' j i = e'.vec j i)
    [IsIso O.forget] {x x' : Lens S F.ring}
    (base : ∀ i, S.pixel i (lensBase O x) - S.pixel i (lensBase O x') ∈ haze s.env d)
    (dir : ∀ j i, e.vec j i - e'.vec j i ∈ haze s.env d) :
    ∀ k, Tables.readKey (O:=O) (s.plate O x,δ) k -
      Tables.readKey (s.plate O x',δ') k ∈ haze s.env d := by
  rintro (_|(i|i))
  · simp only [Tables.readKey,s.plate_t,sub_self]; exact Ideal.zero_mem _
  · simp only [Tables.readKey,s.plate_base]; exact base _
  · obtain ⟨⟨a,b,c⟩,rfl⟩ := bijective_toRung.surjective i
    change cell δ ⟨a,b⟩ c - cell δ' ⟨a,b⟩ c ∈ _
    rw [h,h']
    exact dir _ _

variable {f : Fan S} {w : f.Wrap} {h : (1 : ℕ∞) ≤ O.level}
    {J C I : Type} [LinearOrder J] [LinearOrder C]
    [Fintype J] [Fintype C] [Nonempty C] [LinearOrder I]
    {D : Dialect J C S.Panel I} {v : Wax w h D}

namespace Tables.Reads

variable {q : Inspection (w.sailModel O h).space} {c : Option S.Panel → I → q.ι}
    {l : Lace (w.sailModel O h).special.gd (Option S.Panel) I}
    (r : v.t.Reads w h l (D.slope f.speed) q c)
    (law : v.m.Law) (clean : D.Clean v.m v.P v.u)
    (catch_ : ∀ b i, Fret.Catches v.m q (c b i) (v.t.rate b i) b i v.P)
include r law clean catch_

variable [IsIso O.forget]

private lemma tone (s : Spring F) (x : Lens S F.ring)
    {y : S.sailSpace F.ring} (e : Harness y) {δ : R.meadow S.Rung F.ring}
    (he : ∀ j i, cell δ j i = e.vec j i) (z : S.Panel → ℝ) :
    (v.grille s x y z).Through (D.grid (D.bias z)
      (fun b i => v.t.trillAt s.env (D.T b i*v.u) (s.plate O x) δ b i / v.u)) D.τ := by
  let g : Bridle y δ := ⟨e,fun _ => 1, fun j i => by rw [he, one_mul]⟩
  let a := s.mark w h x y
  obtain ⟨k,kx,kg⟩ := r.pull s.env s.alg a.x δ g (fun _ => one_ne_zero)
  refine Speech.through (s:=⟨z,0,v.pitch s x y⟩) (t:=⟨z,0,_⟩)
    clean.toFit rfl ?_
  refine Fret.mirror law clean.trial catch_ (z:=a) s.alg kx ?_ ?_
  · exact fun b i => div_nonneg
      (trill.nonneg _ (r.pos ..).le (mul_nonneg (clean.trial.hier.pos ..).le
        clean.trial.money.le) _) clean.trial.money.le
  intro b i
  rw [div_mul_cancel₀ _ clean.trial.money.ne',Tables.trillAt,min_eq_right (trill.cap ..)]
  have zero (j) : s.env.val (s.env.ι (g.m j)) = 0 :=
    s.env.val_isUnit isUnit_one
  simpa only [zero,mul_zero,Finset.sum_const_zero,zero_add,sub_zero] using!
    kg (D.T b i*v.u) b i

lemma dust {L} (hL : 0 ≤ L) (tune : v.t.Tuned L) :
    v.Dust (L * (D.j * v.u)) := by
  intro F s x x' y y' e e' base dir z
  obtain ⟨δ,a⟩ := e.breath
  obtain ⟨δ',a'⟩ := e'.breath
  have same (b i) :
      v.t.trillAt s.env (D.T b i * v.u) (s.plate O x) δ b i =
      v.t.trillAt s.env (D.T b i * v.u) (s.plate O x') δ' b i := by
    refine tune b i s.env (s.plate O x,δ) (s.plate O x',δ') _
      (mul_nonneg (clean.trial.hier.pos ..).le clean.trial.money.le)
      (fun k => haze_anti _ ?_ (s.key e e' a a' base dir k))
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (clean.thresholds ..) clean.trial.money.le) hL
  refine (tone r law clean catch_ s x e a z).trans ?_
  simp_rw [same]
  exact (tone r law clean catch_ s x' e' a' z).symm

end Tables.Reads
end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Rigid — Stiffness bound

Terminal reaches are backed by vanishing loci over an orchard.
The plumb draw meets each canopy at most in an isolated point,
by wing narrowing with the orchard dimension bound. The coordinates
therefore vanish on this pullback zero locus near zero.
Quantitatively this implies stiffness by the power-membership lemma.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link
open AG Space Wall Axle Shape Triangle _root_.CategoryTheory Filter

attribute [local instance_reducible] Roster.duo

variable {R : Roster} {S : Shape R} {O : Layer S} [IsIso O.forget]

lemma cell_comm {A B} (φ : A ⟶ B) (z : R.meadow S.Rung A) (j : S.Panel) (i : S.Seat j) :
    cell ((R.meadow S.Rung).map φ z) j i = φ (cell z j i) :=
  congrArg (fun f => f.hom (z (toRung ⟨j.1,j.2,i⟩))) (core.map_proj R.p φ)

lemma cell_mem {A} (z : R.meadow S.Rung A) (p)
    (h : point z p = foot S) (j : S.Panel) (i : S.Seat j) :
    cell z j i ∈ p.asIdeal := by
  rw [← point_toResidue] at h
  rw [← primeMap_toResidue p ⊥]
  change toResidue p (cell z j i) = 0
  rw [← cell_comm,(at_foot _).mp h]
  exact map_zero _

open TopologicalSpace

variable [ChartDimAPI R.k]

lemma nerve_dives {X : Space R.k} (hx : PerfectQP X)
    (z : X ⟶ R.meadow S.Rung) (I : QIdeal X)
    {s} (hs : IsOpen s) (hm : foot S ∈ s)
    (vanish : ∀ v ∈ I.vanishing, ptMap z v ∈ s → ptMap z v = foot S) :
    ∀ᶠ N : ℝ in atTop, ∀ (A : ValEnv R.k) (x : X A.R),
      A.center (z.app x) = foot S →
      Dives (S:=S) A (z.app x) (N⁻¹ * A.vIdeal (I.val x)) := by
  have := hx.qcSepScheme
  have := hx.charted.noetherian
  have h : ∀ᶠ N : ℝ in atTop, ∀ j : S.Panel, ∀ i : S.Seat j, ∀ (A : ValEnv R.k) (x : X A.R),
      A.center x ∈ ptMap z ⁻¹' s → cell (z.app x) j i ≠ 0 →
      A.vIdeal (I.val x) ≤ N * A.val (A.ι (cell (z.app x) j i)) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
    exact nerve (hs.preimage (continuous_ptMap z)) (NoetherianSpace.isCompact _) I
      (fun x => cell (z.app x) j i)
      (by intros; rw [z.naturality]; exact cell_comm ..)
      (fun x p m v => cell_mem _ _ (vanish (point x p) v m) j i)
  filter_upwards [h,eventually_gt_atTop 0] with N hn pos A x e j i nz
  exact (inv_mul_le_iff₀ pos).mpr (hn j i A x (show A.center (z.app x) ∈ s from e.symm ▸ hm) nz)

variable [MeadowQP R.toGround] [WingIsolation R] [RoomLaw R]
  {D : Type} [Finite D] {b : D → Badge S R.home}

private lemma narrow {l : ℕ} [NeZero l] (hb : Orchard b l) (a : Badge S R.home) :
    ∃ s, IsOpen s ∧ foot S ∈ s ∧ ∀ v ∈ s,
      ptMap (riser (a.low l)) v ∈ (⋃ j, (b j).canopy l) → v = foot S := by
  have h (j : D) := a.plumb_narrow (b j)
    (flightPQP.charted.red (GD.isClosed_hull _ _).isLocallyClosed) (hb.dim j)
    (range_red _).ge
  rw [show a.plumb ≫ S.forget le_top = riser (a.low l) from
    hom_ext fun _ x => a.plumb_low x l] at h
  choose s hs hm hh using h
  refine ⟨_,isOpen_iInter_of_finite hs, Set.mem_iInter.mpr hm,fun v m hv => ?_⟩
  obtain ⟨j,hv⟩ := Set.mem_iUnion.mp hv
  exact hh j v (Set.mem_iInter.mp m j) hv

variable {f : Fan S} {w : f.Wrap} {h : (1 : ℕ∞) ≤ O.level} [NeZero O.level]

lemma one_stiff (rep : PQPRep (w.sailModel O h).map)
    (hb : Orchard b O.level) (a : Badge S R.home)
    {I : QIdeal (w.sailModel O h).space}
    (inc : I.vanishing ⊆ ptMap ((w.sailModel O h).map ≫ O.base) ⁻¹' ⋃ j, (b j).canopy O.level) :
    ∀ᶠ N : ℝ in atTop, ∀ q : Spin S, q.A.center q.x.2 = foot S.duo →
      ∀ y, Dives (S:=S) q.A (Spin.z q false)
        (N⁻¹ * q.A.vIdeal (I.val (cockpit (w:=w) (h:=h) a q y).x)) := by
  let π := (w.sailModel O h).map
  let g := Disc.trace a O
  let z := pb.snd π g ≫ prod.snd ≫ half S false
  have comm : pb.fst π g ≫ π ≫ O.base = z ≫ riser (a.low O.level) := by
    rw [← Category.assoc,pb.condition]
    exact hom_ext fun _ x => congrArg Prod.snd (Disc.trace_forget (O:=O) a _)
  obtain ⟨s,hs,hm,hd⟩ := narrow hb a
  have cut (v) (hv : v ∈ (I.pull (pb.fst π g)).vanishing)
      (m : ptMap z v ∈ s) : ptMap z v = foot S := by
    rw [QIdeal.vanishing_pull] at hv
    apply hd _ m
    rw [← ptMap_comp,← comm,ptMap_comp]
    exact inc hv
  have hl : PerfectQP R.line := PerfectQP.of_iso R.lineMeadow (MeadowQP.pqp _)
  have hp : PerfectQP (pb π g) :=
    rep (pb.isPullback ..) (hl.prod (MeadowQP.pqp (G:=R.toGround) S.duo.Rung))
  filter_upwards [nerve_dives hp z _ hs hm cut] with N hn q e y
  refine hn q.A ⟨((cockpit (w:=w) (h:=h) a q y).x,q.x), rfl⟩ ?_
  change ptMap (half S false) (q.A.center q.x.2) = _
  rw [e,half_foot]

lemma exists_stiff {I : Type}
    {m : Bean (w.sailModel O h).farm.param.Touch (Option S.Panel) I}
    (rep : PQPRep (w.sailModel O h).map)
    (hb : Orchard b O.level)
    (back : ∀ n, m.F.dim n = 0 → ∃ i : QIdeal (w.sailModel O h).space,
      (∀ z, m.reach z n = z.A.vIdeal (i.val z.x)) ∧
      (i.vanishing ⊆ ptMap ((w.sailModel O h).map ≫ O.base) ⁻¹' ⋃ j, (b j).canopy O.level)) :
    ∃ c : ℝ, 0 < c ∧ ∀ j, Stiff m (b j) c := by
  have ev : ∀ᶠ N : ℝ in atTop, ∀ j, Stiff m (b j) N⁻¹ := by
    unfold Stiff
    refine eventually_all.mpr fun j => eventually_all.mpr fun n =>
      eventually_all.mpr fun hn => ?_
    obtain ⟨i,h,inc⟩ := back n hn
    filter_upwards [one_stiff rep hb (b j) inc] with N e a k y
    rw [h]
    exact e a k y
  obtain ⟨N,e,p⟩ := (ev.and (eventually_gt_atTop 0)).exists
  exact ⟨_,inv_pos.mpr p,e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Tower — Radio slides and leaps, by pilot injectivity and the pixel calculation
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open Wall Shape Scene AG

lemma leapLaw {R : Roster} (S : Shape R) (F : FieldOver R.toGround) : LeapLaw S F where
  radio b := ⟨_,b.castle_strings F,b.castle_badge F,b.castle_data F⟩
  leap {x y δ} e z data := by
    have sz := Watermark.small z
    refine ⟨fun j i => sz _, fun i => ?_⟩
    have sh : y.data = x.data * rise (fun j => core.proj R.p _ (δ j)) := by
      rw [← y.pilot_full,← x.pilot_full,data,← S.full_reedRise]
      exact map_mul (Matrices.map (R.unjet F.ring)) _ _
    obtain ⟨s,pos,deep⟩ := Tags.exists_depth_teich (p:=R.p) sz
    simp only [Tags.comap_depth] at deep
    exact (Framed.pixel_box (residual S F).pilot_bijective.injective
      (Depths.Native.const pos) e.symm i
      (fun j => deep (toRung ⟨i,j⟩))
      ((congrFun sh i).trans (Shape.mul_shear ..))).1

end OAI.NumberTheory.Langlands.LatticeModifications.Link
