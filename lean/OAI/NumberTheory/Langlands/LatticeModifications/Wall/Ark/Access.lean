module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Birth
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Access
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Hull
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fresh
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Moves.Deep
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.ValTest
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hose
import OAI.NumberTheory.Langlands.AG.EtaleVClosed

/-! Access API from the ark. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open AlgebraicGeometry.Langlands
open _root_.CategoryTheory AG Space Set Sampling Shape

private lemma deeper {k : Type} [Field k] {X : Space k} (x : X.Pt) (n : ℕ)
    (h : ∀ y : X.Pt, IsMin y → (n : ℕ∞) ≤ dimCl y) :
    ∃ y ≤ x, (n : ℕ∞) ≤ dimCl y := by
  induction n with
  | zero => exact ⟨x,le_rfl,by simp⟩
  | succ n ih =>
    obtain ⟨y,yx,d⟩ := ih (fun z hz => le_trans (by exact_mod_cast Nat.le_succ _) (h z hz))
    by_cases m : IsMin y
    · exact ⟨y,yx,h y m⟩
    obtain ⟨z,zy⟩ := not_isMin_iff.mp m
    exact ⟨z,zy.le.trans yx,by
      rw [Nat.cast_succ]
      exact (add_le_add d le_rfl).trans (dimCl_add_one_le zy)⟩

variable {R : Roster} [ChartDimAPI R.k]
  {S : Shape R} {O : Layer S} [NeZero O.level] {Y : Special O}
  {A : R.Alg}

private lemma notch {H : Hold Y} (z : RootPt Y (baseAlg R.k)) (hz : Selected H z)
    (pure : ∀ y : H.s.space.Pt, IsMin y → HasDim y (S.overhead O.level + 1)) :
    ∃ v ∈ H.s.set, v ≤ point z.pt ⊥ ∧
      (Fintype.card (S.Wing O.level) : ℕ∞) < dimCl v := by
  have cs : Charted H.s.space := H.stage.red H.s.closed.isLocallyClosed
  have inc : ClosedImm H.s.inc := H.stage.red_closed H.s.closed
  obtain ⟨x,e⟩ : point z.pt ⊥ ∈ range (ptMap H.s.inc) := by rw [H.s.range]; exact hz.mem _
  obtain ⟨y,yx,d⟩ := deeper x (Fintype.card (S.Wing O.level) + 1) (by
    intro y hy
    have a := pure y hy
    rw [S.overhead_eq,← Nat.cast_add_one,HasDim,dimBound_natCast] at a
    exact le_of_eq (by exact_mod_cast a.symm))
  refine ⟨ptMap H.s.inc y,by rw [← H.s.range]; exact mem_range_self _,
    e ▸ ptMap_mono H.s.inc yx,?_⟩
  rw [cs.dimCl_immersion H.stage (ChartDimAPI.closed_immersion inc)]
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) d

variable [MeadowQP R.toGround] [WingIsolation R] [Clearance R.toGround] [RoomLaw R]

private lemma secure [OrbitLaw S]
    {H : Hold Y} (t : Tide H) [PerfectRing A R.p] (v : VClosed A)
    (x : RootPt Y A) (hx : Selected H x) (r : Spacious H.s x) :
    ArkExists H x := by
  have := v.domain
  rcases r with ⟨dim,pure⟩ | ⟨z,rfl,y,ys,e,n,g,d⟩
  · by_cases m : Moves x
    · exact t.moving v hx m dim
    obtain ⟨z,h⟩ := not_not.mp m
    have hz := selected_constant H _ hx _ h
    obtain ⟨y,ys,e,d⟩ := notch z hz pure
    exact t.born z hz ys e d h
  · refine t.born z (selected_constant H _ hx _ (.refl _)) ys
      (specializes_iff_mem_closure.mpr e) ?_ (.refl _)
    rw [S.overhead_eq] at g
    have d' := dimBound_mono (show ((Fintype.card (S.Wing O.level) + 1 : ℕ) : ℤ) ≤ n by omega)
    rw [← d,dimBound_natCast] at d'
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _)
      (show ((Fintype.card (S.Wing O.level)+1 : ℕ) : ℕ∞) ≤ dimCl y by exact_mod_cast d')

variable (allOrbit : ∀ S : Shape R, OrbitLaw S)
  (prism : Prism R.toGround)
  (dye : ∀ S : Shape R, Dye S) (sp : ∀ S : Shape R, Spreads S)

variable [∀ S : Shape R, LandAPI S]

include allOrbit prism dye sp

private lemma shared [IsDomain A] [PerfectRing A R.p]
    (ho : O.Valid) (hy : Charted Y.space) (s : Y.gd.Pixel)
    (c : CompactSupport s)
    (prop : PQPProper (s.inc ≫ Y.map))
    {D : Setting R} (r : Reading D O) (d : D.Stone)
    (v : VClosed A) (x : RootPt Y A) (event : d ∈ x.event r)
    (hx : ∀ P, point x.pt P ∈ s.set)
    (room : Spacious s x ∨ S.Altitude O.level ∧ Tracing x)
    (bank : (Z : Space R.k) → (Z ⟶ Y.space) → Prop)
    (cover : ∀ y ∈ s.set, ∃ Z f, bank Z f ∧ PQPChart f ∧ y ∈ Set.range (ptMap f)) :
    ∃ (K : CFF.FunctionField R.k) (T : Finset K.Places) (b : BG Y K T),
      T.Nonempty ∧ point b.gen.pt ⊥ ∈ s.set ∧ d ∈ b.event r ∧ Moving b ∧
      (∃ w, w ∉ T ∧ ∃ (p : K.Loc w ⟶ A),
        (S.Altitude O.level → Tracing x → Function.Injective p) ∧ Rel x ((b.sat w).map p)) ∧
      (∃ Z f, bank Z f ∧ b.main.pt ∈ Set.range f.app) := by
  have := allOrbit S
  have layer : Charted O.sp := ho.habit.chart_sp
  have cs : Charted s.space := hy.red s.closed.isLocallyClosed
  let H : Hold Y := ⟨s,D,r,d,ho,hy,layer,prop.separated,valTest cs layer prop (by
    intro B vb y
    obtain ⟨_,m,pq,b,e⟩ := hose_chart layer vb y
    exact ⟨_,m,pq.domain,b,e⟩)⟩
  have t : Tide H := {
    prism := prism
    dye := dye S
    compact := c
    weld := fun v i loc x y h k =>
      Subtype.ext (ho.hose v i loc
        (Prod.ext (x.prop.trans y.prop.symm) h) (congrArg Subtype.val k))
    cover := fun v p => by
      obtain ⟨_,m,pq,b,e⟩ := hose_chart hy v p
      exact ⟨_,m,pq,b,e⟩
  }
  have can : CanLand H bank := by
    intro B _ vb y h
    have := vb.isLocal
    obtain ⟨Z,m,b,pq,z,e⟩ := cover _ (h.mem (IsLocalRing.closedPoint _))
    obtain ⟨u,a,-⟩ := pq.etale.lift_vClosed vb y.pt z e
    exact ⟨Z,m,b,pq.domain,u,a⟩
  have sel : Selected H x := ⟨event,hx⟩
  have ex : ArkExists H x :=
    room.elim (secure t v x sel) (fun a => (t.along v sel a.1 a.2).2)
  obtain ⟨L,T,b,ne,h,ev,m,⟨w,hw,p,e⟩,bank⟩ :=
    voyage H (sp S) can ex
  exact ⟨L,T,b,ne,h.mem _,ev,m,⟨w,hw,p,fun a z => (t.along v sel a z).1.deep e,e⟩,bank⟩

theorem access [CourtyardAPI R.k] : AccessAPI R where
  compact {S O _ Y} _ hy s small := by
    have := allOrbit S
    have fl : Charted (S.atlas O.level) := (S.atlas_pqp _).charted
    obtain ⟨q,d,m⟩ := pixels hy fl
      (((LandAPI.fresh (S.atlasAct O.level)).toAiry.arr fl).2)
      (cart Y.equivariant_base) s small
    intro A _ v p hp z e
    refine OrbitLaw.through_plus (X := q.space) (fl.red q.closed.isLocallyClosed) d (fl.red_closed q.closed)
      (by rw [q.range]; exact q.stable) v z ?_
    change _ = Y.base.app p at e
    intro P
    rw [q.range,e,← ptMap_point]
    exact m (hp P)
  access {S O _ Y} ho hy s c prop {D} r d {A} _ v x event hx room bank cover := by
    have := v.domain
    obtain ⟨L,T,b,ne,g,ev,m,⟨w,hw,p,-,e⟩,b'⟩ :=
      shared allOrbit prism dye sp ho hy s c prop r d v x event hx (.inl room) bank cover
    exact ⟨L,T,b,ne,g,ev,m,⟨w,hw,p,e⟩,b'⟩

theorem third : ThirdAccessAPI R where
  access {S O _ Y} ho hy s c high prop {D} r d {A} _ _ v x event hx room bank cover := by
    obtain ⟨L,T,b,ne,g,ev,m,⟨w,hw,p,u,e⟩,b'⟩ :=
      shared allOrbit prism dye sp ho hy s c prop r d v x event hx (.inr ⟨high,room⟩) bank cover
    exact ⟨L,T,b,ne,g,ev,m,⟨w,hw,p,u high room,e⟩,b'⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
