module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Afloat
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Rel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sound
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Prism
import OAI.NumberTheory.Langlands.AG.ChartedClosedPts
import OAI.NumberTheory.Langlands.AG.StalkResidue

/-! Consequences of being afloat on a small pixel or a thin reef. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open _root_.CategoryTheory AG Space Set Shape

/-- The only ambiguity in marking fixed full data. -/
def Dye {R : Roster} (S : Shape R) : Prop :=
  ∀ (K : Type) [Field K] [Algebra R.k K] [IsAlgClosed K]
    (a b : Badge S (CommAlgCat.of R.k K)), a.data = b.data → ∃ j : R.JAll, j • a = b

/-- Bound transferred from any small dimensional source of a set. -/
lemma image_bound {k : Type} [Field k] [ChartDimAPI k] {X W : Space k}
    (hx : Charted X) (hw : Charted W)
    (f : W ⟶ X) {m : ℕ} (h : DimLE W m) (x : X.Pt) (a : x ∈ range (ptMap f)) :
    dimCl x ≤ m := by
  obtain ⟨y,rfl⟩ := a
  refine (hw.dimCl_map_le hx _ _).trans ?_
  apply WithBot.coe_le_coe.mp
  simpa using (dimCl_le_dim y).trans h

private lemma zeroFoot {G : Ground} {ι : Type} {A : G.Alg} (q : PrimeSpectrum A) :
    bpt (G.meadowZero ι) =
      point (X := G.meadow ι) (A := A) (fun _ => 0) q := by
  erw [bpt,← terminal_pt (point (X := pt G.k) () q),ptMap_point]; rfl

private lemma rational {k K : Type} [Field k] [Field K] [Algebra k K]
    {X : Space k} [IsScheme X] (x : X (baseAlg k)) (z : X (CommAlgCat.of k K))
    (e : point z ⊥ = point x ⊥) : z = X.map (fromBase _) x := by
  obtain ⟨a,ha⟩ := residue_lift (point x ⊥) x (fun p => by rw [Subsingleton.elim p ⊥])
  obtain ⟨b,hb⟩ := residue_lift (point x ⊥) z (fun p => by rwa [Subsingleton.elim p ⊥])
  have t : a ≫ fromBase _ = b := by
    ext u : 2
    have : algebraMap k (residue (point x ⊥)) (a u) = u :=
      a.hom.injective (a.hom.commutes _)
    exact (b.hom.commutes (a u)).symm.trans (congrArg b this)
  exact hb.symm.trans ((congrArg (fun g => X.map g _) t.symm).trans
    ((X.map_comp ..).trans (congrArg _ ha)))

variable {R : Roster} {S : Shape R} {l : ℕ} [NeZero l]
  {O : Layer S} {Y : Special O}
  {C : S.FullMat (baseAlg R.k)}

/-- A stable thin closed subspace of the atlas. -/
structure Reef (S : Shape R) (l : ℕ) where
  X : Space R.k
  inc : X ⟶ S.atlas l
  closed : ClosedImm inc
  stable : (S.gd l).Stable (range (ptMap inc))
  chart : Charted X
  dim : DimLE X (S.overhead l)

def Reef.On (q : Reef S l) {A : R.Alg} [IsDomain A] (b : Badge S A) : Prop :=
  point (b.low l) ⊥ ∈ range (ptMap q.inc)

omit [NeZero l] in
lemma Reef.rel {A : R.Alg} [IsDomain A] {x y : RootPt Y A} (q : Reef S l)
    (h : Rel x y) (hx : q.On x.badge) : q.On y.badge := by
  obtain ⟨a,h,rfl⟩ := h
  unfold Reef.On
  rw [RootPt.act,Badge.low_act]
  let z : (S.gd l).arr A := ⟨x.badge.low l,Actor.lower le_top a,h.lower _⟩
  have t := q.stable (point z ⊥)
  rw [ptMap_point,ptMap_point] at t
  exact t.mp hx

variable {K : Type} [Field K] [Algebra R.k K]
local notation "F" => CommAlgCat.of R.k K

lemma atlas_inj {A B : R.Alg} [PerfectRing A R.p] (φ : A ⟶ B) (hφ : Function.Injective φ) :
    Function.Injective ((S.atlas l).map φ) := by
  intro x y e
  apply (Space.mono_iff_injective (S.reed l)).mp reed_open.2.mono _
  exact meadow_inj φ hφ (by rw [← (S.reed l).naturality,e,(S.reed l).naturality])

lemma Rel.constant_badge [IsAlgClosed K] [CharP K R.p] {x : RootPt Y F}
    {z : RootPt Y (baseAlg R.k)} (hz : Rel x (z.map (fromBase F))) (b : Badge S (baseAlg R.k))
    (hb : b.map (fromBase F) = x.badge) :
    ∃ z' : RootPt Y (baseAlg R.k), x = z'.map (fromBase F) := by
  obtain ⟨y,hy,ey⟩ := setBadge z b (str_desc (fromBase F).hom.injective (by
    rw [hb]; exact hz.symm.str_eq))
  exact ⟨y,(hz.trans (hy.map _)).eq ((congrArg (·.map (fromBase F)) ey).trans hb).symm⟩

variable [ChartDimAPI R.k] [WingIsolation R] [RoomLaw R] [MeadowQP R.toGround]

lemma Afloat.limit {A : R.Alg} [IsDomain A] {b : Badge S A} (h : Afloat C b)
    {n : ℕ∞} {X : Space R.k} (hx : Charted X)
    {q : X ⟶ S.inputs} {Q : Reframe n q} {u : X ⟶ S.atlas l} (e : Q.Equivariant (S.atlasAct l) u)
    {s : Set X.Pt} (hs : Q.gd.Stable s) {d : ℕ∞}
    (hd : ∀ x ∈ s, dimCl x ≤ (Fintype.card (S.Wing l) : ℕ∞) + d)
    (x : X.Pt) (xs : x ∈ s) (xu : ptMap u x = point (b.low l) ⊥) : dimCl x ≤ d := by
  obtain rfl : q = S.zeroInput X := hom_ext fun _ x => (e.inputs x).symm
  obtain ⟨_,hu,iu,r⟩ := wing_room (Shape.jet l C)
  erw [bpt_comp,zeroFoot (A := baseAlg R.k) ⊥,ptMap_point,start] at iu
  obtain ⟨a,m,t⟩ := r hx Q e x (xu.symm ▸ (h.lands l).mem_open hu iu) (by
    rw [xu,ptMap_point,h.zero,zeroFoot (A := A) ⊥])
  exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp
    (t.trans ((hd _ ((hs a).mp (m.symm ▸ xs))).trans (add_comm ..).le))

omit [WingIsolation R] [RoomLaw R] in
lemma Reef.aground [OrbitLaw S] [IsAlgClosed K] {b : Badge S F}
    (q : Reef S l) (dye : Dye S) (on : q.On b)
    (σ : S.atlas l ⟶ S.atlas ⊤) (pad : σ.app (b.low l) = b.data)
    (zero : dimCl (point (b.low l) ⊥) ≤ 0) :
    ∃ b₀ : Badge S (baseAlg R.k), b₀.map (fromBase F) = b := by
  have pq : PerfectQP (S.atlas l) := flightPQP
  have atlas := pq.charted
  have := atlas.t0
  have := pq.qcSepScheme
  have m := dimCl_eq_zero.mp (le_antisymm zero bot_le)
  obtain ⟨a,ha⟩ := atlas.exists_ratPt isClosed_closure.isLocallyClosed
    (singleton_nonempty (point (b.low l) ⊥)).closure
  have hle : point (b.low l) ⊥ ≤ point a ⊥ := specializes_iff_mem_closure.mpr ha
  have eq := le_antisymm hle (m hle)
  have low := rational _ _ eq
  obtain ⟨x,ex⟩ := q.chart.exists_ratPt_lift atlas (y := a) (f := q.inc)
    (by unfold ratPt; rw [← eq]; exact on)
  rw [low, σ.naturality] at pad
  obtain ⟨c,hc⟩ := OrbitLaw.through q.chart q.dim q.closed q.stable x (σ.app a) (by
    apply atlas_inj (fromBase F) (fromBase F).hom.injective
    rw [← (S.forget _).naturality,pad,ex,← low]
    rfl)
  obtain ⟨j,hj⟩ := dye K (c.map (fromBase F)) b (by
    change (S.atlas ⊤).map _ c.data = _
    exact hc ▸ pad)
  exact ⟨j • c,by rw [Badge.map_smul,hj]⟩

lemma Afloat.aground [OrbitLaw S] [IsAlgClosed K] {b : Badge S F}
    (h : Afloat C b) (dye : Dye S) (q : Reef S l) (on : q.On b) :
    ∃ b₀ : Badge S (baseAlg R.k), b₀.map (fromBase F) = b := by
  have pq : PerfectQP (S.atlas l) := flightPQP
  have atlas := pq.charted
  have z := image_bound atlas q.chart q.inc (by rw [← S.overhead_eq l]; exact q.dim)
  have zero := h.limit atlas (S.atlasAct l).equivariant_id q.stable (d := 0)
    (by rw [add_zero]; exact z) _ on (by rw [ptMap_id])
  exact q.aground dye on _ (h.full l) zero

lemma Afloat.rigid [OrbitLaw S] [IsAlgClosed K] [CharP K R.p]
    {x : RootPt Y F} (h : Afloat C x.badge) (dye : Dye S)
    (z : RootPt Y (baseAlg R.k)) (hz : Rel x (z.map (fromBase F))) :
    ∃ z' : RootPt Y (baseAlg R.k), x = z'.map (fromBase F) := by
  obtain ⟨n,s⟩ := OrbitLaw.eventual z.badge
  obtain ⟨X,i,c,d,cl,st,w,e⟩ := s (n+1) (Nat.le_succ n)
  let q : Reef S (n+1) := ⟨X,i,cl,st,c,d⟩
  obtain ⟨b,hb⟩ := h.aground dye q (q.rel hz.symm (by
    refine ⟨point w ⊥, ?_⟩
    change ptMap i _ = point ((z.badge.map _).low _) _
    rw [ptMap_point,e,Badge.low_map,point_map,Subsingleton.elim (primeMap _ ⊥) ⊥]))
  exact hz.constant_badge b hb

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
