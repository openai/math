module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Stem
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Virtually
public import OAI.NumberTheory.Langlands.AG.GD.FrameScene.Troupe
public import OAI.NumberTheory.Langlands.LatticeModifications.JetSpace
import OAI.NumberTheory.Langlands.AG.Charted.PerfectPresentation

/-!
# Simultaneous reductions of structure group at all knots

Integration step of the moving-frame argument. Given a coset field of
possible dressings for each lead (with invariance, controlled structure
group and perfect-flat-local existence), impose all conditions to obtain
a Scene, virtually p, admitting extraction.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {l : ℕ}

def Stem.trunk (t : Stem S) (l : ℕ) :=
  (jet R.p R.k t.n t.E l).onCore R.p

def grove (S : Shape R) (l : ℕ) :=
  Space.pi fun i : Knots S => (knot i).trunk l

variable {X : Space R.k} {G : GD X} {f : X ⟶ S.atlas l} {t : Stem S}

instance {A : R.Alg} : Group (t.trunk l A) :=
  inferInstanceAs (Group (Gauge t.n t.E (R.Jet l A)))

instance {A : R.Alg} : Group (grove S l A) :=
  inferInstanceAs (Group (∀ i : Knots S, (knot i).trunk l A))

def Stem.wire {A : R.Alg} (t : Stem S) (e : t.E) :
    t.trunk l A →* Matrix (Fin t.n) (Fin t.n) (R.Jet l A) where
  toFun g := (g e).val
  map_one' := rfl
  map_mul' _ _ := rfl

structure Ticket (hl : 0 < (l:ℕ∞)) (F : G.Map (S.gd l) f) (t : Stem S) where
  roof : Set (t.trunk l).Pt
  closed : IsClosed roof
  good : Set (X ×ₛ t.trunk l).Pt
  cover {A : R.Alg} [PerfectRing A R.p] (x : X A) :
    ∃ c : FlatCover A, ∀ i, PerfectRing (c.B i) R.p ∧
      ∃ g, ∀ p, point (X.map (c.f i) x,g) p ∈ good
  coset {K : Type} [Field K] [Algebra R.k K] [IsAlgClosed K]
    (x : X (CommAlgCat.of R.k K)) (g h : t.trunk l (CommAlgCat.of R.k K))
    (hg : point (x,g) ⊥ ∈ good) :
    point (x, g*h) ⊥ ∈ good ↔ point h ⊥ ∈ roof
  move {K : Type} [Field K] [Algebra R.k K] [IsAlgClosed K]
    (a : G.arr (CommAlgCat.of R.k K)) (g : t.trunk l (CommAlgCat.of R.k K))
    (hg : point (G.src.app a,g) ⊥ ∈ good) :
    point (G.tgt.app a,
      (show t.trunk l _ from t.lead.act (F.arr.app a).actor) * g) ⊥ ∈ good
  tame {Γ : Type} [Group Γ] (proj : Γ →* t.trunk l (baseAlg R.k))
    (hp : ∀ g, point (proj g) ⊥ ∈ roof)
    (e : t.E) (r : Fin t.n) :
    ∃ b : Band _ _ ((R.digit₀ hl (baseAlg R.k)).mapMatrix.toMonoidHom.comp
      ((t.wire e).comp proj)), b.lo ≤ r ∧ (r:ℕ) < b.hi

namespace Ticket

variable {hl : 0 < (l:ℕ∞)} {F : G.Map (S.gd l) f}
  (ts : ∀ i : Knots S, Ticket hl F (knot i))

def first (i : Knots S) : grove S l ⟶ (knot i).trunk l := Space.pi.π _ i

def both (i : Knots S) :
    X ×ₛ grove S l ⟶ X ×ₛ (knot i).trunk l :=
  prod.lift prod.fst (prod.snd ≫ first i)

def scene : G.FrameScene (grove S l) where
  roof := ⋂ i, ptMap (first i) ⁻¹' (ts i).roof
  good := ⋂ i, ptMap (both i) ⁻¹' (ts i).good
  change :=
    { app := fun a i => (knot i).lead.act (F.arr.app a).actor
      naturality := by
        intro A B φ a
        funext i
        rw [F.arr.naturality]
        exact ((knot i).lead.map φ (F.arr.app a).actor).symm }

lemma roof_at {A} (g : grove S l A) (p) :
    point g p ∈ (scene ts).roof ↔ ∀ i, point (g i) p ∈ (ts i).roof := by
  simp only [scene, Set.mem_iInter, Set.mem_preimage, ptMap_point]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma good_at {A} (x : X A) (g : grove S l A) (p) :
    point (x,g) p ∈ (scene ts).good ↔
    ∀ i, point (x,g i) p ∈ (ts i).good := by
  simp only [scene, Set.mem_iInter, Set.mem_preimage, ptMap_point]
  rfl

lemma all (s : Finset (Knots S)) {A : R.Alg} [PerfectRing A R.p] (x : X A) :
    ∃ c : FlatCover A, ∀ j, PerfectRing (c.B j) R.p ∧
      ∀ i ∈ s, ∃ g, ∀ p, point (X.map (c.f j) x,g) p ∈ (ts i).good := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
      exact ⟨⟨Unit, fun _ => A, fun _ => 𝟙 _, fun _ => RingHom.Flat.id _,
         fun p => ⟨(),p,rfl⟩⟩, fun _ => ⟨inferInstanceAs (PerfectRing A R.p), by simp⟩⟩
  | @insert i s _ ih =>
    obtain ⟨c,hc⟩ := (ts i).cover x
    choose d hd using fun j =>
      letI := (hc j).1
      ih (X.map (c.f j) x)
    refine ⟨c.bind d, ?_⟩
    rintro ⟨j,m⟩
    refine ⟨(hd j m).1, fun v hv => ?_⟩
    change ∃ g, ∀ p, point (X.map (c.f j ≫ (d j).f m) x,g) p ∈ (ts v).good
    rw [X.map_comp]
    rcases Finset.mem_insert.mp hv with rfl|hv
    · obtain ⟨g,hg⟩ := (hc j).2
      refine ⟨((knot v).trunk l).map ((d j).f m) g, fun p => ?_⟩
      exact (point_map (X:=X ×ₛ _) ((d j).f m) (X.map (c.f j) x,g) p).symm ▸ hg _
    · exact (hd j m).2 v hv

lemma perfect {A : R.Alg} [PerfectRing A R.p] (x : X A) :
    FLocal A fun φ => ∃ y, (scene ts).foot.app y = X.map φ x := by
  obtain ⟨c,hc⟩ := all ts Finset.univ x
  refine ⟨c, fun j B φ => ?_⟩
  have := (hc j).1
  have : IsReduced (c.B j) := presentation_reduced_ring _ R.p
  choose g hg using fun i => (hc j).2 i (Finset.mem_univ i)
  refine ⟨(scene ts).stage.map φ ⟨(X.map (c.f j) x, g), ?_⟩, ?_⟩
  · exact (mem_red_iff _).mpr (fun p => (good_at ..).mpr fun i => hg i p)
  · erw [(scene ts).foot.naturality, X.map_comp]
    rfl

variable [ChartedAPI R.k]

lemma surj (hx : Charted X) : FpqcSurj (scene ts).foot := by
  obtain ⟨p,hp,hz,I,B,a,hb,ha,-⟩ := hx.perfectPresentation
  have pe : p = R.p := CharP.eq R.k (ZeroCast.charP ..) inferInstance
  subst p
  intro A x
  refine (ha x).bind ?_
  rintro C φ ⟨i,ψ,h⟩
  let := hb i
  refine ((perfect ts ((a i).app (𝟙 _))).base ψ).mono ?_
  rintro D η ⟨y,hy⟩
  refine ⟨y, ?_⟩
  erw [hy, X.map_comp, ← (a i).naturality, show (Spec _).map ψ (𝟙 _) = ψ from Category.id_comp ψ,
      h,X.map_comp]

lemma valid (hc : Charted (grove S l)) (ha : IsAffine (grove S l))
    (hb : G.TileBase) : (scene ts).Valid where
  base := hb
  chart := hc
  affine := ha
  mul_map φ x y := by
    funext i
    exact map_mul (Gauge.map (R.jetMap l φ)) (x i) (y i)
  change_id x := by
    funext i
    change (knot i).lead.act (F.arr.app _).actor = _
    rw [F.map_id]
    exact map_one _
  change_comp a b h := by
    funext i
    change (knot i).lead.act (F.arr.app (G.comp a b h)).actor = _
    rw [F.comp]
    exact map_mul _ _ _
  closed := isClosed_iInter fun i => (ts i).closed.preimage (continuous_ptMap _)
  cover := surj ts hb.obj
  coset x g h hg := by
    rw [good_at] at hg
    rw [good_at, roof_at]
    exact forall_congr' fun i => (ts i).coset _ _ _ (hg i)
  move a g hg := by
    rw [good_at] at *
    exact fun i => (ts i).move _ _ (hg i)

variable {ts}

omit [ChartedAPI R.k] in
lemma torsion (h : (scene ts).Valid) (w) :
    GD.VirtuallyP R.p (h.troupe w) := by
  let proj (i : Knots S) : h.troupe w →* (knot i).trunk l (baseAlg R.k) :=
    { toFun := fun g => g.val i
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine virtually (fun u : Σ i : Knots S, (knot i).E => (knot u.1).n)
    hl (fun u => ((knot u.1).wire u.2).comp (proj u.1)) ?_ ?_
  · intro g hg
    apply Subtype.ext
    funext i e
    exact Units.ext (hg ⟨i,e⟩)
  · intro u
    exact (ts u.1).tame (proj u.1)
      (fun g => (roof_at ts g.val _).mp g.property _) u.2

def dress (h : (scene ts).Valid) (i : Knots S) :
    Dress (h.action.map.trans F) (knot i).lead where
  frame y := ((scene ts).dress ≫ first i).app y
  map φ y := (((scene ts).dress ≫ first i).naturality φ y).symm
  act _ := rfl

variable (ts)

include ts in
lemma rich [GD.ExtractionAPI R.k] (hc : Charted (grove S l))
    (ha : IsAffine (grove S l)) (hb : G.TileBase) (hF : F.Cart)
    (x : X.Pt) : G.Rich :=
  let h := valid ts hc ha hb
  h.rich x R.p
    (Dress.extracts hl (h.action.cart.trans hF)
      (fun i v => dress h (.inl ⟨i,v⟩)) (fun i j => dress h (.inr ⟨i,j⟩)))
    (torsion h)

end Ticket
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor
