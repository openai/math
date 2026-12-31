module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Film.FilmPass
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Octet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Crosswind

/-!
One slot in a window.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

open _root_.OAI.NumberTheory.Langlands.Witt Profile

abbrev PaneIdx (i : R.I) := R.Blocks (S.profile i).word

def paneInk (i : R.I) (b : S.PaneIdx i) : S.Rung :=
  toRung ⟨i,.inl b.1,b.2⟩

lemma paneInk_inj (i : R.I) : Function.Injective (S.paneInk i) := by
  rintro ⟨j,a⟩ ⟨k,b⟩ e
  have := bijective_toRung.1 e
  cases this
  rfl

def paneBook (i : R.I) : R.Schedule (S.profile i).word Empty (S.PaneIdx i) where
  front := Empty.elim
  leg := Sigma.mk
  full := by
    convert (Equiv.emptySum Empty (S.PaneIdx i)).bijective using 1
    funext z; cases z with
    | inl x => exact x.elim
    | inr => rfl

namespace Window
variable {S} (x : S.FullMat (baseAlg R.k)) (i : R.I)

abbrev total (x : S.FullMat (baseAlg R.k)) (z : R.meadow S.Rung A) :=
  launch x A * rise z

open Classical in
def spread (i : R.I) (S : Shape R) : R.meadow (S.PaneIdx i) ⟶ R.meadow S.Rung where
  app z b := if h : b ∈ Set.range (S.paneInk i) then z h.choose else 0
  naturality φ z := by
    funext b
    change _ = core.map R.p φ (if h : b ∈ Set.range (S.paneInk i) then z h.choose else 0)
    split
    · rfl
    · exact (map_zero (core.map _ φ).hom).symm

open Classical in
lemma spread_pane (z : R.meadow (S.PaneIdx i) A) (b) :
    (spread i S).app z (S.paneInk i b) = z b := by
  change (if h : S.paneInk i b ∈ Set.range (S.paneInk i) then z h.choose else 0) = _
  split
  · rename_i h; rw [S.paneInk_inj i h.choose_spec]
  · rename_i h; exact (h ⟨_,rfl⟩).elim

abbrev paint (y : S.FullMat A) (i : R.I) :=
  VertexData.map (WittVector.map (core.proj R.p A).hom.toRingHom) (y i)

lemma before (z : R.meadow S.Rung A) (j) :
    (paint (total x z) i).before (.inl j) =
      (paint (launch x A) i).before (.inl j) *
        ((S.profile i).word.get j).upper fun r => WittVector.teichmuller _
          (core.proj _ _ (z (S.paneInk i ⟨j,r⟩))) := by
  change Gauge.map _ (_ * Step.upper _ _) = _
  rw [map_mul, Step.map_upper]
  congr 2
  exact funext fun _ => WittVector.map_teichmuller ..

lemma walker (z z' : R.meadow S.Rung A) (j)
    (h : ∀ k : (S.profile i).Leg, k.val < j.val → ∀ b,
      z (S.paneInk i ⟨k,b⟩) = z' (S.paneInk i ⟨k,b⟩)) :
    (paint (total x z) i).walker j = (paint (total x z') i).walker j := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    rw [VertexData.walker_succ, VertexData.walker_succ, ih, before, before]
    · simp only [h j (by simp)]
    · exact fun k hk => h k (Nat.lt_succ_of_lt hk)

variable {B : R.Alg}

lemma map_total (φ : A ⟶ B) (z : R.meadow S.Rung A) :
    Matrices.map (wmap φ) (total x z) = total x ((R.meadow _).map φ z) := by
  erw [total,map_mul,map_launch,wmap,map_rise]; rfl

lemma map_paint (φ : A ⟶ B) (y : S.FullMat A) :
    VertexData.map (WittVector.map φ.hom.toRingHom) (paint y i) =
      paint (Matrices.map (wmap φ) y) i := by
  change Matrices.map (WittVector.map φ.hom.toRingHom)
      (Matrices.map (WittVector.map (core.proj _ _).hom.toRingHom) y) i =
    Matrices.map (WittVector.map (core.proj _ _).hom.toRingHom) (Matrices.map (wmap φ) y) i
  rw [← Matrices.map_comp,← Matrices.map_comp,wmap]
  apply congrArg (fun f => Matrices.map f y i)
  ext y j
  exact congrArg (fun f : core R.p A ⟶ B => f (y.coeff j)) (core.map_proj _ φ).symm

def city (m : ℕ∞) : R.meadow S.Rung ⟶ S.citySlot m i where
  app {A} z := (S.citySlot m i).map (core.proj ..)
    ⟨(((total x z) i).reach _ _, ()),rfl⟩
  naturality {A B} φ z := by
    erw [← Space.map_comp, ← core.map_proj, Space.map_comp]
    congr 1
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    change _ = (uAtlas ..).map _ (VertexData.reach ..)
    rw [VertexData.map_reach,← map_total]; rfl

lemma city_app (m : ℕ∞) [PerfectRing A R.p] (z : R.meadow S.Rung A) :
    ((city x i m).app z).1.1 = (paint (total x z) i).reach R.σ m :=
  VertexData.map_reach _ _ ((total x z) i) _

variable (m : ℕ∞)

abbrev page : R.meadow (S.PaneIdx i) ⟶ S.plainSlot i :=
  spread i S ≫ city x i m ≫ S.leaveSlot m i

abbrev path := page x i m ≫ pb.fst .. ≫ pb.fst ..

lemma path_v [PerfectRing A R.p] (z : R.meadow (S.PaneIdx i) A) (j : (S.profile i).Vertex) :
    ((path x i m).app z).v j =
      (Lats.ofFrame ((paint (total x ((spread i S).app z)) i).walker j)).pt := by
  change (((city x i m).app _).1.1.path).v _ = _
  rw [city_app]
  exact (Chain.pt_v ..).trans (congrArg Lats.pt (VertexData.steps_v _ j))

def film : R.Film (S.paneBook i) (path x i m) where
  g {A} _ z j :=
    (paint (total x ((spread i S).app z)) i).walker j.castSucc *
      Gauge.map (algebraMap _ _) ((paint (launch x A) i).before (.inl j))
  natural {A B} _ _ φ z j := by
    rw [map_mul,VertexData.map_walker,map_paint,map_total,Hom.naturality,← map_launch x φ,
      ← map_paint,VertexData.before_map, ← Gauge.map_comp_apply,← Gauge.map_comp_apply]
    rw [show (Ghost.map φ.hom.toRingHom).comp (algebraMap _ (Ghost R.p A)) =
      (algebraMap (WittVector R.p B) _).comp (WittVector.map φ.hom.toRingHom) from
      RingHom.ext (Ghost.map_witt _)]
  earlier z z' j _ h := by
    rw [walker x i ((spread i S).app z) ((spread i S).app z')]
    intro k hk b
    rw [spread_pane,spread_pane]
    exact h k hk b
  src z j := by
    refine (path_v x i m z j.castSucc).trans (congrArg Lats.pt ?_)
    exact (Lats.ofFrame_eq_iff ..).mpr ⟨_,rfl⟩
  tgt z j := by
    refine (path_v x i m z j.succ).trans ?_
    rw [VertexData.walker_succ,before,map_mul]
    simp only [spread_pane]
    rw [← mul_assoc]
    rfl

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [FlatBasic R.k] [R.Basis]
variable [ChainOrientation R.p R.k R.n R.E] [ChainOrientationLaws R.p R.k R.n R.E]
    [PanelSliceLaw R.p R.k R.n R.E]

lemma page_canvas :
    Canvas (S.plainOrient i) (R.meadowOp _) (page x i m) := by
  have r := (pb.isPullback (chain.src R.p R.k (S.profile i).word)
    (latSpace.F _ _ _ 1 R.σ))
  have t := (pb.isPullback (pb.snd (chain.src R.p R.k (S.profile i).word)
    (latSpace.F _ _ _ 1 R.σ)) (latSpace.stdHom ..))
  unfold plainOrient
  erw [Op.base_base]
  exact (film x i m).base (t.paste_horiz r) _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Window
