module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Nest
public import OAI.NumberTheory.Langlands.LatticeModifications.Finish
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tidy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Glide
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
import OAI.NumberTheory.Langlands.AG.PerfectionScheme

/-!
# Cartesian charts on bridge; the still-slide square
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ} {A : R.Alg}

variable {S}
lemma Fits.depth (h : S.Fits m l) : m ≤ l := by exact_mod_cast h.le

variable [NeZero m] [NeZero l] [S.Tidy]

/-- Criterion: alignment predicate detects the trim constraint. This suffices
on perfect tests if all four spaces are Zariski and perfect-local. -/
lemma bridge_square (h : S.Fits m l) {Y : Space R.k}
    [PerfectLocal R.p Y] [Zariski Y] (c : Y ⟶ S.trim m)
    (a : Y ×ₛ S.crow h.depth ⟶ S.atlas l)
    (ha : ∀ (A : R.Alg) [PerfectRing A R.p] (z : Y A),
      ∃ x : S.FullMat A, ∃ d : R.knob m A, ∃ g : Pilot R A,
        (∀ w, a.app (z,w) = jet l (backwind g x ((S.perch h.depth).app (d,w)))) ∧
        (∀ y, (S.bridge h).app (jet l y) = c.app z ↔ Aligned m y x g (tune d))) :
    IsPullback a (prod.fst ..) (S.bridge h) c := by
  have hc : a ≫ S.bridge h = prod.fst .. ≫ c := by
    apply PerfectLocal.hom_ext R.p
    rintro A _ ⟨z,w⟩
    obtain ⟨x,d,g,e,hc⟩ := ha _ z
    erw [comp_app,e]
    exact (hc _).mpr ((touch_iff ..).mp (S.touch_perch ..)).aligned
  let i := pb.lift _ _ hc
  have hi : PerfectEquiv R.p i := by
    intro A _
    constructor
    · rintro ⟨z,w⟩ ⟨z',w'⟩ he
      have : z = z' := congrArg (fun a => a.1.2) he
      subst z'
      have k : a.app (z,w) = a.app (z,w') := congrArg (fun a => a.1.1) he
      obtain ⟨x,d,g,e,_⟩ := ha _ z
      rw [e,e] at k
      have kw := congrArg (S.liftCrow h.depth).app (backwind_inj k)
      rw [liftCrow_perch,liftCrow_perch] at kw
      rw [kw]
    · rintro ⟨⟨y,z⟩,k⟩
      obtain ⟨y,rfl⟩ := jet_surj h.right_pos y
      obtain ⟨x,d,g,e,t⟩ := ha _ z
      obtain ⟨v,hv,ev⟩ := ((t y).mp k).backwind h.spare
      obtain rfl := (touch_iff h.depth v d).mpr hv
      exact ⟨(z,(S.liftCrow h.depth).app v),Subtype.ext (Prod.ext
        ((e _).trans (by rw [perch_liftCrow]; exact ev)) rfl)⟩
  have := hi.isIso
  change IsPullback (i ≫ pb.fst ..) (i ≫ pb.snd ..) _ _
  exact (pb.isPullback ..).of_iso (asIso i).symm (.refl _) (.refl _) (.refl _)
    (by simp) (by simp) (by simp) (by simp)


omit [NeZero m] [S.Tidy] in
lemma aligned_tune (x y : S.FullMat A) (d : R.knob m A) :
    Aligned m y x 1 (tune d) ↔ S.track m y = S.track m (finish x (tune d)) := by
  rw [← aligned_one]
  constructor
  · intro e
    exact {
      path := fun i => by rw [e.path]; rw [finish]; simp [Profile.VertexData.finish_steps]
      clutch := fun i => by
        rw [e.clutch]; simp [finish,Profile.VertexData.finish_finisher]
      lamp := fun j => by rw [e.lamp,lamp_finish] }
  · intro e
    exact {
      path := fun i => by rw [e.path]; simp [finish,Profile.VertexData.finish_steps]
      clutch := fun i => by
        rw [e.clutch]; simp [finish,Profile.VertexData.finish_finisher]
      lamp := fun j => by rw [e.lamp,lamp_finish] }

abbrev balcony (S : Shape R) (m : ℕ) := R.meadow S.Rung ×ₛ R.knob m

variable (x : S.FullMat (baseAlg R.k))

def foyer (z : S.balcony m A) : S.FullMat A :=
  finish (launch x A * rise z.1) (tune z.2)

omit [S.Tidy] [NeZero m] in
lemma map_foyer {B : R.Alg} (f : A ⟶ B) (z : S.balcony m A) :
    Matrices.map (wmap f) (foyer x z) = foyer x ((S.balcony m).map f z) := by
  erw [foyer,wmap,map_finish,map_mul,map_rise,← wmap,map_launch,foyer]
  exact congrArg _ (map_tune f z.2).symm

/-- Trim chart. -/
def overlook (m : ℕ) : S.balcony m ⟶ S.trim m where
  app z := (S.trim m).map (core.proj ..) (S.track m (foyer x z))
  naturality f z := by
    rw [← map_foyer,wmap,← map_track,← map_comp,← map_comp,core.map_proj]

def annex (g : m ≤ l) : S.balcony m ×ₛ S.crow g ⟶ S.Platform l :=
  prod.lift (prod.fst ≫ prod.fst)
    (prod.lift (prod.fst ≫ prod.snd) prod.snd ≫ S.perch g)

instance (g : m ≤ l) : IsIso (annex (S:=S) g) :=
  ⟨prod.lift (prod.map (𝟙 _) (S.touch g)) (prod.snd ≫ S.liftCrow g),
    Space.hom_ext (fun _ _ => Prod.ext (Prod.ext rfl (S.touch_perch ..)) (S.liftCrow_perch ..)),
    Space.hom_ext (fun _ _ => Prod.ext rfl (S.perch_liftCrow ..))⟩

lemma overlook_square (h : S.Fits m l) :
    IsPullback (annex h.depth ≫ glide l 0 x l)
      prod.fst (S.bridge h) (overlook x m) :=
  bridge_square h _ _ fun A _ z => by
    refine ⟨launch x A * rise z.1,z.2,1,fun w => ?_,fun y => ?_⟩
    · rw [backwind_one,← sail_still]; rfl
    · rw [aligned_tune,← bridge_eq h,bridge_jet h (finish _ _)]; rfl


/-! The difference and origin squares. -/

def draftFly (g : m ≤ l) (x : S.FullMat A) (w : S.crow g A) : S.FullMat A :=
  sail 0 x ((S.perch g).app ((R.still m).app (),w))

omit [S.Tidy] in
lemma map_draftFly {B : R.Alg} (f : A ⟶ B) (g : m ≤ l) (x : S.FullMat A) (w : S.crow g A) :
    Matrices.map (wmap f) (draftFly g x w) =
      draftFly g (Matrices.map (wmap f) x) ((S.crow g).map f w) := by
  erw [draftFly,draftFly,map_sail,← Hom.naturality]
  congr 2
  exact Prod.ext ((R.still m).naturality f ()).symm rfl

def scatter (h : S.Fits m l) :
    S.atlas l ×ₛ S.crow h.depth ⟶ S.atlas l where
  app p := jet l (draftFly h.depth (S.carrier h.right_pos p.1) p.2)
  naturality f p := by rw [map_jet,map_draftFly,wmap,← carrier_map]; rfl

lemma scatter_square (h : S.Fits m l) :
    IsPullback (scatter h) prod.fst (S.bridge h) (S.bridge h) :=
  bridge_square h _ _ fun _ _ z =>
    ⟨S.carrier h.right_pos z,(R.still m).app (),1,
     fun w => by rw [backwind_one,← sail_still]; rfl,
     fun y => by rw [tune_still,aligned_one,← bridge_eq h,
       show jet _ (S.carrier _ z) = z from S.of_carrier ..]⟩

def lookout (S : Shape R) (m : ℕ) : pt R.k ⟶ S.balcony m :=
  prod.lift ⟨fun _ _ => 0,fun f _ => funext fun _ => (map_zero (core.map R.p f).hom).symm⟩
    (R.still m)

def flash (g : m ≤ l) : S.crow g ⟶ S.atlas l :=
  prod.lift (toPt _ ≫ S.lookout m) (𝟙 _) ≫ annex g ≫ glide l 0 x l

omit [S.Tidy] in
lemma flash_app (g : m ≤ l) (w : S.crow g A) :
    (flash x g).app w = jet l (draftFly g (launch x A) w) := by
  change jet l (draftFly _ (launch x A * rise 0) w) = _
  rw [rise_zero,mul_one]

omit [S.Tidy] [NeZero m] [NeZero l] in
lemma lookout_overlook (h : S.Fits m l) :
    S.lookout m ≫ overlook x m =
      ((ptIso _).hom ≫ ofPoint (jet l x)) ≫ S.bridge h := by
  apply Space.hom_ext; intro A _
  change (S.trim _).map _ (S.track _ (finish (launch x A * rise 0)
    (tune ((R.still m).app ())))) = (S.bridge h).app ((S.atlas _).map (fromBase A) (jet _ x))
  rw [tune_still,rise_zero,mul_one,finish_one,map_jet,bridge_jet]
  rfl

omit [S.Tidy] in
lemma scatter_flash (h : S.Fits m l) (z : S.atlas l (baseAlg R.k)) :
    prod.lift (toPt _ ≫ (ptIso _).hom ≫ ofPoint z) (𝟙 _) ≫ scatter h =
    flash (S.carrier h.right_pos z) h.depth := by
  apply Space.hom_ext; intro A w
  rw [flash_app]
  change jet l (draftFly _ (S.carrier _ ((S.atlas _).map (fromBase A) z)) w) = _
  rw [carrier_map]; rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
