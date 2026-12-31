module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.DryFace
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom

/-! # Projection constrained by wings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type} {Y : Deck O σ}
    {s : Y.special.gd.Pixel} {d : ℕ} {H : Hasse s d}

def dataMap (Y : Deck O σ) : Y.space ⟶ S.atlas O.level := Y.map ≫ O.base

lemma dataEquiv (Y : Deck O σ) :
    Y.special.act.Equivariant (S.atlasAct O.level) (Y.spIncl ≫ dataMap Y) := by
  rw [dataMap,←Category.assoc,Y.cart.w]
  exact Y.special.equivariant.trans O.equivariant_spBase

variable [NeZero O.level]

open Shape

variable (x : S.atlas O.level R.home)

/-- Raw wing functions. -/
def feathers (p : Pane Y.space) (i : S.Wing O.level) : p.A :=
  core.proj R.p _ ((dataMap Y ≫ wing x).app p.x i)

lemma feathers_map (p : Pane Y.space) {B} (f : p.A ⟶ B) (i : S.Wing O.level) :
    f (feathers x p i) =
      core.proj R.p _ ((dataMap Y ≫ wing x).app (Y.space.map f p.x) i) := by
  rw [feathers,Hom.naturality]
  exact ConcreteCategory.congr_hom (core.map_proj R.p f).symm _

lemma feathers_zero (p : Pane Y.space) (q : PrimeSpectrum p.A)
    (h : ∀ i, feathers x p i ∈ q.asIdeal) :
    ptMap (wing x) (ptMap (dataMap Y) (point p.x q)) = bpt (R.meadowZero _) := by
  obtain ⟨B,_,g,o⟩ := exists_perfect_homeomorph R.p (residueAlg q)
  obtain ⟨r,hr⟩ := o.surjective ⊥
  let f := toResidue q ≫ g
  have e : (dataMap Y ≫ wing x).app (Y.space.map f p.x) = (R.meadowZero _).app () := by
    funext i
    apply (ConcreteCategory.bijective_of_isIso (core.proj ..)).injective
    have k : toResidue q (feathers x p i) = 0 :=
      show _ ∈ (primeMap (toResidue q) ⊥).asIdeal by rw [primeMap_toResidue]; exact h i
    rw [←feathers_map,ConcreteCategory.comp_apply,k,map_zero]
    exact (map_zero (core.proj R.p B).hom).symm
  erw [←point_toResidue, ←hr, ←point_map, ← Y.space.map_comp,←ptMap_comp,ptMap_point,e, ←ptMap_point]
  exact congrArg _ (terminal_pt _)

variable [ChartDimAPI R.k] [WingIsolation R] [MeadowQP R.toGround] [RoomLaw R]

lemma wingTrim (v : Y.Firm d) (P : H.Proper (S.overhead O.level))
    (p : Face H) (f : p.A ⟶ R.home) (e : (dataMap Y).app (p.point f) = x)
    {s : Set (PrimeSpectrum p.A)} (hs : IsClosed s)
    (small : ∀ q ∈ s, p.clock ∈ q.asIdeal ∧ ∀ i, feathers x p.toPane i ∈ q.asIdeal)
    {j} (hj : j ≤ d) :
    ∃ w : H.Wire Y.spIncl p.x, CapAt (pin f)
      (cutBy s (w.head hj)) (d - j) := by
  obtain ⟨U,o,hx,g⟩ := wing_room x
  have bx : point x ⊥ ∈ U := by
    rwa [← show bpt (R.meadowZero _ ≫ riser x) = point x ⊥ by
      have c : bpt (R.meadowZero _) =
          point ((R.meadowZero S.Rung).app (A := R.home) ()) ⊥ := by
        erw [←ptMap_point]
        rfl
      rw [bpt_comp,c,ptMap_point]
      exact congrArg (point · ⊥) (riser_zero x)]
  have hloc (q) (qf : q ≤ pin f) : ptMap (dataMap Y) (point p.x q) ∈ U := by
    have k := (PrimeSpectrum.le_iff_specializes ..).mp qf
    refine ((k.map (continuous_point p.x)).map (continuous_ptMap _)).mem_open o ?_
    rw [←e,← ptMap_point] at bx
    rwa [pin,←point_map]
  have claim (z) {b : Y.special.space ⟶ S.inputs} (e : b = S.zeroInput _)
      (Q : Reframe O.level b)
      (eq : Q.Equivariant (S.atlasAct _) (Y.spIncl ≫ dataMap Y)) :
      ptMap (Y.spIncl ≫ dataMap Y) z ∈ U →
      ptMap (wing x) (ptMap (Y.spIncl ≫ dataMap Y) z) = bpt (R.meadowZero _) →
      ∃ a, ptMap Q.gd.src a = z ∧
        dimCl z + Fintype.card (S.Wing O.level) ≤ dimCl (ptMap Q.gd.tgt a) := by
    subst b
    exact g v.sp Q eq z
  have save (q) (qs : q ∈ s) (qf : q ≤ pin f) (z) (e : ptMap Y.spIncl z = point p.x q) :=
    claim z (hom_ext fun _ a => Y.special.input_zero a) Y.special.act (dataEquiv Y)
      (by rw [ptMap_comp,e]; exact hloc q qf)
      (by rw [ptMap_comp,e]; exact feathers_zero x p.toPane q (small q qs).2)
  have := p.noeth
  refine p.wire.adjust P (fun _ => Face.closed_step v _) hs le_rfl ?_ ?_ hj
  · intro q qs qf
    obtain ⟨z,e⟩ := (p.dry v q).mpr (small q qs).1
    obtain ⟨a,-,l⟩ := save q qs qf z e
    have b := l.trans (v.gravity _)
    rw [Layer.count,Nat.cast_add,add_comm _ (d : ℕ∞)] at b
    rw [p.coheight v q e]
    exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp b
  · intro q qs qf i z hz e
    obtain ⟨a,rfl,l⟩ := save q qs qf z e
    have b := l.trans (v.step_dim P i.isLt (((H.step _).stable _).mp hz))
    rw [Layer.count,Nat.add_sub_assoc i.isLt,Nat.cast_add,add_comm _ ((d-_:ℕ):ℕ∞)] at b
    rw [p.coheight v q e]
    exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top _)).mp b

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
