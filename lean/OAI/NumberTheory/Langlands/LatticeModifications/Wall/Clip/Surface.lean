module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Stage
import OAI.NumberTheory.Langlands.AG.QIdealFlat

/-!
Extending the residue match to specializations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R}
  {X Y : Space R.k} {G : GD X} {H : GD Y}
  {Z : Space (WittVector R.p R.k)}
  {T : Trait S} {j : S.Panel}
  {t : Parameter G} {u : EStamp G}
  {s : Parameter H}
  {B B' : R.Alg}

variable {x : X B} {a : B} {z : WittVector R.p B} {r : B}
  {d : EStamp G} {i n : ℕ}
  {w : Through T j t u Z} {I : QIdeal Z}

open WittVector

/-- Map into the special support. -/
structure Surface (t : Parameter G) (u : EStamp G) (f : Y ⟶ X) : Prop where
  zero : ∀ ⦃B⦄ (y : Y B), t.val (f.app y) = 0
  van : ∀ ⦃B⦄ (y : Y B), u.ideal.val (f.app y) = ⊥

variable {f : Y ⟶ X} {y : Y B'} {φ : B ⟶ B'}

lemma Surface.mono (s : Surface t d f) (le : u.ideal ≤ d.ideal) : Surface t u f :=
  ⟨s.zero, fun _ y => bot_unique ((le _).trans (s.van y).le)⟩

/-- Witnessed specialization to an equation-vanishing point. -/
structure Echo (t : Parameter G) (u : EStamp G) (f : Y ⟶ X)
    (x : X B) (r : B) (y : Y B') (φ : B ⟶ B') : Prop where
  surface : Surface t u f
  perfect : PerfectRing B R.p
  eqn : Equation u x r
  spec : X.map φ x = f.app y

namespace Echo
variable (p : Echo t u f x r y φ)

section
include p

lemma van_param : φ (t.val x) = 0 := by rw [t.map, p.spec, p.surface.zero]

lemma van : φ r = 0 := by
  have := p.eqn.map φ p.spec
  rw [Equation, p.surface.van] at this
  exact Ideal.span_singleton_eq_bot.mp this.symm

end

def residue (φ : B ⟶ B') : WittVector R.p B →+* B' :=
  φ.hom.toRingHom.comp constantCoeff

lemma teich (a : B) : residue φ (teichmuller R.p a) = φ a :=
  congrArg (fun x => φ x) (Wide.coeff (p := R.p) _)

include p in
lemma probe : Probe T j t u x r (residue φ)
    (C := restrictAlg constantCoeff B') where
  perfect := p.perfect
  divides := p.eqn.le
  kill := (teich _).trans p.van
  tag := by
    change residue φ (pegTag T j (t.val x)) = (0 : B')
    rw [pegTag, map_sub, map_natCast, teich]
    change R.p - φ.hom _ = (0 : B')
    rw [T.map_eval]
    change R.p - T.eval (φ (t.val x)) j = (0 : B')
    rw [p.van_param, T.eval_zero, Pi.zero_apply, sub_zero,
      ← map_natCast (algebraMap R.k B'), CharP.cast_eq_zero R.k R.p, map_zero]
  coeff v := by
    change φ ((WittVector.map _ v).coeff 0) = _
    rw [map_coeff]
    exact φ.hom.commutes _

def point (p : Echo t u f x r y φ) (w : Through T j t u Z) :
    (Z.baseChange constantCoeff) B' :=
  w.point p.probe

variable {D D' : R.Alg} {x' : X D} {r' : D} {y' : Y D'} {φ' : D ⟶ D'}

lemma map_point (q : Echo t u f x' r' y' φ') (w : Through T j t u Z)
    (σ : B ⟶ D) (τ : B' ⟶ D') (hx : X.map σ x = x') (comm : φ ≫ τ = σ ≫ φ') :
    (Z.baseChange constantCoeff).map τ (p.point w) = q.point w := by
  apply w.naturality σ (restrictMap constantCoeff τ) p.probe q.probe hx
  · exact Ideal.span_singleton_le_span_singleton.mp
      ((p.eqn.map σ hx).ge.trans q.eqn.le)
  · intro v
    change (φ ≫ τ) (v.coeff 0) = φ' ((WittVector.map σ.hom.toRingHom v).coeff 0)
    rw [map_coeff, comm]
    rfl

lemma same_point {x' : X D} {r' : D} {φ' : D ⟶ B'}
    (q : Echo t u f x' r' y φ') (w : Through T j t u Z)
    (σ : B ⟶ D) (hx : X.map σ x = x') (comm : σ ≫ φ' = φ) :
    p.point w = q.point w := by
  have := p.map_point q w σ (𝟙 _) hx ((Category.comp_id _).trans comm.symm)
  rwa [Space.map_id] at this

end Echo

/-- Stronger matching, on all specializations. -/
def Through.Ends (w : Through T j t u Z) (f : Y ⟶ X)
    (g : Y ⟶ Z.baseChange constantCoeff) : Prop :=
  ∀ ⦃B B': R.Alg⦄ ⦃x : X B⦄ ⦃r⦄ ⦃y : Y B'⦄ ⦃φ⦄ (p : Echo t u f x r y φ),
    p.point w = g.app y

variable {g : Y ⟶ Z.baseChange constantCoeff}

lemma Through.Ends.shows (h : w.Ends f g) (s : Surface t u f) : w.Shows f g := by
  intro B y p
  have a : Equation u (f.app y) 0 := by simp [Equation, s.van]
  exact h (show Echo t u f _ _ y (𝟙 _) from ⟨s,p.perfect,a,X.map_id _⟩)

section
variable [ChartedAPI R.k] [FpqcSheaf (Z.baseChange constantCoeff)]

lemma Through.exists_ends (w : Through T j t u Z) (s : Surface t u f) (c : Charted X) :
    ∃ g : Y ⟶ Z.baseChange constantCoeff, w.Ends f g := by
  have e {B} {y : Y B} (a : (fronts u).Earlier (f.app y)) :
      Echo t u f a.point a.good.2.choose y a.into :=
    ⟨s,a.good.1,a.good.2.choose_spec,a.eqn⟩
  obtain ⟨g,h⟩ := (fronts_thick c u).desc f (fun _ a => (e a).point w)
    (fun φ _ a => (e a).map_point _ w (𝟙 _) φ (X.map_id _) (Category.id_comp _).symm)
    (fun _ a b ⟨ψ,hx,c⟩ => (e a).same_point (e b) _ ψ hx c)
  refine ⟨g, ?_⟩
  intro B B' x r y φ p
  let a : (fronts u).Earlier (f.app y) := ⟨B,x,⟨p.perfect,_,p.eqn⟩,φ,p.spec⟩
  exact (p.same_point (e a) w (𝟙 _) (X.map_id _) (Category.id_comp _)).trans (h y a).symm

lemma Through.Shows.ends (s : Surface t u f) (c : Charted X) (cy : Charted Y)
    (h : w.Shows f g) : w.Ends f g := by
  obtain ⟨v,hv⟩ := w.exists_ends s c
  have e : v = g := by
    apply (Net.crystal_thick R.p cy).covers.hom_ext
    intro B y hy
    have : PerfectRing B R.p := hy
    exact (hv.shows s y (Probe.residue (s.zero y) (s.van y))).symm.trans (h _ _)
  exact e ▸ hv

end

namespace Echo

def trace (p : Echo t u f x r y φ) (q : Peak T j t u x a z r) :
    Basin.tank z r ⟶ restrictAlg constantCoeff B' :=
  q.toSample.pour p.probe

lemma trace_point (p : Echo t u f x r y φ) (q : Peak T j t u x a z r)
    (h : w.Ends f g) :
    Z.map (p.trace q) (q.toSample.point w) = g.app y :=
  (q.toSample.pour_point _ _).trans (h p)

lemma trace_tot (p : Echo t u f x r y φ) (q : Peak T j t u x a z r) (v : WittVector R.p B) :
    p.trace q (Basin.tot z r v) = residue φ v := rfl

lemma trace_hand (p : Echo t u f x r y φ) (q : Peak T j t u x a z r) (b : B) :
    p.trace q (Basin.hand z r b) = φ b :=
  teich _

lemma trace_ideal (p : Echo t u f x r y φ) (q : Peak T j t u x a z r)
    (h : w.Ends f g) (c : Cap t u n) (cut : Cut w I d)
    {b : B} (e : Equation d x b) :
    I.val (g.app y) = Ideal.span {φ b} := by
  rw [← p.trace_point q h, I.naturality]
  change Ideal.map _ (q.toSample.ideal w I) = _
  erw [cut.peak c q e, Ideal.map_span, Set.image_singleton]
  exact congrArg (fun a : B' => Ideal.span {a}) (p.trace_hand q b)

end Echo

/-- On the bare-through special support the marker ideal is exactly
the cut-stamp ideal. In particular on the cut special support the
specialization lands on the marker.

The proof actually applies on any (even nonreduced) surface with a
strongly matching g; we are pulling the direction formula from
peaks fpqc locally. -/
lemma Cut.surface_ideal [ChartedAPI R.k] (cut : Cut w I d) (c : Cap t u n) (h : Hall t)
    (s : Surface t u f) (ends : w.Ends f g) (y : Y B) :
    (I.val (g.app y) : Ideal B) = d.ideal.val (f.app y) := by
  obtain ⟨k,hk⟩ := ((h.frames_thick
    (fun b : Bool => if b then d.L.val else u.L.val)).covers.on f y).exists_cover
  apply k.eq_ideal
  intro i
  obtain ⟨a⟩ := hk i
  obtain ⟨sa,F⟩ := a.good
  have ru : ∃ r, Equation u a.point r := ⟨_,u.stamp.val_frame (F false).some⟩
  have bd : ∃ b, Equation d a.point b := ⟨_,d.stamp.val_frame (F true).some⟩
  obtain ⟨r,er⟩ := ru
  obtain ⟨b,eb⟩ := bd
  have p : Echo t u f _ _ _ _ := ⟨s,sa.perfect,er,a.eqn⟩
  have e := (p.trace_ideal (sa.peak er) ends c cut eb).trans (eb.map _ a.eqn).symm
  rw [f.naturality, d.ideal.naturality, g.naturality] at e
  exact (I.naturality (restrictMap constantCoeff (k.f i)) (g.app y)).symm.trans e

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip
