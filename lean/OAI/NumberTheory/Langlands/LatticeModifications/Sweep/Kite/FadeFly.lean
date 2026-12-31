module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Kite.Reverb
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Track
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Drift.Slip
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# Kite flight via lofted tones
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

namespace Kite

open Langlands
open Langlands.Probe Cache
variable {M : Type} {X Y : Dial} {d : ℕ}
open Lab
variable [PricingAPI] [RoofLaw] {k : Kite M X Y}

open _root_.Filter Topology
variable {N : Type} {X' Y' : Dial} {k' : Kite N X' Y'}
variable {m : Meter} {t : ℚ} {a r : ℝ}
variable [ComparisonAPI] [BUP.Law]
  [Test.PianoLaw] [Test.TariffLaw] [Test.RFLaw]
  [VerticalAPI] [RFAPI]

lemma Flies.cross
    (h : k.Ready d) (h' : k'.Ready d)
    (p : k.x.Rod d) (p' : k'.x.Rod d)
    (f : k'.Flies d m t a r)
    (eq : ∀ v, ∃ w, Track X X' v w ∧ k.tone p v = k'.tone p' w) :
    k.Flies d m t a r where
  motion {b x} u := by
    have u' := k'.x.tuned p' x
    apply Meter.Clutches.of_track (f.motion u')
    intro v
    obtain ⟨w,s,e⟩ := eq v
    refine ⟨w,s,fun z => Afterglow.unique (h.glow p u v z) ?_⟩
    rw [e]
    exact h'.glow p' u' w z
  static q {b y} u := by
    have u' := k'.y.tuned h'.y.rod.some y
    apply Meter.Clutches.of_track (f.static p' u')
    intro v
    obtain ⟨w,s,e⟩ := eq v
    refine ⟨w,s,fun z => Afterglow.unique (h.glowSide p q u v z) ?_⟩
    rw [e]
    exact h'.glowSide p' p' u' w z


variable {I : Type} {U : UFrame I}
variable {c : I → ℝ} {A B : I → Dial}

omit [ComparisonAPI] [BUP.Law] [Test.PianoLaw] [Test.TariffLaw] [Test.RFLaw]
  [VerticalAPI] [RFAPI] [RoofLaw] [PricingAPI] in
private lemma sample_drift (z : ℍ)
    {v : X.C.Obj} {w : ∀ i, (A i).C.Obj} {y : Y.C.Obj}
    {F : ∀ i, (A i).C.Obj ⥤ (B i).C.Obj} {δ}
    (hr : 0 < r) (tc : Tendsto c U.f (𝓝 r)) (s : Floe U X A v w)
    (fee : Tendsto (fun i => ((B i).price z).fare ((F i).obj (w i))) U.f
      (𝓝 ((Y.price z).fare y)))
    (ex : ∀ i, @TriCat.Exact (A i).C.triCat (B i).C.triCat (F i))
    (move : ∀ᶠ i in U.f, ∀ x, Drift ((A i).price z) ((B i).price z)
      (c i) δ x ((F i).obj x)) :
    Drift (X.price z) (Y.price z) r δ v y := by
  refine Drift.of_stamp hr tc (s z)
    ⟨⟨?_,?_⟩,fee.fare_Z,fee.fare_m,fee.fare_r⟩ (.of_forall ex) move
  · obtain ⟨l,g,b⟩ := (s z).bulk.band
    refine ⟨l-δ-1,g+δ,?_⟩
    filter_upwards [move,b] with i mi h
    exact ⟨(mi _).lower (((A i).price z).high_ge h.1) (by linarith),(mi _).upper h.2⟩
  · exact fee.fare_m.isBoundedUnder_le


lemma Flies.sample {N : I → Type} {L : ∀ i, Kite (N i) (A i) (B i)}
    (hr : 0 < r) (tc : Tendsto c U.f (𝓝 r))
    (h : k.Ready d)
    (p : k.x.Rod d) (q : ∀ i, (L i).x.Rod d)
    (rY : ∀ i, Nonempty ((L i).y.Rod d))
    (hs : ∀ᶠ i in U.f, (L i).Ready d)
    (f : ∀ᶠ i in U.f, (L i).Flies d m t a (c i))
    (eq : ∀ v, ∃ w, Floe U X A v w ∧
      ∀ z z', Tendsto (fun i => (L i).tone (q i) (w i) z z') U.f (𝓝 (k.tone p v z z'))) :
    k.Flies d m t a r where
  motion {b x} u z δ l v := by
    obtain ⟨w,s,e⟩ := eq v
    let b' i := (L i).x.wave (q i) x
    have u' i := (L i).x.tuned (q i) x
    refine sample_drift (B := B) (F := fun i => ((L i).rack.SAt (b' i)).tgt.h)
      z hr tc s ?_ (fun i => DGCat.Obj.exact _) (f.mono fun i g => g.motion (u' i) z δ l)
    exact Afterglow.recover U.ultra _ _ (h.glow p u v z) (hs.mono fun i g =>
      g.glow (q i) (u' i) (w i) z) (fun _ => e _ z)


  static q' {b y} u z δ l v := by
    obtain ⟨w,s,e⟩ := eq v
    let b' i := (L i).y.wave (rY i).some y
    have u' i := (L i).y.tuned (rY i).some y
    refine sample_drift (B := fun i => (L i).drum.shell d)
      (F := fun i => (L i).fixY (q i) (b' i)) z hr tc s ?_
      (fun i => (DGCat.Obj.exact _).comp (DGCat.Obj.exact _))
      (f.mono fun i g => g.static (q i) (u' i) z δ l)
    exact Afterglow.recover U.ultra _ _ (h.glowSide p q' u v z) (hs.mono fun i g =>
      g.glowSide (q i) (q i) (u' i) (w i) z) (fun _ => e z _)


lemma Ready.suff (h : k.Ready d) (p : k.x.Rod d) (s : Sonar d Y)
    (st : s.TruePrice)
    (left : ∀ x, ∃ b, k.x.Tuned b x ∧
      m.Clutches X Y (k.rack.SAt b).tgt.h.obj a ((x:ℝ)-t) r)
    (right : ∀ y, m.Clutches X (s.base.shell d)
      ((k.line p).tgt.h ⋙ (s.listen y).h).obj a ((y:ℝ)-t) r) :
    k.Flies d m t a r where
  motion {b x} t := by
    obtain ⟨_,u,l⟩ := left x
    exact l.of_track fun v => ⟨v,.refl,fun z =>
      (h.glow p t v z).unique (h.glow p u v z)⟩
  static q {b y} t :=
    (right y).of_track fun v => ⟨v,.refl,fun z =>
      (h.glowSide p q t v z).unique (st.listen_glow ((k.line p).tgt.h.obj v) z y)⟩

end Kite
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
