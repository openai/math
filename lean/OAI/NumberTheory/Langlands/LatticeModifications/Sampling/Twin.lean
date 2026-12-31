module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Fence
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Footprint
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Pane
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Wire.Ratio

/-! # Pair clearance via the span -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space GD Wall _root_.CategoryTheory Filter

variable {d : ℕ}

section
variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}

def Shade.back (s : Shade B) (f : A ⟶ B) : Shade A := s.pull f.hom.toRingHom

lemma Shade.clear_back (f : A ⟶ B) {I : Ideal A} {Z : Set (Shade A)}
    (h : clear Z I) :
    clear {t | t.back f ∈ Z} (I.map f.hom) := by
  apply clear_span
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨c,hc,e⟩ := h a ha
  exact ⟨c,hc,fun t ht => e (t.back f) ht⟩

lemma Shade.Tracks.back {D : Cone d} {f : A ⟶ B} {t : Shade B} {x y u}
    (h : (t.back f).Tracks D x y u) :
    t.Tracks D (fun i => f (x i)) (fun i => f (y i)) (f u) where
  unit := by
    obtain ⟨v,hv⟩ := h.unit
    change f _ ∈ t.dark _ at hv
    exact ⟨f v,by simpa using hv⟩
  closer ht i hi hx := by rw [← map_mul,← map_sub]; exact h.closer ht i hi hx

end

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
variable {Y : Deck O σ} {s : Y.special.gd.Pixel} {I : QIdeal Y.space}
variable {n : ℤ} {A B : CommAlgCat.{0} R.k}

structure Face (H : Hasse s d) extends Pane Y.space where
  wire : H.Wire Y.spIncl x

namespace Face
open Hasse Wire

variable {H : Hasse s d} (p q : Face H)

def values (f : p.A ⟶ A) (i : Fin d) : A := f (p.wire.val i)

def point (f : p.A ⟶ A) : Y.space A := Y.space.map f p.x

/-- The change-of-frame factor reduces to one on the diagonal. -/
def Diag (f : p.A ⟶ A) (g : q.A ⟶ A) (t : Shade A) (r : A) : Prop :=
  ∀ {K : Type} [Field K] [Algebra R.k K] (a : A ⟶ CommAlgCat.of R.k K),
    t.dark 0 ≤ RingHom.ker a.hom →
    (p.wire.map f).Same (q.wire.map g) a →
    a r = 1

def Twin (C : Cone d) (f : p.A ⟶ A) (g : q.A ⟶ A) (t : Shade A) : Prop :=
  ∃ r, t.Tracks C (p.values f) (q.values g) r ∧ p.Diag q f g t r

lemma Twin.back {p q : Face H} {C : Cone d} {f : p.A ⟶ A} {g : q.A ⟶ A}
    {b : A ⟶ B} {t : Shade B} (h : p.Twin q C f g (t.back b)) :
    p.Twin q C (f ≫ b) (g ≫ b) t := by
  obtain ⟨r,h,e⟩ := h
  refine ⟨_,h.back,?_⟩
  intro K _ _ a ha hs
  refine e (b ≫ a) (fun _ hc => ha hc) ⟨?_,fun x ey ez => hs.2 x ?_ ?_⟩
  · simpa only [Space.map_comp] using hs.1
  · simpa only [Space.map_comp] using ey
  · simpa only [Space.map_comp] using ez

variable (P : Y.Span)

private lemma cell (prop : H.Proper n) (h : I.Defines (s.inc ≫ Y.spIncl))
    (w : P.space A) (f : p.A ⟶ A) (g : q.A ⟶ A)
    (hs : P.src.app w = p.point f) (ht : P.tgt.app w = q.point g)
    (Z : Set (Shade q.A)) (hc : Shade.clear Z (I.val q.x)) :
    ∀ᶠ b in atTop, ∀ t : Shade A, t.back g ∈ Z → p.Twin q (Cone.tight d b) f g t := by
  let J := I.val (P.tgt.app w)
  have hc' : Shade.clear {t : Shade A | t.back g ∈ Z} J := by
    unfold J
    rw [ht,point,I.naturality]
    exact Shade.clear_back g hc
  have hv : I.val (P.tgt.app (P.space.map (sealedMap J) w)) = ⊥ := by
    rw [P.tgt.naturality,I.naturality, ideal_map_bot_iff]
    exact fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical ha)
  have : IsReduced (resin J) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  obtain ⟨x,z,a,ha,hx,hz⟩ := trace_source h _ hv
  rw [P.src.naturality,hs] at hx
  rw [P.tgt.naturality,ht] at hz
  obtain ⟨r,ratio,l⟩ := (p.wire.map f).exists_follows (q.wire.map g) prop J ha hx hz
  filter_upwards [l.eventually_tracks hc'] with b hb t ht
  refine ⟨r,hb _ ht,?_⟩
  intro K _ _ v hv
  apply ratio.diagonal_seal prop Y.spIncl_injective
  intro a ha
  obtain ⟨c,hc,e⟩ := hc' a ha
  exact hv (t.anti hc.le (e t ht))

def Fence (Z : Set (Shade q.A)) (C : Cone d) : Prop :=
  ∀ {A} (w : P.space A) (f : p.A ⟶ A) (g : q.A ⟶ A) (t : Shade A),
    P.src.app w = p.point f → P.tgt.app w = q.point g → t.back g ∈ Z → VClosed A →
      p.Twin q C f g t

lemma eventually_fence [ChartedAPI R.k] (prop : H.Proper n)
    (h : I.Defines (s.inc ≫ Y.spIncl))
    (hy : Charted Y.space) (hp : Charted P.space)
    (Z : Set (Shade q.A)) (hc : Shade.clear Z (I.val q.x)) :
    ∀ᶠ b in atTop, p.Fence q P Z (Cone.tight d b) := by
  let X := pb (pb.fst P.src (ofPoint p.x) ≫ P.tgt) (ofPoint q.x)
  have hx : Charted X :=
    (hp.pb p.chart.domain.charted hy _ _).pb q.chart.domain.charted hy _ _
  let G := fun b {A} (x : X A) => ∀ t : Shade A, t.back x.val.2 ∈ Z →
    p.Twin q (Cone.tight d b) x.val.1.val.2 x.val.2 t
  have e : ∀ᶠ b in atTop, ∀ {A} (x : X A), VClosed A → G b x := by
    refine Pane.uniform hx G fun x => ?_
    filter_upwards [cell p q P prop h _ _ _ x.val.1.property x.property Z hc]
      with b he B f t ht
    exact (he (t.back f) ht).back
  filter_upwards [e] with b he A w f g t hs ht hz v
  exact he ⟨(⟨(w,f),hs⟩,g),ht⟩ v t hz

end Face
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
