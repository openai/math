module

import OAI.NumberTheory.Langlands.AG.PointEq
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Forest
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Slats

/-!
# Tickets from flags

`Garland` abstracts the frame adaptation test for a single wire
at a given signature, giving a reduction of structure group to
a slatted roof on the residual space.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor

open AG Space _root_.CategoryTheory Hasse _root_.OAI.NumberTheory.Langlands.Witt canopy

namespace Garland
variable {R : Roster} {n D b : ℕ} {σ : Sig b n}

/-- Standard-lattice pair attached to one wire. -/
@[expose] public def wire {A : R.Alg} [PerfectRing A R.p]
    (D : ℕ) (T : MatUnit n (Ghost R.p A)) : Pair R.p D n A :=
  ⟨Lat.std .., T⟩

end Garland
open Garland

public structure Garland (R : Roster) {n b : ℕ} (D : ℕ) (σ : Sig b n) where
  slats : Slats n
  fit {A : R.Alg} [PerfectRing A R.p] (T : MatUnit n (Ghost R.p A))
    (g : MatUnit n A) : Prop
  map {A B : R.Alg} [PerfectRing A R.p] [PerfectRing B R.p] (φ : A ⟶ B)
    {T} {g} (h : fit T g) :
    fit (MatUnit.map (Ghost.map φ.hom.toRingHom) T) (MatUnit.map φ.hom.toRingHom g)
  shift {A : R.Alg} [PerfectRing A R.p] {T U : MatUnit n (Ghost R.p A)}
    (m : (wire D T).Margin b)
    (c : MatUnit n (WittVector R.p A))
    (a : (wire D T).Arrow (wire D U) (MatUnit.map (algebraMap _ _) c))
    (g) : fit T g ↔ fit U (MatUnit.map WittVector.constantCoeff c * g)
  coset {A : R.Alg} [PerfectRing A R.p] {T : MatUnit n (Ghost R.p A)}
    (m : (wire D T).Margin b) (h : (wire D T).HasSig σ) {g} (f : fit T g)
    (u) : fit T (g*u) ↔ slats.roof u.val
  extend {A : R.Alg} [PerfectRing A R.p] {T : MatUnit n (Ghost R.p A)}
    (m : (wire D T).Margin b) (h : (wire D T).HasSig σ) :
    ∃ (B : R.Alg) (_ : PerfectRing B R.p) (φ : A ⟶ B),
      φ.hom.toRingHom.Flat ∧ Function.Surjective (primeMap φ) ∧
      ∃ g, fit (MatUnit.map (Ghost.map φ.hom.toRingHom) T) g

variable {R : Roster} {S : Shape R} {l : ℕ} {hl : 1 ≤ (l:ℕ∞)} {t : Stem S}
  {X Y : Space R.k} {G : GD X} {H : GD Y} {f : X ⟶ S.atlas l}
  {F : G.Map (S.gd l) f} {k : Y ⟶ X}

structure Stroke (d : Bud hl F t) (J : H.Map G k) where
  q (e) : d.Scent (d.std e)
  σ (e : t.E) : Sig d.b t.n
  same (e y) : (q e).sig (ptMap k y) = σ e
  gar (e) : Garland R d.D (σ e)

namespace Stroke
variable {d : Bud hl F t} {J : H.Map G k} (r : Stroke d J)
  {A B : R.Alg} [PerfectRing A R.p] [PerfectRing B R.p]

def fits (e : t.E) (x : canopy f A) (g : MatUnit t.n A) : Prop :=
  (r.gar e).fit ((d.action e).T x) g

lemma fits_map (e) (φ : A ⟶ B) {x g} (h : r.fits e x g) :
    r.fits e ((canopy f).map φ x) (MatUnit.map φ.hom.toRingHom g) := by
  rw [fits,← (d.action e).map]
  exact (r.gar e).map φ h

lemma margin (e) (x : canopy f A) :
    (wire d.D ((d.action e).T x)).Margin d.b :=
  (d.margin (d.coat e)).point x

lemma fiber (e) {x y : canopy f A} (eq : (down f).app x = (down f).app y) (g) :
    r.fits e x g ↔ r.fits e y g := by
  have h := (r.gar e).shift (margin e x) (U := (d.action e).T y) 1 (by
    rw [map_one]; exact d.arrow (d.coat e) _ _ eq) g
  rw [map_one,one_mul] at h
  exact h

def ok (e : t.E) (y : Y A) (g : MatUnit t.n A) : Prop :=
  r.fits e ((up f d.tall).app (k.app y)) g

lemma ok_map (e) (φ : A ⟶ B) {y g} (h : r.ok e y g) :
    r.ok e (Y.map φ y) (MatUnit.map φ.hom.toRingHom g) := by
  rw [ok,k.naturality,(up f _).naturality]
  exact r.fits_map e φ h

lemma has (e) (y : Y A) :
    (wire d.D ((d.action e).T ((up f d.tall).app (k.app y)))).HasSig (r.σ e) :=
  ((r.q e).reads _ _).mpr fun p =>
    (ptMap_point k y p) ▸ r.same e (point y p)

lemma coset (e) (y : Y A) {g} (h : r.ok e y g) (u) :
    r.ok e y (g*u) ↔ (r.gar e).slats.roof u.val :=
  (r.gar e).coset (margin ..) (r.has e y) h u

lemma extend (e) (y : Y A) :
    ∃ (B : R.Alg) (_ : PerfectRing B R.p) (φ : A ⟶ B),
      φ.hom.toRingHom.Flat ∧ Function.Surjective (primeMap φ) ∧
      ∃ g, r.ok e (Y.map φ y) g := by
  obtain ⟨B,_,φ,h,s,g,ok⟩ := (r.gar e).extend (margin ..) (r.has e y)
  refine ⟨B, inferInstance,φ,h,s,g,?_⟩
  rw [Stroke.ok,fits,k.naturality,(up f d.tall).naturality,← (d.action e).map]
  exact ok

lemma all (s : Finset t.E) (y : Y A) :
    ∃ (B : R.Alg) (_ : PerfectRing B R.p) (φ : A ⟶ B),
      φ.hom.toRingHom.Flat ∧ Function.Surjective (primeMap φ) ∧
      ∀ e ∈ s, ∃ g, r.ok e (Y.map φ y) g := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨A,inferInstance,𝟙 A,RingHom.Flat.id _,fun p => ⟨p,rfl⟩,by simp⟩
  | @insert e s _ ih =>
    obtain ⟨B,_,φ,h,su,a⟩ := ih
    obtain ⟨C,_,ψ,h',su',m⟩ := r.extend e (Y.map φ y)
    refine ⟨C,inferInstance,φ ≫ ψ,h.comp h',su.comp su',?_⟩
    rw [Y.map_comp]
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h
    · exact m
    · obtain ⟨_,p⟩ := a i h
      exact ⟨_, r.ok_map i ψ p⟩

omit [PerfectRing A R.p] in
lemma residue (e : t.E) (a : (S.gd l).arr A) :
    (t.lead.coin e).mat ((S.forgetMap hl).arr.app a) =
      (t.inkpot (zero_lt_one.trans_le hl) e (t.lead.act a.actor)).val := by
  change R.redMat e (t.lead.act (Actor.lower hl a.actor)) = _
  rw [← t.lead.lower]
  ext i j
  generalize t.lead.act a.actor = g
  change R.res₁ A (JetRing.lower hl ((g e).val i j)) = R.digit₀ _ A _
  let x := (g e).val i j
  obtain ⟨v,hv⟩ := JetRing.of_surjective x
  dsimp [x] at hv
  rw [← hv, JetRing.lower_of]
  simp [Ground.res₁, Ground.digit₀,JetRing.residue_of]

lemma forward (e) (a : H.arr A) (g)
    (h : r.ok e (H.src.app a) g) :
    r.ok e (H.tgt.app a)
      (t.inkpot d.tall e (t.lead.act ((J.trans F).arr.app a).actor) * g) := by
  obtain ⟨b,p⟩ := downArrow_surj F d.tall (J.arr.app a)
  have hs := (r.fiber e (y := (canopyGd F).src.app b) (by
    rw [← (downMap F).src,p,J.src]; rfl) g).mp h
  refine (r.fiber e (x := (canopyGd F).tgt.app b) (by
    rw [← (downMap F).tgt,p,J.tgt]; rfl) _).mp ?_
  obtain ⟨w,hw,low⟩ := d.ink e A b
  change w.map WittVector.constantCoeff = (t.lead.coin e).mat
    ((S.forgetMap hl).arr.app (F.arr.app ((downMap F).arr.app b))) at low
  rw [p,residue] at low
  have u : IsUnit w := by
    rw [Matrix.isUnit_iff_isUnit_det,WittVector.isUnit_iff_coeff_zero]
    change IsUnit (WittVector.constantCoeff w.det)
    rw [RingHom.map_det]
    rw [show WittVector.constantCoeff.mapMatrix w = _ from low,
      ← Matrix.isUnit_iff_isUnit_det]
    exact Units.isUnit _
  have c := (d.action e).pair_act (d.std e) b
  rw [← show MatUnit.map _ u.unit = _ from Units.ext hw] at c
  rw [← show MatUnit.map _ u.unit = t.inkpot d.tall e (t.lead.act ((J.trans F).arr.app a).actor)
    from Units.ext low]
  exact ((r.gar e).shift (margin ..) _ c g).mp hs

def OK (y : Y A) (g : t.trunk l A) : Prop :=
  ∀ e, r.ok e y (t.inkpot d.tall e g)

lemma map (φ : A ⟶ B) {y g} (h : r.OK y g) :
    r.OK (Y.map φ y) ((t.trunk l).map φ g) := by
  intro e; rw [← t.inkpot_map]; exact r.ok_map e φ (h e)

lemma change (a : H.arr A) {g} (h : r.OK (H.src.app a) g) :
    r.OK (H.tgt.app a)
      ((show t.trunk l A from t.lead.act ((J.trans F).arr.app a).actor) * g) := by
  intro e; rw [map_mul]; exact r.forward e a _ (h e)

def good : Set (Y ×ₛ t.trunk l).Pt :=
  {p | ∃ (A : R.Alg) (_ : PerfectRing A R.p) (y : Y A), ∃ g q,
    r.OK y g ∧ point (y,g) q = p}

variable {K : Type} [Field K] [Algebra R.k K]
local notation "K₀" => CommAlgCat.of R.k K

lemma sat {y : Y K₀} {g} (h : point (y,g) ⊥ ∈ r.good) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra R.k L)
      (_ : PerfectRing L R.p) (φ : K₀ ⟶ CommAlgCat.of R.k L),
      r.OK (Y.map φ y) ((t.trunk l).map φ g) := by
  obtain ⟨B,_,z,a,q,ok,e⟩ := h
  obtain ⟨M,_,_,u,v,-,-,eq⟩ := (point_eq_iff_field ..).mp e
  let L := AlgebraicClosure M
  let ρ : CommAlgCat.of R.k M ⟶ CommAlgCat.of R.k L :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom R.k M L)
  have := charP_of_injective_algebraMap (algebraMap R.k L).injective R.p
  refine ⟨L, inferInstance, inferInstance, inferInstance,v ≫ ρ,?_⟩
  have e' : (Y.map (u ≫ ρ) z, (t.trunk l).map (u ≫ ρ) a) =
      (Y.map (v ≫ ρ) y, (t.trunk l).map (v ≫ ρ) g) := by
    change (_ ×ₛ _).map (u ≫ ρ) (z,a) = (Y ×ₛ t.trunk l).map (v ≫ ρ) (y,g)
    erw [map_comp, map_comp,eq]
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj e'
  rw [← e₁, ← e₂]
  exact r.map _ ok

def roof := t.hatch d.tall fun e => (r.gar e).slats

lemma ok_roof [PerfectRing K R.p] {y : Y K₀} {g}
    (h : r.OK y g) (u) :
    r.OK y (g*u) ↔ point u ⊥ ∈ r.roof := by
  rw [roof,t.hatch_field,OK]
  exact forall_congr' fun e => by rw [map_mul]; exact r.coset e _ (h e) _

lemma roof_if [PerfectRing K R.p] {y : Y K₀} {g}
    (h : r.OK y g) (u) :
    point (y,g*u) ⊥ ∈ r.good ↔ point u ⊥ ∈ r.roof := by
  constructor
  · intro m
    obtain ⟨L,_,_,_,φ,ok⟩ := r.sat m
    rw [show (t.trunk l).map φ (g*u) = _ from
      map_mul (Gauge.map (R.jetMap l φ)) g u] at ok
    have roof := (r.ok_roof (r.map φ h) ((t.trunk l).map φ u)).mp ok
    rwa [point_map, Subsingleton.elim (primeMap _ ⊥) ⊥] at roof
  · intro m
    exact ⟨_,inferInstance,_,_,_,(r.ok_roof h u).mpr m,rfl⟩

lemma good_roof {y : Y K₀} {g} (h : point (y,g) ⊥ ∈ r.good) (u) :
    point (y,g*u) ⊥ ∈ r.good ↔ point u ⊥ ∈ r.roof := by
  obtain ⟨L,_,_,_,φ,ok⟩ := r.sat h
  erw [← Subsingleton.elim (primeMap φ ⊥) ⊥, ← point_map, ← point_map]
  change point (Y.map φ y,(t.trunk l).map φ (g*u)) ⊥ ∈ r.good ↔ _
  rw [show (t.trunk l).map φ (g*u) = _ from
      map_mul (Gauge.map (R.jetMap l φ)) g u]
  exact r.roof_if ok _

set_option backward.isDefEq.respectTransparency.types false in
def ticket : Ticket d.tall (J.trans F) t where
  roof := r.roof
  closed := t.closed_hatch ..
  good := r.good
  coset _ _ u h := r.good_roof h u
  move a g h := by
    obtain ⟨L,_,_,_,φ,ok⟩ := r.sat h
    rw [← H.src.naturality] at ok
    refine ⟨_,inferInstance,_,_,⊥,r.change _ ok,?_⟩
    conv_rhs => rw [← Subsingleton.elim (primeMap φ ⊥) ⊥, ← point_map]
    congr 1
    refine Prod.ext (H.tgt.naturality φ a) ?_
    rw [(J.trans F).arr.naturality]
    exact ((map_mul (Gauge.map (R.jetMap l φ)) _ g).trans
      (congrArg (· * _) (t.lead.map φ _))).symm
  cover {A} _ y := by
    obtain ⟨B,_,φ,h,s,a⟩ := r.all Finset.univ y
    choose x p using fun e => a e (Finset.mem_univ e)
    obtain ⟨g,m⟩ := t.fill d.tall x
    exact ⟨⟨Unit,fun _ => B,fun _ => φ,fun _ => h,fun i => ⟨(),s i⟩⟩,
      fun _ => ⟨inferInstanceAs (PerfectRing B R.p),g,
        fun q => ⟨B, inferInstance, _,_,_,
          fun e => (m e).symm ▸ p e,rfl⟩⟩⟩
  tame proj hp e := (r.gar e).slats.band _ (fun g => (t.hatch_field ..).mp (hp g) e)

end Stroke

public theorem passport
    (all : ∀ {n b : ℕ} (D : ℕ) (σ : Sig b n), 0 < D → Nonempty (Garland R D σ)) :
    Passport R := by
  intro S X Y G H l hl f F k t d q J σ same
  have pos : 0 < d.D := by
    by_contra! h
    have := d.large
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at this
    omega
  let r : Stroke d J := ⟨q,σ,same,fun _ => (all _ _ pos).some⟩
  exact ⟨r.ticket⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor
