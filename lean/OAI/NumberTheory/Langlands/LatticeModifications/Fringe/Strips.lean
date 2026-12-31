module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Ribbon
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Seed
public import OAI.NumberTheory.Langlands.LatticeModifications.EdgeMap
public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.LocalSystem

/-!
# Strips and staves: unit modification flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG CategoryTheory

variable {p n d : ℕ} [Fact p.Prime]

section Strip

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

variable (p n d A) in
/-- Pointwise flag. -/
abbrev Strip := Ribbon (α := Lat p n A) (Lat.Down 1) d

lemma Ribbon.anti_strip (w : Strip p n d A) : Antitone w.v :=
  w.anti fun _ _ h => h.le

variable [ZeroCast B p] [PerfectRing B p] [ZeroCast C p] [PerfectRing C p]

def Ribbon.base (w : Strip p n d A) (φ : A →+* B) : Strip p n d B :=
  w.map (Lat.map φ) fun _ _ h => Lat.Down.map h φ

@[simp] lemma Ribbon.base_v (w : Strip p n d A) (φ : A →+* B) (i) :
    (w.base φ).v i = (w.v i).map φ := rfl

@[simp] lemma Ribbon.base_id (w : Strip p n d B) :
    w.base (RingHom.id B) = w :=
  ext_v fun i => by simp

lemma Ribbon.base_comp (w : Strip p n d A) (ψ : B →+* C) (φ : A →+* B) :
    w.base (ψ.comp φ) = (w.base φ).base ψ :=
  ext_v fun _ => Lat.map_comp ..

variable {K : Type} [Field K] [ZeroCast K p] [PerfectRing K p]

lemma Ribbon.mass (w : Strip p n d K) (i) :
    (w.v 0).mass - (w.v i).mass = (i.val : ℤ) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have := Lat.Down.mass (w.step i)
    simp only [Fin.val_castSucc, Fin.val_succ] at *
    omega

lemma Ribbon.gap (w : Strip p n d K) :
    (w.v 0).mass - (w.v (Fin.last d)).mass = d := w.mass _

lemma strip_exists {L M : Lat p n K} (h : M ≤ L) (gap : L.mass - M.mass = d) :
    ∃ w : Strip p n d K, w.v 0 = L ∧ w.v (Fin.last d) = M := by
  induction d generalizing L with
  | zero =>
    obtain rfl := Lat.eq_of_le_mass h (by omega)
    exact ⟨Ribbon.refl _ M, rfl, rfl⟩
  | succ d ih =>
    obtain ⟨N,hd,hn⟩ := strain (d := d) h (by omega) (by omega)
    obtain ⟨w,hw,ht⟩ := ih hn (by have := hd.mass; omega)
    subst N
    exact ⟨w.cons L hd, rfl, by simpa⟩

end Strip

variable {k : Type} [CommRing k] [ZeroCast k p]
  {X Y : Space k} {G : GD X} {H : GD Y}
  {s : GhostSystem p G n} {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]

/-- Equivariant unit-step flag. -/
abbrev Stave (s : GhostSystem p G n) (d : ℕ) :=
  Ribbon (α := s.Lat) (GhostSystem.Lat.Down 1) d

namespace Ribbon

lemma anti_stave (w : Stave s d) : Antitone w.v :=
  w.anti fun _ _ h => h.le

def atPt (w : Stave s d) (x : X A) : Strip p n d A :=
  w.map (fun L => L.atPt x) (fun _ _ h => h x)

@[simp] lemma atPt_v (w : Stave s d) (x : X A) (i) :
    (w.atPt x).v i = (w.v i).atPt x := rfl

lemma base_atPt (w : Stave s d) (φ : A ⟶ B) (x : X A) :
    (w.atPt x).base φ.hom.toRingHom = w.atPt (X.map φ x) :=
  ext_v fun i => (w.v i).map φ x

def pull (w : Stave s d) {f : Y ⟶ X} (u : H.Map G f) : Stave (s.pull u) d :=
  w.map (fun L => L.pull u) (fun _ _ h => h.pull u)

@[simp] lemma pull_v (w : Stave s d) {f : Y ⟶ X} (u : H.Map G f) (i) :
    (w.pull u).v i = (w.v i).pull u := rfl

/-- Initial lattice is standard. -/
def Starts (w : Stave s d) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] (x : X A),
    (w.v 0).atPt x = Lat.std ..

variable (G)

def flats (L : Lat p n k) : (GhostSystem.trivial p G n).Lat where
  atPt {A} _ _ := L.map (algebraMap k A)
  map φ _ := by
    rw [← Lat.map_comp]
    exact congrArg (Lat.map · L) φ.hom.comp_algebraMap
  act _ := Lat.gauge_one _

def const (w : Strip p n d k) : Stave (GhostSystem.trivial p G n) d :=
  w.map (flats G) fun _ _ h _ _ _ => Lat.Down.map h _

lemma const_atPt (w : Strip p n d k) (x : X A) :
    (const G w).atPt x = w.base (algebraMap k A) :=
  ext_v fun _ => rfl

lemma const_starts [PerfectRing k p] (w : Strip p n d k) (hw : w.v 0 = Lat.std ..) :
    (const G w).Starts := by
  intro A _ x
  rw [← atPt_v, const_atPt, base_v, hw, Lat.map_std]

end Ribbon

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
