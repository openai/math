module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rezone
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteSupport
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ShootTape
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar

/-!
# Flexible rebasing latches

Use tapes, with composition and whiskering strict even on unlicensed
grades. Invertibility is imposed separately, up to almost-everywhere.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

namespace Bench.Zone

variable {B : Bench} {G : Type} [AddCommGroup G] {R : Graded B.N G}
variable {z : B.Zone} {a b : Atom B.N G} {p q r : Pkt B.N G}

lemma ent_sum {T : Type} [Fintype T] {f g : T → Ent R B.A a b}
    (h : ∀ t, z.hit (f t).arr (g t).arr) :
    z.hit (∑ t, f t).arr (∑ t, g t).arr :=
  z.sum h

lemma Has.seq {f f' : Mat R B.A p q} {g g' : Mat R B.A q r}
    (h : z.Has f f') (k : z.Has g g') :
    z.Has (f.seq g) (f'.seq g') := by
  intro i j
  rw [Mat.seq_at, Mat.seq_at]
  exact ent_sum fun _ => z.ent_seq (h ..) (k ..)

lemma perm_hom (z : B.Zone) (d : PktPerm p q) :
    z.Has (d.hom R B.A) (d.hom R B.A) := by
  intro i j
  unfold PktPerm.hom
  by_cases e : d.reindex i = j
  · subst j
    rw [Mat.rows_same]
    exact z.ofEq _ (z.pas _)
  · rw [Mat.rows_ne (h := e)]
    exact z.zero

lemma perm_inv (z : B.Zone) (d : PktPerm p q) :
    z.Has (d.inv R B.A) (d.inv R B.A) := by
  intro i j
  unfold PktPerm.inv
  by_cases e : d.reindex j = i
  · subst i
    rw [Mat.cols_same]
    exact z.ofEq _ (z.pas _)
  · rw [Mat.cols_ne (h := e)]
    exact z.zero

end Bench.Zone

namespace PIT

open Filter

variable {I : Type} {M : Machine I} {U : UFrame I} {p q r s : Batch M.N}

def Tape.Tame (f : Tape M p q) := ∀ i (z : (M.bench i).Zone), z.Has (f.val i) (f.val i)

namespace Tape.Tame
variable {f : Tape M p q}

lemma clear (h : f.Tame) : f.Clear :=
  fun _ a => .of_forall fun i => h i (.placed _ (a i))

lemma seq {g : Tape M q r} (h : f.Tame) (k : g.Tame) : (f.seq g).Tame :=
  fun i z => (h i z).seq (k i z)

lemma wl (h : f.Tame) (r) : (f.wl r).Tame := fun i z => (h i z).wl _
lemma wr (h : f.Tame) (r) : (f.wr r).Tame := fun i z => (h i z).wr _

end Tape.Tame

/-- A pair of tapes with the intent of being inverses. -/
structure Latch (M : Machine I) (p q : Batch M.N) where
  hom : Tape M p q
  inv : Tape M q p
  tame : hom.Tame
  tame_inv : inv.Tame

namespace Latch

@[instance_reducible] def symm (d : Latch M p q) : Latch M q p :=
  ⟨d.inv, d.hom, d.tame_inv, d.tame⟩

@[instance_reducible] def rib (k : Rib p q) : Latch M p q :=
  ⟨k.band, k.rewind, fun i z => z.perm_hom (k.val i), fun i z => z.perm_inv (k.val i)⟩

@[instance_reducible] def trans (d : Latch M p q) (e : Latch M q r) : Latch M p r :=
  ⟨d.hom.seq e.hom, e.inv.seq d.inv, d.tame.seq e.tame, e.tame_inv.seq d.tame_inv⟩

@[instance_reducible] def wl (r : Batch M.N) (d : Latch M p q) :
    Latch M (r.mul p) (r.mul q) :=
  ⟨d.hom.wl r, d.inv.wl r, d.tame.wl r, d.tame_inv.wl r⟩

@[instance_reducible] def wr (d : Latch M p q) (r : Batch M.N) :
    Latch M (p.mul r) (q.mul r) :=
  ⟨d.hom.wr r, d.inv.wr r, d.tame.wr r, d.tame_inv.wr r⟩

lemma clear (d : Latch M p q) : d.hom.Clear := d.tame.clear
lemma clear_inv (d : Latch M p q) : d.inv.Clear := d.tame_inv.clear

/-- Mutual inverse up to almost everywhere. -/
structure Inverts (U : UFrame I) (d : Latch M p q) : Prop where
  hom_inv : (d.hom.seq d.inv).Same U (Tape.id M p)
  inv_hom : (d.inv.seq d.hom).Same U (Tape.id M q)

lemma rib_inverts (k : Rib p q) : (rib (M := M) k).Inverts U := by
  constructor <;> simp [rib, Tape.Same.refl]

namespace Inverts
variable {d : Latch M p q} (h : d.Inverts U)

include h

lemma symm : d.symm.Inverts U := ⟨h.2, h.1⟩

lemma hom_inv_seq (f : Tape M p r) : (d.hom.seq (d.inv.seq f)).Same U f := by
  simpa only [Tape.assoc, Tape.id_seq] using h.hom_inv.seq (.refl f)

lemma inv_hom_seq (f : Tape M q r) : (d.inv.seq (d.hom.seq f)).Same U f :=
  h.symm.hom_inv_seq _

lemma cancel_left (f g : Tape M q r) :
    (d.hom.seq f).Same U (d.hom.seq g) ↔ f.Same U g :=
  ⟨fun t => (h.inv_hom_seq _).symm.trans (((Tape.Same.refl d.inv).seq t).trans
    (h.inv_hom_seq _)), (Tape.Same.refl _).seq⟩

lemma wl (r) : (d.wl r).Inverts U :=
  ⟨by simpa only [Latch.wl, Tape.wl_id, Tape.wl_seq] using h.hom_inv.wl r,
   by simpa only [Latch.wl, Tape.wl_id, Tape.wl_seq] using h.inv_hom.wl r⟩

lemma wr (r) : (d.wr r).Inverts U :=
  ⟨by simpa only [Latch.wr, Tape.wr_id, Tape.wr_seq] using h.hom_inv.wr r,
   by simpa only [Latch.wr, Tape.wr_id, Tape.wr_seq] using h.inv_hom.wr r⟩

lemma trans {e : Latch M q r} (k : e.Inverts U) : (d.trans e).Inverts U := by
  constructor
  · simp only [Latch.trans, Tape.assoc]
    exact ((Tape.Same.refl _).seq (k.hom_inv_seq _)).trans h.hom_inv
  · simp only [Latch.trans, Tape.assoc]
    exact ((Tape.Same.refl _).seq (h.inv_hom_seq _)).trans k.inv_hom

end Inverts

variable {a b : Grain M.N}

def cast (d : Latch M p r) (e : Latch M q s) (f : Tape M r s) : Tape M p q :=
  d.hom.seq (f.seq e.inv)

lemma cast_uses (d : Latch M p r) (e : Latch M q s) {f : Tape M r s}
    {t} (h : f.Uses U t) : (d.cast e f).Uses U t :=
  (d.clear U _).seq (h.seq (e.clear_inv U _))

lemma cast_hom (d : Latch M p r) {e : Latch M q s} (h : e.Inverts U)
    (f : Tape M r s) :
    ((d.cast e f).seq e.hom).Same U (d.hom.seq f) := by
  simpa only [cast, Tape.assoc, Tape.seq_id] using
    (Tape.Same.refl d.hom).seq ((Tape.Same.refl f).seq h.inv_hom)

/-- The same casting into a shot. -/
abbrev castShot (d : Latch M a.box r) (e : Latch M b.box s) (f : Tape M r s) :
    Shoot M a b :=
  (d.cast e f).shoot

end Latch

namespace Latch

section clip
variable (M) (i : I) {a b : Atom (M.N i) Grade}

/-- Same-grade term entry. -/
def clip (f : Mor a.aux b.aux) : Ent (M.R i) (M.bench i).A a b := by
  classical exact if e : a.g = b.g then Ent.ofEq _ _ e ((M.bench i).F.map f) else 0

lemma clip_of (f : Mor a.aux b.aux) (e : a.g = b.g) :
    clip M i f = Ent.ofEq _ _ e ((M.bench i).F.map f) :=
  dite_eq_left e

lemma tame_clip (z : (M.bench i).Zone) (f : Mor a.aux b.aux) :
    z.hit (clip M i f).arr (clip M i f).arr := by
  by_cases e : a.g = b.g
  · rw [clip_of _ _ _ e]
    exact z.ofEq _ (z.pas _)
  rw [clip, dite_eq_right e]
  exact z.zero

lemma clip_inv (f : IsoA a.aux b.aux) (e : a.g = b.g) :
    Ent.seq (clip M i f.hom) (clip M i f.inv) = Ent.id _ _ a := by
  rw [clip_of _ _ _ e, clip_of _ _ _ e.symm, Ent.ofEq_seq, ← AF.map_seq,
    IsoA.hom_inv, AF.map_aid, Ent.id]

end clip

@[instance_reducible] def clipped (f : ∀ i j k, IsoA ((p i).term j).aux ((q i).term k).aux) :
    Latch M p q where
  hom i j k := clip M i (f i j k).hom
  inv i k j := clip M i (f i j k).inv
  tame i z _ _ := tame_clip M i z _
  tame_inv i z _ _ := tame_clip M i z _

lemma clipped_inverts (f : ∀ i j k, IsoA ((p i).term j).aux ((q i).term k).aux)
    (up : ∀ i, Unique (p i).idx) (uq : ∀ i, Unique (q i).idx)
    (e : ∀ᶠ i in U.f, ∀ j k, ((p i).term j).g = ((q i).term k).g) :
    (clipped f).Inverts U := by
  constructor <;>
    filter_upwards [e] with i h <;>
    let := up i <;> let := uq i <;>
    apply Mat.ext <;>
    intro j k <;> obtain rfl := Subsingleton.elim j k <;>
    rw [Tape.seq_val, Mat.seq_at, Fintype.sum_unique, Tape.id_val, Mat.id_same]
  · exact clip_inv M i (f ..) (h ..)
  · exact clip_inv M i (f ..).symm (h ..).symm

variable (a b c : Grain M.N)

abbrev changeAux (f : ∀ i, IsoA (a.aux i) (b.aux i)) : Latch M a.box b.box :=
  clipped fun i _ _ => f i

abbrev unpack (f : ∀ i, IsoA (c.aux i) (a.aux i ⊗ₒ b.aux i)) :
    Latch M c.box (a.box.mul b.box) :=
  clipped fun i _ _ => f i

abbrev void (f : ∀ i, IsoA (a.aux i) (tUnit _)) :
    Latch M a.box (Batch.unit _) :=
  clipped fun i _ _ => f i

lemma changeAux_inverts (f) (e : ∀ᶠ i in U.f, deg (a.w i) = deg (b.w i)) :
    (changeAux a b f).Inverts U :=
  clipped_inverts _ (fun _ => inferInstanceAs (Unique Unit))
    (fun _ => inferInstanceAs (Unique Unit))
    (e.mono fun _ h _ _ => h)

lemma unpack_inverts (f)
    (e : ∀ᶠ i in U.f, deg (c.w i) = deg (a.w i) + deg (b.w i)) :
    (unpack a b c f).Inverts U :=
  clipped_inverts _ (fun _ => inferInstanceAs (Unique Unit))
    (fun _ => ⟨⟨((), ())⟩, fun _ => rfl⟩) (e.mono fun _ h _ _ => h)

lemma void_inverts (f)
    (e : ∀ᶠ i in U.f, deg (a.w i) = 0) :
    (void a f).Inverts U :=
  clipped_inverts _ (fun _ => inferInstanceAs (Unique Unit))
    (fun _ => inferInstanceAs (Unique Unit)) (e.mono fun _ h _ _ => h)

end Latch
end PIT
end OAI.NumberTheory.Langlands.LatticeModifications

