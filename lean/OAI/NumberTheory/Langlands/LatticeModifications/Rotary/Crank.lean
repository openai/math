module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Ratchet.Clasp
public import OAI.NumberTheory.Langlands.LatticeModifications.ReturnStrong

/-! Comparing the return-leg orientations across a turn. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rotary
open AG Space uBranch
open scoped Stroke

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type}

open returnLeg

section
variable (p k) (σ : E ≃ E) (u : List (Step n E)) (l : ℕ)
variable [BM (Space k)] [Biv (Space k)] [JetOrientation p k n E] [JetOrientationLaws p k n E]

def catchJet : Stroke (road p k σ u) (uAtlas p k σ u l) :=
  (spin ..).base (isPullback_drop ..)

variable [ChainOrientation p k n E] [ChainOrientationLaws p k n E]

def hoist : Stroke (latSpace p k n E) (uAtlas p k σ u l) :=
  ⟨_,(strong_orient ..).rep,returnLeg.orient ..⟩

lemma hoist_strong : (hoist p k σ u l).Strong := ⟨_,strong_orient ..⟩

lemma hoist_eq : run p k σ u ⨟ catchJet p k σ u l = hoist .. := rfl

end

section
variable [BM (Space k)] [Biv (Space k)] {X Y Z X' Y' Z' K L : Space k}
    {a : Stroke X Y} {b : Stroke Y Z} {a' : Stroke X' Y'} {c : Stroke X' Z'}
    {x : X' ⟶ X} {y : Y' ⟶ Y} {z : Z' ⟶ Z} {f : X ⟶ K} {g : Z ⟶ L}
    {f' : X' ⟶ K} {g' : Z' ⟶ L} {h : Z' ⟶ Y'} {s : Stroke K L}

structure Splice (b : Stroke Y Z) (a' : Stroke X' Y') (c : Stroke X' Z')
    (y : Y' ⟶ Y) (z : Z' ⟶ Z) (h : Z' ⟶ Y') : Prop where
  pb : IsPullback z h b.f y
  eq : a' ⨟ b.base pb = c

lemma splice (i : s.Copy f g (a ⨟ b)) (j : a.Copy x y a') (r : s.Copy f' g' c)
    (bz : z ≫ b.f = h ≫ y) (hc : h ≫ a'.f = c.f) (hi : x ≫ f = f') (hg : z ≫ g = g') :
    Splice b a' c y z h := by
  have d := i.factor r (v' := z) (u' := x) (by
    rw [Stroke.next_f,← Category.assoc,bz,Category.assoc,j.pb.w,← Category.assoc,hc]) hi hg
  exact ⟨j.split d bz hc,j.split_next d _ hc⟩
end

namespace Ratchet

variable {v : List (Step n E)} {l m : ℕ} (r : Ratchet p k v l m)
variable (σ : E ≃ E) (u : List (Step n E)) [Finite E]

variable [BM (Space k)] [Biv (Space k)] [JetOrientation p k n E] [JetOrientationLaws p k n E]
    [ChainOrientation p k n E] [ChainOrientationLaws p k n E]
    [JetAcyclic p k n E]

lemma low_splice :
    Splice r.head (trot p k σ u v) (catchJet ..) (brow ..) (r.post σ u) (r.deck σ u) := by
  have b : ((march p k v).east _).Copy (prod.lift (pilot ..) (arrive ..)) (brow ..)
      (trot p k σ u v) :=
    ((march ..).copy (pb.isPullback ..)).east _
  exact splice r.comb_low b ((spin ..).copy (isPullback_drop ..))
    (r.post_deck ..) rfl (prod.hom_ext (pilot_src ..) rfl) rfl


omit [JetAcyclic p k n E] in
lemma high_splice :
    Splice r.tail (canter p k σ u v) (catchJet ..) (brow ..) (r.peg σ u) (r.upper σ u) := by
  have b : ((retreat p k v).west _).Copy
      (prod.lift (pb.snd ..) (pb.fst .. ≫ chain.right ..)) (brow ..)
      (canter p k σ u v) :=
    (((retreat ..).copy (saddle_pb ..).flip).west
      (pb.fst .. ≫ chain.right ..)).change rfl (prod.hom_ext rfl (saddle_right ..))
  exact splice r.bite_high b ((spin ..).copy (isPullback_drop ..))
    (r.peg_upper ..) (r.upper_saddle ..) rfl rfl

lemma square :
    IsPullback (r.peg σ u) (r.shift σ u) r.key.f (r.post σ u) := by
  have w : r.key.f ≫ r.head.f = r.tail.f := r.click_ends
  exact .of_bot (by rw [w]; exact (r.high_splice σ u).pb) (r.peg_click σ u) (r.low_splice σ u).pb

def lowRod : Stroke (chain p k v) (uAtlas p k σ (roll σ u v) m) :=
  ride .. ⨟ trot .. ⨟ r.head.base (r.low_splice σ u).pb

def highRod : Stroke (chain p k v) (uAtlas p k σ (u++v) l) :=
  ride .. ⨟ trot .. ⨟ r.tail.base (r.high_splice σ u).pb

def crank : Stroke (uAtlas p k σ (roll σ u v) m) (uAtlas p k σ (u++v) l) :=
  r.key.base (r.square σ u)

lemma turnRod : r.lowRod σ u ⨟ r.crank σ u = r.highRod σ u := by
  have w := ((r.head.copy (r.low_splice σ u).pb).comp (r.key.copy (r.square σ u)))
  rw [turn] at w

  unfold lowRod crank highRod
  rw [Stroke.assoc,Stroke.assoc,w.unique (r.tail.copy (r.high_splice σ u).pb) rfl]

lemma march_lowRod (hp : Pace p k n E) :
    march p k v ⨟ r.lowRod σ u =
      ((p : ℚ) ^ wordDim v) • hoist p k σ (roll σ u v) m := by
  rw [lowRod,(r.low_splice σ u).eq,← Stroke.assoc,march_ride _ _ _ _ _ hp,Stroke.smul_next,hoist_eq]

omit [JetAcyclic p k n E] in
lemma retreat_highRod :
    retreat p k v ⨟ r.highRod σ u = hoist p k σ (u++v) l := by
  rw [highRod,← Stroke.assoc (ride ..),← Stroke.assoc, retreat_ride,Stroke.assoc,
    (r.high_splice σ u).eq,hoist_eq]

end OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Ratchet
