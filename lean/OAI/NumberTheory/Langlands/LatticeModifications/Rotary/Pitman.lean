module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rotary.Cog

/-! Prefix and suffix assembly. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rotary
open AG Space uBranch
open scoped Stroke

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type}

open returnLeg

variable (p k) (σ : E ≃ E) (u v : List (Step n E))
abbrev roll := v.map (Step.map σ) ++ u

abbrev road := pb (chain.src p k u) (latSpace.F p k n 1 σ)
def arrive : road p k σ u ⟶ latSpace p k n E := pb.fst .. ≫ chain.tgt ..

def pilot : road p k σ (roll σ u v) ⟶ chain p k v :=
  pb.fst .. ≫ chain.left .. ≫ inv (chain.F p k 1 σ v)

def front : road p k σ (roll σ u v) ⟶ chain p k u :=
  pb.fst .. ≫ chain.right ..

@[reassoc] lemma pilot_F : pilot p k σ u v ≫ chain.F p k 1 σ v = pb.fst .. ≫ chain.left .. := by
  simp [pilot]

@[reassoc] lemma pilot_src : pilot p k σ u v ≫ chain.src .. = pb.snd .. := by
  rw [← cancel_mono (latSpace.F p k n 1 σ),Category.assoc,
    ← chain.F_src,pilot_F_assoc,chain.left_src,pb.condition]

lemma pilot_pb :
    IsPullback (front p k σ u v) (pilot ..) (chain.src ..)
      (chain.tgt .. ≫ latSpace.F _ _ _ 1 σ) := by
  rw [← chain.F_tgt]
  have := (pb.isPullback (chain.src p k (roll σ u v)) (latSpace.F _ _ _ 1 σ)).flip.isIso_snd_of_isIso
  exact (IsPullback.of_horiz_isIso ⟨(pilot_F ..).symm⟩).paste_horiz
    (chain.isPullback ..).flip


abbrev bed := pb (chain.src p k v) (arrive p k σ (roll σ u v))

def port : bed p k σ u v ⟶ chain p k v := pb.snd .. ≫ pilot ..
def brow : bed p k σ u v ⟶ chain p k v ×ₛ chain p k v :=
  prod.lift (port ..) (pb.fst ..)

def join : bed p k σ u v ⟶ chain p k (u ++ v) :=
  chain.append (pb.snd .. ≫ front ..) (pb.fst ..) (pb.condition ..).symm

lemma join_pb :
    IsPullback (join p k σ u v) (pb.snd ..) (chain.left ..) (front ..) := by
  refine .of_right ?_ (chain.append_left ..) (chain.isPullback ..).flip
  unfold join
  erw [chain.append_right]
  exact pb.isPullback ..

lemma below :
    IsPullback (join p k σ u v) (port ..) (chain.src ..)
      (chain.tgt .. ≫ latSpace.F _ _ _ 1 σ) :=
  (join_pb ..).paste_vert (pilot_pb ..)

def saddle : bed p k σ u v ⟶ road p k σ (u++v) :=
  pb.lift (join ..) (port .. ≫ chain.tgt ..) (by rw [Category.assoc]; exact (below ..).w)

lemma saddle_pb :
    IsPullback (saddle p k σ u v) (port ..) (pb.snd ..) (chain.tgt ..) :=
  .of_right (below ..) rfl (pb.isPullback ..)

lemma saddle_right :
    saddle p k σ u v ≫ pb.fst .. ≫ chain.right .. = pb.fst .. := by
  change join p k σ u v ≫ chain.right .. = _
  unfold join
  erw [chain.append_right]

variable [BM (Space k)] [Biv (Space k)] [ChainOrientation p k n E] [ChainOrientationLaws p k n E]

variable (n E) in
def Pace : Prop := ∀ (σ : E ≃ E) (v : List (Step n E)),
  (((p : ℚ)^wordDim v) • march p k _).Copy (latSpace.F _ _ _ 1 σ)
    (chain.F _ _ 1 σ v) (march ..)

def run : Stroke (latSpace p k n E) (road p k σ u) :=
  (march ..).base (pb.isPullback ..)

def ride : Stroke (chain p k v) (road p k σ (roll σ u v)) :=
  (march ..).base (pilot_pb ..)

def trot : Stroke (road p k σ (roll σ u v)) (bed p k σ u v) :=
  (march ..).base (pb.isPullback ..)

lemma march_ride (hp : Pace p k n E) :
    march p k v ⨟ ride p k σ u v = ((p : ℚ)^wordDim v) • run p k σ (roll σ u v) := by
  have c := (hp σ v).comp
    (((march p k u).copy (chain.isPullback p k (v.map (Step.map σ)) u).flip).factor
      ((march ..).copy (pilot_pb p k σ u v))
      (pilot_F ..).symm (chain.F_tgt ..) rfl)
  rw [Stroke.smul_next,march_append] at c
  exact c.unique (((march ..).copy (pb.isPullback ..)).scale _) (pilot_src ..)
lemma run_copy :
    (run p k σ (u++v)).Copy (chain.tgt ..) (saddle ..) (ride p k σ u v ⨟ trot ..) := by
  have j := ((march ..).copy (pilot_pb p k σ u v)).comp
    (((march p k v).copy (chain.isPullback p k u v).flip).factor
      ((march ..).copy (pb.isPullback _ (arrive p k σ (roll σ u v))))
      (join_pb ..).w rfl (saddle_right ..))
  rw [march_append] at j
  exact ((march ..).copy (pb.isPullback ..)).factor j (saddle_pb ..).w rfl rfl

def canter : Stroke (road p k σ (u++v)) (bed p k σ u v) :=
  (retreat ..).base (saddle_pb ..).flip

lemma retreat_ride :
    retreat p k v ⨟ ride p k σ u v ⨟ trot .. = run p k σ (u++v) ⨟ canter .. :=
  (run_copy ..).swap ((retreat ..).copy (saddle_pb ..).flip)

end OAI.NumberTheory.Langlands.LatticeModifications.Rotary
