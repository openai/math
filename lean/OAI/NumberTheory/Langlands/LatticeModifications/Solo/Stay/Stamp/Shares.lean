module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Donor.Single
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Comparing through spines

The predicate `Shares`: criterion when we have either a raw representative
in the seat, or a glare suit at the donor. Also: changing representatives.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stamp
open ArithmeticIntersections Arith Supply Cuisine.Tide Filter _root_.Topology

section

variable {I : Type} (U : UFrame I)
  {L L' : I → Type} [∀ i, MetricSpace (L i)] [∀ i, MetricSpace (L' i)]

def Like (x y : ∀ i, L i) : Prop := Tendsto (fun i => dist (x i) (y i)) U.f (𝓝 0)

namespace Like
variable {U} {x y z : ∀ i, L i}

lemma refl (x : ∀ i, L i) : Like U x x := by
  simp [Like]

lemma symm (h : Like U x y) : Like U y x := h.congr fun _ => dist_comm ..

lemma trans (h : Like U x y) (k : Like U y z) : Like U x z := by
  have t := Tendsto.add h k
  rw [zero_add] at t
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle ..) t

lemma compare {x' y' : ∀ i, L' i} (e : ∀ i, dist (x i) (y i) = dist (x' i) (y' i)) :
    Like U x y ↔ Like U x' y' :=
  tendsto_congr' (.of_forall e)

end Like
end

open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S} (P : Solo.Stay W) {I : Type} {U : UFrame I}
  (m : (P.seat.script.theme I).Records) (z : Buoy I W.bg.N.op)

/-- Cut in the rank seat before billing. -/
abbrev Rank := ∀ i, W.bg.Cuts S P.seat.sys (word P m z i)

/-- Turning it. -/
abbrev convertRank (p : Rank P m z) : DomainLog P m z :=
  fun i => P.turn (p i.1)

variable [Reamp.{0}]

abbrev develop (p : DomainLog P m z) :=
  fun i => film P m z i (p ⟨i,()⟩)

def tape (p : Rank P m z) (i : I) : P.seat.sys.op.pred (src P m z i) :=
  let L := P.seat.sys.op
  L.ten.cyl (z.aux i) (L.ten.cyl (W.foundry.ribbon.v _) (P.seat.sys.toOp _ (p i)))

/-- Image of a raw cut in the seat (negative, implicit battery). -/
abbrev image (p : Rank P m z) : Bank P m z :=
  fun i => P.seat.dress.direct.base (tape P m z p i)

variable {P m z} {cs : I → W.book.Chart} {f : Bank P m z} {p q : DomainLog P m z}

lemma turn_tape (x : Rank P m z) (i) :
    P.turn.op (tape P m z x i) = develop P m z (convertRank P m z x) i := by
  erw [WireSys.Emb.app_cyl, WireSys.Emb.app_cyl]; rfl

/-- An explicit spine. -/
abbrev Closes (s : Storage P m z cs) (f : Bank P m z) :=
  ∀ i, P.seat.dress.direct.close (cs i) (s i) = f i

abbrev explicitImage (cs : I → W.book.Chart) (p : DomainLog P m z) :=
  fun i => P.out.sys.op.ten.lcyl (W.M.bat (cs i)) (develop P m z p i)

abbrev Witness (U : UFrame I) (s : Storage P m z cs) (p : DomainLog P m z) :=
  Like U (fun i => P.turn.op (s i)) (explicitImage cs p)

lemma shares_def :
    Shares P U m z f p ↔ ∃ cs, ∃ s : Storage P m z cs, Closes s f ∧ Witness U s p :=
  Iff.rfl

lemma shares_test {E : Prop}
    (g : ∀ cs (s : Storage P m z cs), Closes s f → (Witness U s p ↔ E)) :
    Shares P U m z f p ↔ E := by
  rw [shares_def]
  refine ⟨fun ⟨cs,s,cl,w⟩ => (g cs s cl).mp w,fun e => ?_⟩
  choose cs s cl using fun i => P.seat.dress.direct_full (f i)
  exact ⟨cs,s,cl,(g cs s cl).mpr e⟩

lemma explicit_like :
    Like U (explicitImage cs p) (explicitImage cs q) ↔
    Like U (develop P m z p) (develop P m z q) := by
  refine Like.compare fun i => ?_
  rw [explicitImage, explicitImage, WireSys.dist_lcyl, ← P.turn.op.mass_eq,
    P.seat.dress.direct.small, one_mul]

lemma witness_image {s : Storage P m z cs} (cl : Closes s f) (x : Rank P m z) :
    Witness U s (convertRank P m z x) ↔ Like U f (image P m z x) := by
  refine Like.compare fun i => ?_
  rw [explicitImage, ← turn_tape, ← WireSys.Emb.app_lcyl, WireSys.Emb.dist_app, image,
    ← P.seat.dress.direct.close_lcyl (cs i), ← cl]
  exact ((P.seat.dress.direct.hide _).dist_app ..).symm

lemma shares_image (f : Bank P m z) (x : Rank P m z) :
    Shares P U m z f (convertRank P m z x) ↔ Like U f (image P m z x) :=
  shares_test (fun _ _ cl => witness_image cl x)

lemma Shares.congr (h : Shares P U m z f p)
    (e : Like U (develop P m z p) (develop P m z q)) :
    Shares P U m z f q := by
  obtain ⟨cs,s,cl,w⟩ := shares_def.mp h
  exact shares_def.mpr ⟨cs,s,cl,w.trans (explicit_like.mpr e)⟩

lemma Shares.like (h : Shares P U m z f p) {x : Rank P m z}
    (k : Shares P U m z f (convertRank P m z x)) :
    Like U (develop P m z p) (develop P m z (convertRank P m z x)) := by
  obtain ⟨cs,s,cl,w⟩ := shares_def.mp h
  exact explicit_like.mp (w.symm.trans ((witness_image cl x).mpr ((shares_image f x).mp k)))

abbrev transport (P : Stay W) (y : P.Suit) : P.seat.dress.port.sys.Emb y.port.sys :=
  P.seat.dress.direct_full.liftEmb y.direct P.turn.op

lemma shares_suit (y : P.Suit)
    (f : Bank P m z) (p : DomainLog P m z) :
    Shares P U m z f p ↔ Like U (fun i => transport P y (f i))
      (fun i => y.direct.base (develop P m z p i)) := by
  refine shares_test fun cs s cl => Like.compare fun i => ?_
  rw [← cl, transport, WireSys.Amplifier.liftEmb_close, ← y.direct.close_lcyl (cs i)]
  exact ((y.direct.hide _).dist_app ..).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Stamp
