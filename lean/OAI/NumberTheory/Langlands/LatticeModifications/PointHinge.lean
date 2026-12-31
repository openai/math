module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Beacon.Overcoat
public import OAI.NumberTheory.Langlands.LatticeModifications.Yellow
public import OAI.NumberTheory.Langlands.LatticeModifications.Notary.Beat

/-!
# Remote seam for a pilot

An overcoat already on neutral wires (before the mission lag).
Shared by the two sessions of the pilot.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {B : Backdrop} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

namespace Backdrop

abbrev limb (B : Backdrop) (S : FieldSetup F) (z : Badge → ℕ) (A : Badges) :=
  B.wire S (A.withZoom z)

def hinge (B : Backdrop) (S : FieldSetup F) (z : Badge → ℕ) {A W : Badges} (h : A ⊆ W) :
    Hinge (B.limb S z A) (B.limb S z W) where
  wing := B.limb S z (W \ A)
  merge := B.rep.stackMul
    (S.chassis.brocade B.rates Badge.chip (fun i => Supply.zoomMicro i.2) ⊤)
    { disj := Finset.disjoint_left.mpr fun _ ha hb =>
        (Finset.mem_sdiff.mp (Badges.mem_withZoom.mp hb).1).2 (Badges.mem_withZoom.mp ha).1
      eq := by rw [← Badges.union_withZoom, Finset.union_sdiff_of_subset h] }
  fee := B.surcharge (W \ A) z
  pos := B.surcharge_pos ..

end Backdrop

variable [GenericKit.{0}]

private lemma merge_seq (o : Outpost B) {α : Type} [DecidableEq α]
    (f : α → Lab B.K) {A G W : Finset α} (h : CatWords A G W) :
    o.rep.stackMul f h = (o.cast.mul ..).trans (o.cast.iso (B.rep.stackMul f h)) := by
  apply IsoA.ext
  let A' := stack f A
  let G' := stack f G
  let m := B.rep.tensIso A' G'
  let z := B.rep.gate (stack.merge f h)
  change ((o.cast.mul ..).hom ≫ₐ o.cast.map m.hom) ≫ₐ o.cast.map z.hom =
    (o.cast.mul ..).hom ≫ₐ o.cast.map (m.hom ≫ₐ z.hom)
  rw [Mor.seq_assoc, o.cast.map_seq]

namespace Point.Beacon

open Terrain

variable [VelocityKit.{0}] {I : Type} {U : UFrame I}
  (o : Beacon B I) {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {T : I → Terrain l y} {t : Terrain l y}
  {z : I → Badge → ℕ} {A W : Badges} {j : ℕ} {f : Fleck (fun i => (T i).venue) j}

section Bridge

variable {G : Badges} (r : Station I l y) (cat : CatWords A G W)

abbrev wireX (X : Badges) (i : I) := B.rep.wire (r.lab B.rates ⊤ X i)

def bridgeX (i : I) : Hinge (wireX o r A i) (wireX o r W i) where
  wing := wireX o r G i
  merge := B.rep.stackMul
    (S.chassis.brocade B.rates r.x (r.lens i).layer ⊤) (r.cat_word cat i)
  fee := B.surchargeX r.x G (r.micro i)
  pos := B.surchargeX_pos ..

lemma seamX_eq :
    seamX o r cat = fun i => (o.out i).seam (bridgeX o r cat i) := by
  funext i
  exact merge_seq (o.out i) (S.chassis.brocade B.rates r.x (r.lens i).layer ⊤)
    (r.cat_word cat i)

end Bridge

private lemma seam_eq (sub : A ⊆ W) (cat : CatWords A (W \ A) W) :
    seam o T t z cat =
      fun i => (o.out i).seam (B.hinge S ((land T t z).lens i).zoom sub) :=
  seamX_eq o (land T t z) cat

variable [Serre.Available.{0}] {o} [U.CI] {D : Daylight S} {u : ℝ}

lemma Bright.dressed (b : o.Bright l D) (m : D.Morn U T t z A f u)
    (sub : A ⊆ W) (sl : W.slots = A.slots) (fast : ∃ a ∈ A, Fastest U z W a)
    (vw : (land T t z).Valid U W) :
    (o.lease T t z A f).job.Overcoat (o.lease T t z W f).job U
      (fun i => (o.out i).seam (B.hinge S ((land T t z).lens i).zoom sub))
      (fun i => (B.hinge S (z i) sub).fee) := by
  obtain ⟨_,fl⟩ := m.firstLight
  obtain ⟨a,ha,fast⟩ := fast
  have cat : CatWords A (W \ A) W := ⟨Finset.disjoint_sdiff,Finset.union_sdiff_of_subset sub⟩
  have h := overcoat o _ _ _ cat vw m.slots (sl.trans m.slots) ha fast f (fl.cased m.native)
    b.feathers (b.valid m.valid) (b.valid (vw.mono cat.right))
  rw [seam_eq _ sub] at h
  exact h

end Point.Beacon

namespace Notary.Claim

variable [VelocityKit.{0}] [Serre.Available.{0}]

variable {I : Type} {T : I → WireSys B.N} {U : UFrame I}

abbrev Accessory (B : Backdrop) (S : FieldSetup F) (z : I → Badge → ℕ) (A W : Badges) :=
  ∀ i, Hinge (B.limb S (z i) A) (B.limb S (z i) W)

variable {z : I → Badge → ℕ} {A W : Badges}

def Dressed (p : Claim S T) (U : UFrame I) (g : Accessory B S z A W) : Prop :=
  (p.lease z A).job.Overcoat (p.lease z W).job (p.run.during U)
    (fun j => p.o.seam (g j.1)) (fun j => (g j.1).fee)

variable {p q : Claim S T} {D : Daylight S}

lemma dressed (sub : A ⊆ W) (sl : W.slots = A.slots) (fast : ∃ a ∈ A, Terrain.Fastest U z W a)
    (big : p.Gloss U z W) (glow : p.Glow D U z A) (b : p.o.Bright p.l D) :
    p.Dressed U (fun i => B.hinge S (z i) sub) := by
  have := glow.ci
  have := (p.run.down U).ci
  obtain ⟨_,m,_⟩ := glow.dawn
  obtain ⟨a,ha,fast⟩ := fast
  exact (Point.Beacon.bright_const_iff.mpr b _).dressed m sub sl
    ⟨_,ha,fast.reindex (p.run.down U)⟩ big.live.valid

lemma Pilot.both_dressed {η} (P : Pilot U z A p q η W)
    (g : p.Glow D U z A) (g' : q.Glow D U z A)
    (b : p.o.Bright p.l D) (b' : q.o.Bright q.l D) :
    ∃ h : Accessory B S z A W, p.Dressed U h ∧ q.Dressed U h :=
  ⟨_, dressed P.sub P.slots P.fast P.first g b, dressed _ P.slots P.fast P.second g' b'⟩

end Notary.Claim
end OAI.NumberTheory.Langlands.LatticeModifications
