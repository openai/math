module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Mic
import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Mic.Counter
import OAI.NumberTheory.Langlands.CoreBasic

/-!
# Fee pressure

Close the tangent receipt lemma: packet tunes, envelopes, and ascent
bills assemble a Singer Arena. Choose the resolution schedule once,
so all trial gaps can be tested on this same index set.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Chorale

open CategoryTheory.Langlands

open Filter Set
open scoped Topology

set_option autoImplicit false

open Lucent Crystal Crystal.Singer
open scoped Ac

universe u
variable {I : Type u} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, TauDepth (C i)]
  [Serre.Available.{u}] {ι S : Type} [Fintype ι]

private lemma common_rep (X : Mic U C ι S) {n : Type} [Fintype n]
    (f : n → X.Raw) (x : X.Cut) (h : ∀ j, X.read (f j) = x) :
    ∃ z, X.read z = x ∧ ∀ j, z ≤ f j := by
  have h' (s : Finset n) : ∃ z, X.read z = x ∧ ∀ j ∈ s, z ≤ f j := by
    classical
    induction s using Finset.induction with
    | empty =>
      obtain ⟨z,hz⟩ := X.sound.sub_surjective x
      exact ⟨z,hz,by simp⟩
    | insert j s _ ih =>
      obtain ⟨z,hz,low⟩ := ih
      refine ⟨z ⊓ f j, ?_, ?_⟩
      · change X.sound.sub z = x at hz
        rw [Mic.read, Sound.sub_inf, hz]
        exact inf_eq_left.mpr (h j).ge
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact inf_le_right
        · exact inf_le_left.trans (low _ hi)
  simpa using h' Finset.univ
variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] {n : Type}
  [Fintype n] [Fintype S]
  {ω R G : ℝ} {d : ℕ}

namespace Cast
variable {H : Cast U C n ι S}

structure Leaflet (H : Cast U C n ι S) (ω : ℝ) (d : ℕ) (hg : 0 < G) (m : Month S) where
  A : Stencil ι
  B : Stencil ι
  fits_a (j) : (H.X j).FitsStencil A
  fits_b (j) : (H.Y j).FitsStencil B
  r : Issue U ω m
  p : Pitches r.L S
  q : n → Pitches r.L S
  x (j) : (H.X j).Slip (H.x j)
  y (j) : (H.Y j).Slip (H.y j)
  z : H.Z.Slip H.z
  a (j) : (H.X j).Marks r.L
  b (j) : (H.Y j).Notes r.L S
  c : H.Z.Notes r.L (n × S)
  tie_x (j) : (x j).Tied r (levy d G ^ Fintype.card S)
  tie_z : z.Tied r (levy d G ^ Fintype.card S)
  rapid (j) : ((H.X j).voice A).Rapid H.b d (m.program hg) r.g (x j).cash p (a j)
  gentle (j) : ((H.Y j).voice B).Gentle H.b d (m.program hg) r.g (y j).cash (q j) (b j)
  redeem (j) : Mic.Redeemed (y j) H.b (b j)
  chorus : (H.Z.voice default).Chorus H.b (m.program hg) z.cash p q c
  echo (j) : ∀ᶠ i in U.f, Echo (H.b i) j ((x j).reed (a j) i) ((y j).bow (b j) i) (z.bow c i)

lemma issue (exam : H.Exam ω R) (sing : H.CanSing d ω) (hg : 0 < G) (m : Month S) :
    Nonempty (H.Leaflet ω d hg m) := by
  obtain ⟨A,B,fa,fb,k,hk,coins,h⟩ := sing (m.program hg)
  obtain ⟨rates,roll,count,p,q,a,b,c,rap,gen,chor,echo⟩ := h
  choose x y z rx ry rz hits using fun j => Sound.test_lift _ _ _ _ (exam.test j)
  obtain ⟨v,rv,low⟩ := common_rep H.Z z H.z rz
  choose u cash high redo using fun j =>
    (exam.slow j).redeem (y j) (ry j) (coins.y j)
      (rates.mono fun _ h => (h.2.2.2 j).2.1) (gen j)
  refine ⟨{
    A := A
    B := B
    fits_a := fa
    fits_b := fb
    r := ⟨roll,coins.g,k,hk,count⟩
    p := p
    q := q
    x := fun j => ⟨_, rx j, coins.x j, rates.mono fun _ h => (h.2.2.2 j).1⟩
    y := u
    z := ⟨v, rv, coins.z, rates.mono fun _ h => h.2.1⟩
    a := a
    b := b
    c := c
    tie_x := fun j => rates.mono fun _ h => (h.2.2.2 j).2.2.2
    tie_z := rates.mono fun _ h => h.2.2.1
    rapid := rap
    gentle := fun j => by rw [cash]; exact gen j
    redeem := redo
    chorus := chor
    echo := fun j => ?_
  }⟩
  filter_upwards [rates, echo j] with i hi he
  refine ⟨?_, H.send j i, (H.send j i).staram.mono (hits j i) le_rfl (high j i) (low j i), he⟩
  change coins.z i = coins.x j i * (u j).cash i
  rw [cash]
  exact (hi.2.2.2 j).2.2.1


lemma arena (hw : 0 < ω) (exam : H.Exam ω R) (sing : H.CanSing d ω) (hg : 0 < G) :
    Nonempty (Arena (fun k => C k.2) S (season S U) d G R
      (fun j => (H.X j).cost (H.x j)) (fun j => (H.Y j).cost (H.y j)) (H.Z.cost H.z)) := by
  let l := fun m => (issue exam sing hg m).some
  let r : Series S U ω := fun m => (l m).r
  exact ⟨{
    b := fun k => H.b k.2
    L := r.L
    valid := (UFrame.eventually_prod _).mpr
      (.of_forall fun m => exam.valid.and ((r m).labels hw))
    p := fun k => (l k.1).p k.2
    q := fun j k => (l k.1).q j k.2
    fast := fun j k => ((l k.1).x j).reed ((l k.1).a j) k.2
    slow := fun j k => ((l k.1).y j).bow ((l k.1).b j) k.2
    whole := fun k => (l k.1).z.bow (l k.1).c k.2
    fast_bill := fun j =>
      Mic.fast hw (exam.px j) (exam.fast j) exam.valid d hg r
        (fun m => (l m).p) (fun m => (l m).x j) (fun m => (l m).tie_x j)
        (fun m => (l m).a j) (fun m => (l m).A) (fun m => (l m).fits_a j) (fun m => (l m).rapid j)
    slow_bill := fun j =>
      Mic.slow hw (exam.py j) (exam.slow j) hg r
        (fun m => (l m).q j) (fun m => (l m).y j)
        (fun m => (l m).b j) (fun m => (l m).B) (fun m => (l m).fits_b j)
        (fun m => (l m).gentle j) (fun m => (l m).redeem j)
    whole_bill := Mic.whole hw exam.whole d hg r
      (fun m => (l m).p) (fun m => (l m).q) (fun m => (l m).z)
      (fun m => (l m).tie_z) (fun m => (l m).c) (fun m => (l m).chorus)
    echo := fun j => (UFrame.eventually_prod _).mpr (.of_forall fun m => (l m).echo j)
  }⟩

end Cast

omit [Serre.Available.{u}] in
public theorem pressure : Pressure.{u} := by
  unfold Pressure
  intro I C _ _ _ _ _ _ _ _ _ U ι S _ _ _ _ ω d hw n _ _ H R t lo hi tame exam sing
  exact tame rfl (fun j => (exam.fast j).cost_mem (exam.fast j).fee)
    (fun j => (exam.slow j).cost_mem (exam.slow j).fee)
    (exam.whole.cost_mem exam.whole.fee) lo hi
    (fun _ hg => Cast.arena hw exam sing hg)

end OAI.NumberTheory.Langlands.LatticeModifications.Chorale
