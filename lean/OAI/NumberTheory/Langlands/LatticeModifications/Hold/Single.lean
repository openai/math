module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.CacheAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.FairFundAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.OneMark
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Rider.Ready.Pollen
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Kite
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Post.Carve
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.EstateFacts

/-!
Unary payment: seed stays active, tester joins ice.
-/

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Emission Supply PIT Cuisine Flight
open scoped Ac Topology

namespace Hold

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {X Y Z : Face}
variable [Serre.Available.{0}]

variable {c : Rider x U m Y}
namespace Single

def head (g : c.V) : Gate c (c.base g) := ⟨g, aid _⟩

def drill (v : c.V) : Drill c Y where
  stamp := c.t.aux
  bank := v.aux
  point := c.base
  head := head
  link g := kite c.t.batch g.box c.y.box _

variable {v u g : c.V} {w : Qty} {b : ℝ}
lemma good (p : c.Bloom w b v) : (head v).Good :=
  ⟨p.here, (IsoA.refl _).hom_isIso⟩

lemma bloom (p : c.Bloom w b v) {t : ℚ} (tp : 0 < t) (h : (drill v).Cast g (t•w)) :
    c.Bloom (t•w) b g :=
  ⟨h.grown, h.width, sunny_mul p.sunny tp, by
    unfold Ranks
    rw [h.aux]
    exact p.ranks⟩

variable (r : c.Ready)
include r

omit [Serre.Available] in
lemma seam : Seam U (dart (c.t.batch.mul c.y.box) (c.ice Y c.t.aux).box) := by
  apply Seam.dart
  filter_upwards [r.cold.shape] with i h
  rw [← r.mast.mark] at h
  exact ⟨⟨Equiv.prodPUnit _, fun _ => h.symm, fun _ => .refl _⟩⟩

lemma travel [TowKit] (p : c.Bloom w b v) (q : c.Bloom w b u) (z : Wager c Y w) :
    z.wins (head v) ↔ z.wins (head u) := by
  refine r.bridge p q (fun g => z.wins (head g)) ?_
  intro g h a d f vac
  refine z.step (good a) (good d) (a.wave r) (d.wave r)
    (f.legal.width.mono fun _ e => add_le_add_left e _) (c.step f.shoot c.y.box)
    (vac.iso r a.here) f vac ?_
  change c.map f.shoot ≫ₐ aid _ = aid _ ≫ₐ c.map f.shoot
  rw [Mor.aid_seq, Mor.seq_aid]

lemma move {w w'} (q : c.Bloom w' b g)
    (a : (drill v).Cast u w) (f : c.hedge.Arrow u g) :
    ((drill v).exit u).Moves ((drill v).exit g) ((drill v).carry f.shoot) := by
  refine ⟨f, ?_⟩
  change _ ≫ₐ (aid _ ≫ₐ _) = (aid _ ≫ₐ _) ≫ₐ _
  erw [Mor.aid_seq, Mor.aid_seq]
  exact meal_square (r.age.fits (q.wave r)) a.fits (kite_nat (seam r) f.shoot.tape)

lemma run [TowKit] (p : c.Bloom (c.width v) b v) :
    (unary c v b).Runs (drill v) where
  cold := r.cold
  purse := p.ranks
  good := good p
  wave := ⟨_, p.wave r⟩
  lands tp h := by
    let q := bloom p tp h
    let s := q.wave r
    exact ⟨good q, ⟨_, s, .rfl⟩, (kite_seam (seam r)).iso (r.age.fits s) h.fits⟩
  wins {z g} win h := by
    have a : (drill v).Cast g ((1 : ℚ)•c.width v) := by rw [one_smul]; exact h
    have q := bloom p zero_lt_one a
    rw [one_smul] at q
    exact (travel r p q z).mp win
  moves _ tp a d f := move r (bloom p tp d) a f

end Single

public theorem unary_pays [TowKit] [FairFundAPI] (r : c.Ready)
    {v b} (here : c.Here v) (rank : Ranks U v b) :
    (unary c v b).Pays := (Single.run r (here.bloom rank)).pays

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
