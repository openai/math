module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Flute
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Rig.Pile
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Reading
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.ApertureOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.AdjoinPair
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.Score.Concavity
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Choir

/-!
# Static cluster readings

At a physical window, form a simultaneous stack of row ports
with one pitch per axis in a finite cluster. Its opposed debit only
involves the hot cost and a static cooling cost independent of stage.
The price is subadditive splitting the cluster; for a singleton at
its own pitch it's controlled by the corresponding dry bill.
Use also shifted marker-base temperatures.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch

variable {ι : Type} [Fintype ι]

namespace Bank

variable {R : Type} [CommRing R] (b : Bank R ι)

abbrev Sensor₁ := b.Y → b.g.S

def heatOn (s : Set ι) (u : ι → b.Sensor₁) : b.S.Flag b.Label :=
  b.T.tag (b.pile s u) 1

def coolOn (s : Set ι) : b.S.Flag b.Label :=
  b.T.tag (b.pile s 0) (-1)

private abbrev single : Bank R ι := { b with Pane := Unit }
private abbrev test : Rig (⟨pure ()⟩ : UFrame Unit) R ι := ⟨fun _ => b.single⟩
private abbrev patch (u : ι → b.Sensor₁) : ι → b.test.Sensor := fun j _ _ => u j

lemma cool_eq (s : Set ι) (u) :
    b.coolOn s = b.T.tag (b.pile s u) (-1) :=
  congrFun (congrFun (b.test.stack_cold s (b.patch u)).symm ()) ()


lemma heat_empty (u) : b.heatOn ∅ u = 0 :=
  congrFun (congrFun (b.test.stack_empty (b.patch u) 1) ()) ()

lemma cool_empty : b.coolOn ∅ = 0 :=
  congrFun (congrFun (b.test.stack_empty 0 (-1)) ()) ()

lemma heat_cool (s) (u) : b.heatOn s u + b.coolOn s = 0 := by
  rw [heatOn,b.cool_eq s u,Thermal.add_tag,add_neg_cancel,Thermal.tag_zero]

lemma heat_union (u) {s t : Set ι} (h : Disjoint s t) :
    b.heatOn (s ∪ t) u = b.heatOn s u + b.heatOn t u := by
  refine (congrFun (congrFun (b.test.pile_union (b.patch u) h).1 ()) ()).trans ?_
  exact b.T.tag_pair (b.test.apart_pile (b.patch u) (b.patch u) h () ()) 1

lemma cool_union {s t : Set ι} (h : Disjoint s t) :
    b.coolOn (s ∪ t) = b.coolOn s + b.coolOn t := by
  refine (congrFun (congrFun (b.test.pile_union 0 h).2 ()) ()).trans ?_
  exact b.T.tag_pair (b.test.apart_pile 0 0 h () ()) (-1)

def flake (s : Set ι) := b.T.tag (b.g.axes s) (-1)

lemma cool_static (s) :
    b.coolOn s = b.S.run (.right _ _) (b.flake s) := by
  have e := congrArg (fun p => Rig.Pick.tag p (-1) () ()) (b.test.pile_zero s)
  unfold flake
  rw [Thermal.run_tag]
  exact e

end Bank


variable {E : Type} [Field E] [NumberField E]
  {m : Modem E} {s : Scale}

namespace Flute

variable (f : Flute m s ι)

abbrev CaseFlag := f.g.S.Flag f.Case

def frost (a : Set ι) : f.CaseFlag :=
  f.g.S.run (.left _ _) (f.b.flake a)

def freeze (a : Set ι) (t : ℝ) : f.CaseFlag := f.bath + (f.frost a).scale t

lemma frost_lift (a) :
    f.mount (f.b.coolOn a) = f.g.S.run (.right _ _) (f.frost a) := by
  rw [Bank.cool_static, frost,mount]
  simp [←Rack.run_trans,plug]

def water (a : Set ι) := f.T.mass (f.b.g.Mark a)

lemma frost_hum (a) : Hum (f.frost a) (f.water a) := by
  simpa only [frost,water,Bank.flake,neg_sq,one_pow,one_mul]
    using (f.T.hum_tag (f.b.g.axes a) (-1)).run (.left _ f.pad)

lemma freeze_zero (a) : f.freeze a 0 = f.bath := by simp [freeze, ←Score2.dilate_eq]

lemma freeze_dist (a) {t} (ht : 0 ≤ t) :
    dist (f.freeze a t) f.bath = t * √(f.water a) := by
  rw [← (f.frost_hum a).dist_sq,Real.sqrt_sq dist_nonneg]
  simpa [freeze, ← Score2.dilate_eq,Score2.coneAdd_eq,abs_of_nonneg ht]
    using dist_coneAdd_flow f.bath (f.frost a) ht le_rfl

variable (C : f.CaseFlag) (a : Set ι) (d : ι → ℤ)

def part (τ : Ray f.g) (k : ι) : f.b.Sensor₁ := f.f.row (τ (d k))

abbrev cluster : Reading f.g f.a.A where
  B := f.Case
  D := C
  hot τ := f.mount (f.b.heatOn a (f.part d τ))
  cold _ := f.mount (f.b.coolOn a)

lemma cluster_opp : (f.cluster C a d).Opposed := by
  intro τ
  simp [cluster, mount, ← Rack.run_add]
  rw [Bank.heat_cool,Rack.run_zero]

lemma hot_hum (τ) : Hum ((f.cluster C a d).hot τ) (f.water a) := by
  simpa [cluster, mount,Bank.heatOn,water] using
    (f.T.hum_tag (f.b.pile a (f.part d τ)) 1).run f.plug

lemma cold_hum (τ) : Hum ((f.cluster C a d).cold τ) (f.water a) := by
  simp only [cluster,f.frost_lift]
  exact (f.frost_hum a).run _

lemma heat_one [DecidableEq ι] (τ k) :
    f.b.heatOn {k} (f.part d τ) = f.toot k .low (τ (d k)) :=
  (congrFun (congrFun (f.b.test.stack_singleton (f.b.patch (f.part d τ)) k) ()) ()).trans
    (f.row k (fun _ => τ (d k)) ())

lemma cool_one [DecidableEq ι] (k) :
    f.b.coolOn {k} = f.ice k .low :=
  congrFun (congrFun (f.b.test.stack_axis k (-1)) ()) ()


end Flute

section
open Pitch.Stage
variable {S : Static} {π : Type} [Fintype π] {A B : Alphabet}
    {X : Stage S π A} (h : X.Sound) (o : X.rank = 1) (C : S.Flag B)
    (F G : π → S.Flag (A.prod B))

include h

theorem cost_zero : X.cost C (fun _ => 0) = 0 := by
  simp [cost,h.draw_zero]

theorem cost_add :
    X.cost C (fun i => F i + G i) ≤ X.cost C F + X.cost C G := by
  simp only [cost, h.draw_add, ←neg_add, neg_le_neg_iff]
  simp only [Score.pair_comm (X.base C).toScore]
  exact Score.pair_add_le (X.draw F).l2 (X.draw G).l2 (X.base C).l2

include o

theorem cost_static {Z : S.Flag B} (hz : Z.mean = 0) :
    X.cost C (fun _ => S.run (.right _ _) Z) = -C.pair Z := by
  rw [cost,h.draw_const,Screen.play_run,← Screen.zero_adjoin,
    base, Screen.pair_adjoin,o,hz]
  simp


theorem cost_shift {v} (hv : 0 ≤ v) (hum : ∀ i, Hum (F i) v) (D) :
    X.cost C F ≤ X.cost D F + dist C D * √v := by
  have a := (abs_le.mp (abs_pairing_sub_le (X.base D) (X.base C) (X.draw F))).2
  have e : dist (X.draw F) 0 = √v :=
    (Real.sqrt_sq dist_nonneg).symm.trans (congrArg Real.sqrt (draw_hum h o hv hum).dist_sq)
  rw [Score2.pairing_eq,Score2.pairing_eq,e,dist_comm,
    base,base,Screen.dist_adjoin_right,o,one_mul] at a
  unfold cost base
  linarith

end


namespace Flute
variable {f : Flute m s ι} {b : Box} {p : Nat.Primes}
  {w : Aperture f.g b} (h : w.Sound p) (C : f.CaseFlag) (d : ι → ℤ)

abbrev charge (f : Flute m s ι) (C) (a) (d) :=
  (f.cluster C a d).price (b:=b) f.a.y

omit [Fintype ι] in
private lemma stage_sound (h : w.Sound p) : (w.stage f.a.y).Sound := h.sound
omit [Fintype ι] in
private lemma stage_rank (h : w.Sound p) : (w.stage f.a.y).rank = 1 := h.rank

include h

lemma charge_static (a l) :
    f.charge C a d w l =
      (w.stage f.a.y).cost C ((f.cluster C a d).hot ∘ w.rays l) - C.pair (f.frost a) := by
  simp only [charge,Reading.price,sub_eq_add_neg,cluster,Function.comp_def,f.frost_lift]
  rw [cost_static (stage_sound h) (stage_rank h) _ (f.frost_hum a).mean]

lemma charge_empty (l) : f.charge C ∅ d w l = 0 := by
  simp [charge,Reading.price,cluster,Function.comp_def,Bank.heat_empty,
    Bank.cool_empty,mount, cost_zero (stage_sound h)]


lemma charge_union {a a'} (e : Disjoint a a') (l) :
    f.charge C (a ∪ a') d w l ≤ f.charge C a d w l + f.charge C a' d w l := by
  simp only [charge,Reading.price,cluster,Function.comp_def,Bank.heat_union _ _ e,
    Bank.cool_union _ e,mount,Rack.run_add]
  refine le_trans (add_le_add (cost_add (stage_sound h) ..)
    (cost_add (stage_sound h) ..)) ?_
  exact (add_add_add_comm ..).le

lemma charge_shift (a l D) :
    f.charge C a d w l ≤ f.charge D a d w l + 2 * (dist C D * √(f.water a)) := by
  have v : 0 ≤ f.water a := f.T.mass_nonneg _
  refine le_trans (add_le_add
    (cost_shift (stage_sound h) (stage_rank h) C ((f.cluster C a d).hot ∘ w.rays l)
      v (fun _ => f.hot_hum ..) D)
    (cost_shift (stage_sound h) (stage_rank h) C ((f.cluster C a d).cold ∘ w.rays l)
      v (fun _ => f.cold_hum ..) D)) ?_
  rw [add_add_add_comm, two_mul]
  exact le_rfl


lemma charge_slot [DecidableEq ι] (v : f.g.F.SlotLaw) (k) :
    f.charge f.bath {k} d w (d k) ≤ f.bill .low b := by
  have r : (f.low b).Sound := f.g.scene_sound v _
  simp only [charge,Reading.price,cluster,Function.comp_def,f.heat_one,
    f.cool_one,w.rays_self]
  refine le_trans (add_le_add
    (h.cost v _ _ (fun i => f.mount (f.toot k .low i)))
    (h.cost v _ _ (fun _ => f.mount (f.ice k .low)))) ?_
  rw [← (f.echo k r .low).1]
  change (f.low b).cost _ _ + (f.low b).cost _ _ ≤ _
  rw [Stage.cost,Stage.cost,r.draw_const,debit,sub_eq_add_neg]

end Flute
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
