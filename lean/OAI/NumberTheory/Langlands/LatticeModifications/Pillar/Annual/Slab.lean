module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual.Bobsled
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Layers
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Signed slab

Remove height cap on conclusions via the inclusive film-limit category
("through-fog", quotient by small ν). There receipt maps become epic,
so any cut equals push-pull. For capped cuts, pull is the ordinary
shelf; hence the signed shelf (by push) agrees with that capped cut.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual

open PIT Supply Pond Fire Filter
open scoped Ac

variable {I σ H : Type} [AddCommGroup H] {M : Machine I} {p : Lamps M}
  {s : Station I} {O : Orchard σ} {q : Annual s p O H}
variable {m : I → Marker}

open Cube

abbrev snowstorm (s : Station I) (p : Lamps M) (m : I → Marker) : Fog I :=
  ⟨s.U,(fun i => (p i).film),s.unit m,pay_station_pos s m⟩

private theorem weak {n A} (e : Scarce s p n m A) : Small s p m A := by
  have h (i) : 0 ≤ (p i).ν (A i) / s.unit m i :=
    div_nonneg (blur_nonneg ..) (pay_station_pos ..).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e h
    (fun i => le_mul_of_one_le_left (h i) (le_add_of_nonneg_left (Nat.cast_nonneg _)))

section

variable [Serre.Available.{0}]

abbrev cloud (s : Station I) (p : Lamps M) (m) :=
  (snowstorm s p m).fuse

variable {X Y : Battery M} {f : Arrow p X Y}

theorem through {U : Cut p X} {W : Cut p Y} (v : q.Ready) (d : Dense s m f)
    (t : Tall s W) (h : q.Touch m (pre f W) U) :
    (cloud s p m).cut W = (cloud s p m).cut (send f U) := by
  obtain ⟨n,l,_⟩ := t
  have epi := ((snowstorm s p m).map_epic_iff f).mpr (weak (d n l))
  have p₀ {a b : Cut p X} (z : q.raw m a b = 0) :
      (cloud s p m).cut a ≤ (cloud s p m).cut b :=
    ((snowstorm s p m).cut_le a b).mpr (ble_of_incl v.toValid (incl_raw.mpr z))
  unfold send
  rw [Fuse.cut_push,← le_antisymm (p₀ h.le) (p₀ h.ge)]
  unfold pre
  rw [Fuse.cut_pull]
  exact (epi.push_pull _).symm

theorem Signed.cloud_eq {A h r} (z : q.Signed h A m r) (v : q.Rink)
    {E} (rank : RankOne M s.U E) {a} (ha : O.Valid a) :
    (cloud s p m).cut (amp (q.polar h A a) E) =
      (cloud s p m).cut (fun i => (q.plate h a).signedWr i (A i) (r i) (E i)) := by
  refine (through v.toReady (z.dense.amplify v.good rank)
    ((z.tall v ha).amplify v.good) ((z.pull v ha).amplify v.good rank)).trans ?_
  apply (snowstorm s p m).cut_congr
  exact v.good.mono fun _ g => (g.bright.wr_push ..).symm
end

variable {n : ℕ}

private theorem change_layer {C : Ac} [Abel C] {X : Vtx n → C}
    {e e' : ∀ u v, Edge u v → Mor (X u) (X v)}
    {A B A' B' : ∀ u, Sb (X u)} {k}
    (h : LayerTest X e A B k) (g : ∀ u v d, e u v d = e' u v d)
    (cuts : ∀ u, k-1 ≤ level u → A u = A' u ∧ B u = B' u) :
    LayerTest X e' A' B' k := by
  have : e = e' := by funext; apply g
  subst e'
  have a (i) (l : k-1 ≤ i) : layerCut X A i = layerCut X A' i :=
    congrArg Sb.prodPi (funext fun u => (cuts u (by rwa [u.2])).1)
  have b (i) (l : k-1 ≤ i) : layerCut X B i = layerCut X B' i :=
    congrArg Sb.prodPi (funext fun u => (cuts u (by rwa [u.2])).2)
  unfold LayerTest demand at h ⊢
  rw [a k (by omega), b (k+1) (by omega)] at h
  refine le_trans h ?_
  cases k with
  | zero => exact (b 0 le_rfl).le
  | succ k => rw [Cube.supply,Cube.supply,a k le_rfl,b (k+1) (by omega)]

private theorem change_gap [Serre.Available.{0}]
    {X : ∀ i, Vtx n → (p i).C}
    {e e' : ∀ i u v, Edge u v → Mor (X i u) (X i v)}
    {A B A' B' : ∀ i u, Sb (X i u)} {k}
    (h : Small s p m (fun i => Cube.gap (X i) (e i) (A i) (B i) k))
    (g : ∀ i u v d, e i u v d = e' i u v d)
    (cuts : ∀ u, k-1 ≤ level u →
      (cloud s p m).cut (fun i => A i u) = (cloud s p m).cut (fun i => A' i u) ∧
      (cloud s p m).cut (fun i => B i u) = (cloud s p m).cut (fun i => B' i u)) :
    Small s p m (fun i => Cube.gap (X i) (e' i) (A' i) (B' i) k) :=
  ((snowstorm s p m).gap_test ..).mp (change_layer
    (((snowstorm s p m).gap_test X e A B k).mpr h)
    (fun _ _ _ => congrArg _ (funext fun _ => g ..)) cuts)

private theorem op_ofStep {Y} {E : Battery M} (f : StepOp Y E) (i A B) :
    f.spin p i A B = (Op.ofStep f).spin p i A B := by
  rw [Op.spin,Op.act]
  change _ = (p i).eye.map ((M.bench i).A.wl _ ((M.bench i).F.map (f.val i)) ≫ₐ _)
  rw [Active.wl_passive,← AF.map_seq]; rfl

private theorem sled_spin {Y : Fin n → I → Tokens} {E : Battery M}
    (f : ∀ j, StepOp (Y j) E) (j i A B) :
    (sled f j).spin p i A B =
      (Band.ops (fun j => Op.ofStep (f j)) j).spin p i A B := by
  rw [op_ofStep]
  cases j using Fin.cases <;> rfl

theorem Rink.slab [Serre.Available.{0}] [Pillar.Kit.{1}]
    {τ} {P : Orchard τ} {R : P.Road O}
    (v : q.Rink) : q.Slab R := by
  intro n T t a h A m r z still Y E f x y play hop k hk
  have w : q.Course T h A x m :=
    ⟨t,a, fun u hu => ⟨⟨_,(z u hu).1⟩,(z u hu).2⟩,still,y,hop⟩
  have rank : RankOne M s.U E := play.mono fun _ g => g.one
  unfold toothSigned
  refine change_gap (w.clean v play hk) (fun _ _ _ _ => sled_spin ..) ?_
  intro u hu
  have e := (z u (le_trans hk hu)).1
  have g := t.room u (le_trans hk hu) 0 T.W le_rfl t.width (by simp)
  rw [show addC (T.a u) 0 = T.a u from funext fun _ => add_zero _] at g
  exact ⟨e.cloud_eq v rank g.tick.valid,e.cloud_eq v rank g.tick'.valid⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual
