module

public import OAI.NumberTheory.Langlands.Low.Spires.Ladder
public import OAI.NumberTheory.Langlands.Low.Link.Release
import OAI.NumberTheory.Langlands.UFrame.BrewDist

/-!
# The passive limit cuts satisfy the spectator law

This concludes the proof of `ChurchAPI`; use `Low.Spires.api`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low.Spires

open scoped Ac
open Filter
open scoped Topology

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew]
  [LocalLimitsKit.{0,0}]
  {I : Type} (U : UFrame I) {B : I → Cloud} [∀ i, (B i).Central]
  {u : I → Units} (A : ∀ i, System (B i) (u i))

variable {X : (U.brew B).N} {d : ℝ}

local notation "R" => recipe U A
local notation "F" => zoom U A
local notation "W" => eval F
local notation "S" => stitch U A

local notation "G" => U.brew B
local notation "J" => Wires.eval (Cloud.W G) d

variable (hd : 0 < d)

omit [Wires.ExtensionKit] [LocalLimitsKit] [(i : I) → (B i).Central] in
private theorem moves : Function.Surjective (U.bmove B) :=
  U.cls_surjective

local notation "mv" => Wires.Running.moveSb (Cloud.R G)

theorem free (p : Sb (W d X)) :
    ((G).R.controller d).Supports ⊥ (put U A hd p) := by
  intro m n h
  change mv m _ = mv n _
  obtain ⟨m, rfl⟩ := moves U m
  obtain ⟨n, rfl⟩ := moves U n
  obtain ⟨s, rfl⟩ := onto U A p
  rw [put_stitch, place, ← U.bsub_move, ← U.bsub_move]
  apply U.bsub_congr_ae
  refine ((U.store_agree (fun i => (B i).S) (fun _ => ⊥) m n).mp h).mono fun i hi => ?_
  exact ((A i).light.link hd).free (s i) hi

theorem replica (a : Sb (J X)) {m n} (h : Disjoint ((G).S.act m ⊤) ((G).S.act n ⊤)) :
    ∃ p, dist a (put U A hd p) ≤ dist (mv m a) (mv n a) := by
  obtain ⟨m, rfl⟩ := moves U m
  obtain ⟨n, rfl⟩ := moves U n
  obtain ⟨b, rfl⟩ := U.bsub_surjective B d X a
  have k : ∀ᶠ i in U.f, Disjoint ((B i).S.act (m i) ⊤) ((B i).S.act (n i) ⊤) :=
    (U.cls_disjoint _ _).mp h
  have k' : ∀ᶠ i in U.f, ∃ p, dist (b i) ((A i).light.cut hd p) ≤
      dist ((B i).R.moveSb (m i) (b i)) ((B i).R.moveSb (n i) (b i)) :=
    k.mono fun i hi => ((A i).light.link hd).replica (b i) hi
  obtain ⟨p, hp⟩ := U.eventually_exists.mp k'
  refine ⟨S p, ?_⟩
  rw [put_stitch, place, ← U.bsub_move, ← U.bsub_move]
  simp only [Sb.dist_eq] at hp ⊢
  exact le_of_tendsto_of_tendsto (U.bsub_dist B d X _ _) (U.bsub_dist B d X _ _) hp

def link : Link (port F hd) ((G).R.port hd) ((G).R.controller d) where
  e := emb U A hd
  free := free U A hd
  replica := replica U A hd

def light : Candle G F where
  link := link U A
  down_push hc h := down_push U A _ hc h
  down_pull hc h := down_pull U A _ hc h
  map_tau := map_tau U A
  product hd := (link U A hd).product (H := gadget F hd)

variable [WindowLimitsKit.{0,0}]

def church : Church U A where
  C := (R).cat
  «F» := F
  light := light U A
  stitch := stitch U A
  onto := onto U A
  cut_stitch := put_stitch U A
  tail := tail U A
  complete := inferInstance
  stitch_len := stitch_len U A
  stitch_top := stitch_top U A
  stitch_bot := stitch_bot U A
  stitch_sup := stitch_sup U A
  stitch_inf := stitch_inf U A
  stitch_box := stitch_box U A
  stitch_dualBox := stitch_dualBox U A
  stitch_push := stitch_push U A
  stitch_up_push := stitch_up_push U A
  stitch_down_push := stitch_down_push U A
  stitch_pull := stitch_pull U A
  stitch_up_pull := stitch_up_pull U A
  stitch_down_pull := stitch_down_pull U A

theorem api : ChurchAPI where
  exists_church U _ _ _ A := ⟨church U A⟩

end OAI.NumberTheory.Langlands.Low.Spires
