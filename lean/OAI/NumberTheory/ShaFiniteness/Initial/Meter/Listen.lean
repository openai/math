module
public import OAI.NumberTheory.EllipticRank.Desk.Album
public import OAI.NumberTheory.ShaFiniteness.Initial.Meter.Receive
public import OAI.NumberTheory.ShaFiniteness.Flags.Pod
public import OAI.NumberTheory.ShaFiniteness.Initial.Screening
public import OAI.NumberTheory.ShaFiniteness.Initial.ShowTheory
public import OAI.NumberTheory.ShaFiniteness.FS.Dense
public import OAI.NumberTheory.ShaFiniteness.Ops.States
public import OAI.NumberTheory.ShaFiniteness.Flags.Dial

/-!
# Meter in the initial FS
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init.Cutting

open OAI.NumberTheory.RankCircuits NSA Stage.Obj OAI.NumberTheory.HeckeWeil.AR Filter
set_option synthInstance.maxSize 4096

variable (u : Cutting)

open OAI.NumberTheory.RankCircuits.XTR
open OAI.NumberTheory.RankCircuits.Square (Album)

abbrev pod (p : Concert) : Pod := ⟨p,u.h⟩

variable {p : Concert} (L : Album u.z p)

def stream (x : (u.pod p).Input) : u.Channel where
  band i := L.side (ifst (x i)) (ifst (isnd (x i))) (isnd (isnd (x i)))
  legal_band := by legal
  good i := L.good ..

theorem unit_stream (x : (u.pod p).Input) (i) :
    (u.stream L x).crop 1 i = (u.pod p).sub L.book (x i) := L.cut ..

theorem wave_stream (g : Gate) (x y : (u.pod p).Input)
    (e : ∀ i, y ((u.pod p).gate g i) = x i) :
    (u.stream L x).Wave (u.stream L y) (Op.gate g) := by
  apply Play.Channel.wave_gate
  intro i
  change ∀ i, y (u.h.move ★(g) i) = x i at e
  dsimp only [stream]
  rw [e]

variable [TapeTheory] [ShowTheory]

abbrev fold : FS u.d := (ShowTheory.dense u.screening).fold

theorem nice (C : u.Channel) : u.fold.Nice (u.received C) :=
  ⟨(ShowTheory.dense u.screening).fine (u.frugal_received C), u.sp_received C⟩

def signalCut (x : (u.pod p).Input) : u.fold.states :=
  ⟨u.received (u.stream L x), (u.nice _).mem_states⟩

private theorem signal_le (g : Gate) (x y : (u.pod p).Input)
    (e : ∀ i, y ((u.pod p).gate g i) = x i) :
    u.fold.motion g (u.signalCut L x) ≤ u.signalCut L y :=
  u.act_received _ _ (u.wave_stream L g x y e) (Op.good_gate _)

def leaves : (u.pod p).Leaves L.book u.fold.states where
  dim_pos := (Play.Channel.unit_dim u.toPlay).symm ▸ zero_lt_one
  action := u.fold.motion
  cheap := u.fold.cheapLattice
  leaf := u.signalCut L
  mem x := u.cheap_received (u.stream L x)
  length x y := by
    rw [u.fold.total_states, one_mul, Play.Channel.unit_dim, div_one]
    have h := u.len_received_inf (u.stream L x) (u.stream L y)
    simp_rw [u.unit_stream] at h
    exact h
  equivariant g x y e := by
    apply le_antisymm (u.signal_le L g x y e)
    have k := (u.fold.motion g).embed.mono
      (u.signal_le L g⁻¹ y x (fun i => by rw [← e, map_inv, HPerm.apply_inv_self]))
    rwa [map_inv, RIso.apply_inv_apply] at k

variable [FlagTheory.{1}]

theorem model (h : (u.pod p).Works.{1}) (L : Album u.z p) :
    ∃ M : Model u.d, M.toFS = u.fold := by
  obtain ⟨m,act,cheap⟩ := h (X := u.fold.State) (u.leaves L)
  refine ⟨⟨u.fold,m,act,?_⟩,rfl⟩
  intro a t
  rw [← m.eval_one]
  exact cheap _ _

end OAI.NumberTheory.ShaFiniteness.Init.Cutting
