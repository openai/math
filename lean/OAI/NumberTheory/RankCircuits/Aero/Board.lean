module

public import OAI.NumberTheory.RankCircuits.Aero.Rent
public import OAI.NumberTheory.RankCircuits.Aero.Spool

/-! # Compiling Chip extras onto spools -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Inner
open Chip Spectrum Set Filter Topology
variable {S : Scene} {K L : Type} [Field K] [Field L]
  (d : Inner K L) (i : d.State S)
open Spool
variable {R α β : Type} (n : ℕ)

/-- Tap segment. -/
def prong (p : Pair S.Site) (z : Signal R L α) : Rack (d.market i) R α :=
  port (d.price i) (d.heat i p) (route z)

/-- Split segment. -/
def fork (r : R) (s : Split S.Site) (z : Signal R L α) : Rack (d.market i) R α :=
  packet (d.price i) (d.heat i s.B.row) (d.web i s.B) {d.heat i s.lo} r (route z) +
    coin (-d.rentUp i s.B s.lo)

def solder : Extra S R L α → Rack (d.market i) R α
| .tap z p => d.prong i (p n) z
| .split r z s => d.fork i r (s n) z

def solders : Extras S R L α →+ Rack (d.market i) R α where
  toFun t := (t.map (d.solder i n)).sum
  map_zero' := by simp
  map_add' := by simp

/-- Configuration board with extras. -/
def board (c : Config S K α) (t : Extras S R L α) :=
  plant (d.raw i c) + d.solders i n t

variable (c : Config S K α) (t : Extras S R L α)

lemma solders_one (e : Extra S R L α) : d.solders i n {e} = d.solder i n e := by simp [solders]

lemma board_empty : d.board (R:=R) i n c 0 = plant (d.raw i c) := by simp [board]

lemma board_add (x : Config S K α) (w : Extras S R L α) :
    d.board i n (c+x) (t+w) = d.board i n c t + d.board i n x w := by
  simp [board]
  exact add_add_add_comm ..

lemma board_more (x : Config S K α) :
    d.board i n (c+x) t = d.board i n c t + plant (d.raw i x) := by
  rw [board,map_add,map_add,board,add_right_comm]

lemma board_tap (z p) :
    d.board i n c (t + {.tap z p}) = d.board i n c t + d.prong i (p n) z := by
  rw [board,map_add,solders_one,← add_assoc]
  rfl

lemma board_split (r z s) :
    d.board i n c (t + {.split r z s}) = d.board i n c t + d.fork i r (s n) z := by
  rw [board,map_add,solders_one,← add_assoc]
  rfl

lemma solder_pull (f : β → α) (e : Extra S R L α) :
    d.solder i n (e.pull f) = issue (link f) (d.solder i n e) := by
  cases e with
  | tap => rw [Extra.pull,solder,solder,prong,prong,route_pull,issue_port]
  | split => rw [Extra.pull,solder,solder,fork,fork,map_add,issue_coin,route_pull,link_packet]

lemma board_pull [Finite α] [Nonempty α] [Finite β] [Nonempty β] (f : β → α) :
    d.board i n (Config.pull f c) (t.map (Extra.pull f)) = issue (link f) (d.board i n c t) := by
  simp [board,plant_pre,solders,map_multiset_sum,solder_pull]

variable {t}

lemma solder_wound {e : Extra S R L α} {a} (h : e.vars ⊆ a) : Wound a (d.solder i n e) := by
  cases e with
  | tap => exact wound_port (uses_route h)
  | split =>
    rw [Extra.vars,insert_subset_iff] at h
    exact (wound_packet _ _ _ _ (uses_route h.2) h.1).add (wound_coin ..)

lemma board_wound {a} (h : used t ⊆ a) : Wound a (d.board i n c t) := by
  refine (wound_plant ..).add ?_
  induction t using Multiset.induction_on with
  | empty => rw [map_zero]; exact wound_zero _
  | cons e t ih =>
    simp [used] at h
    rw [← Multiset.singleton_add,map_add,solders_one]
    exact (d.solder_wound i n h.1).add (ih (by simpa [used] using h.2))

lemma board_fresh [Finite α] {z : Signal R L α} {r} (hr : r ∉ used t) (hz : r ∉ vars z)
    (s) :
    play (d.board i n c (t + {.split r z s})) =
      play (d.board i n c t + d.fold i (s n) (route z)) := by
  rw [board_split,fork,fold,← add_assoc,← add_assoc,play_coin,play_coin,
    play_packet _ _ _ _ (d.board_wound i n c subset_union_left) (uses_route subset_union_right)
      (by simp [hr,hz])]

variable {z : Signal R L α} {p : Pair S.Site}

lemma stock_prong : Stock (d.prong i p z) := stock_port ..

lemma solder_has {e : Extra S R L α} (h : e.Has n z p) :
    Hand (d.solder i n e) (d.prong i p z) := by
  cases e with
  | tap =>
    obtain ⟨rfl,hf⟩ := h
    exact (stock_port ..).hand.free (stock_port ..).pos (port_fit _ (d.heat_fits i hf) _)
  | split r w s =>
    rw [solder,fork,packet,bank_singleton,prong]
    rcases h with ⟨rfl,q,hq,hf⟩ | ⟨rfl,hf⟩
    · rw [route_variableAt,port_neg]
      refine (Stock.hand (stock_bank ..)).more.more.more.free (stock_port ..).pos ?_
      exact (port_fit _ (d.heat_fits i hf) _).trans (port_le_bank (Finset.mem_image_of_mem _ hq))
    · rw [map_sub,route_variableAt,sub_neg_eq_add]
      exact (stock_port ..).hand.before.more.more.free (stock_port ..).pos (port_fit _ (d.heat_fits i hf) _)

lemma board_has (h : Has t n z p) : Hand (d.board i n c t) (d.prong i p z) := by
  obtain ⟨e,he,h⟩ := h
  obtain ⟨w,rfl⟩ := Multiset.exists_cons_of_mem he
  rw [board, ← Multiset.singleton_add,map_add,solders_one]
  exact (d.solder_has i n h).more.before

lemma board_has_book {A : Book S.Site} (h : HasBook t n z A) :
    Hand (d.board i n c t) (bank (d.price i) (d.web i A) (route z)) := by
  rw [bank_sum]
  refine hand_sum fun p _ => ?_
  rcases p with ⟨p,hp⟩
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  exact d.board_has i n c (h q hq)

variable {m : Sensor K α}

lemma board_sensor :
    d.board i n (c + Config.sensor m) t =
      d.board i n c t +
      (scope (d.price i) (front S i.t m) (rear S i.t m) (route (reading d.σ m)) +
        coin (-d.trim i m)) := by
  rw [board_more,raw_sensor,lens,openSensor,map_add,plant_coin,plant,issue_scope,reading,route_ofFun]
  rfl

lemma board_free_sensor (hm : 0 < m.size) (h : Has t n z (minus S m))
    (g : Has t n (reading d.σ m - z) (plus S m)) :
    d.board i n (c + Config.sensor m) t = d.board i n c t := by
  apply le_antisymm
  · rw [board_sensor]
    refine ((d.board_has i n c h).add (d.board_has i n c g)).take ?_
    rw [coin_move,neg_neg,prong,prong,heat_minus,heat_plus]
    convert! scope_supply (d.price i) (d.low i hm.le) (route z) (route (reading d.σ m - z)) using 2
    rw [map_sub,add_sub_cancel]
  · rw [board_more,raw_sensor]
    have hn : 0 ≤ plant (R:=R) (d.lens i m) := by simpa using plant_le_plant (R:=R) (d.lens_nn i hm.le)
    exact le_add_of_nonneg_right hn
