module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.StillLine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.SoundLease
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Orchard.Workshop

/-!
# The estate's workshop
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
open Pillar

variable {R : Roster} {S : Shape R}
variable {B : Bunker S}
variable {σ : Type}

namespace Estate
open Orchard.Workshop
variable (E : B.Estate σ)

def crown (i) (x : σ → ℝ) (a : B.Site → ℝ) :=
  E.L i x - B.toll i a

def Quiet (d : B.Site → ℝ) (x : σ → ℝ) (a : B.Site → ℝ) : Prop :=
  ∃ i, B.Jamb i d ∧ B.Has i a ∧ Still (E.crown i x a) (B.side i d)

def Sheltered (d : B.Site → ℝ) (x : σ → ℝ) (a : B.Site → ℝ) : Prop :=
  ∃ i, B.Jamb i d ∧ B.Has i a ∧ B.Calm i d (E.crown i x a)

def Rich (d : B.Site → ℝ) (x : σ → ℝ) (a : B.Site → ℝ) : Prop :=
  ∃ i, B.Jamb i d ∧ B.Has i a ∧ E.crown i x a ∈ (B.M i).special.gd.positive

def loom (D : B.Ledger) : (E.orchard D).Workshop :=
  ⟨B.Latch,E.Quiet,E.Sheltered,E.Rich⟩

variable {E} {i j : B.I} {x y : σ → ℝ} {a b d : B.Site → ℝ}

lemma weak_crown (ha : B.Has i a)
    (h : E.crown i x a ∈ (B.M i).special.gd.weak) : E.weak x a := ⟨_,_,ha,h⟩

namespace Sound
variable (s : E.Sound)
include s

lemma crown_add (ha : B.Has i a) (hb : B.Has i b) (x y) :
    E.crown i (x+y) (a+b) = E.crown i x a + E.crown i y b := by
  rw [crown,map_add,s.toll_add ha hb,add_sub_add_comm]
  rfl

lemma crown_sub (ha : B.Has i a) (hb : B.Has i b) (x y) :
    E.crown i (x-y) (a-b) = E.crown i x a - E.crown i y b := by
  rw [crown,map_sub,s.toll_sub ha hb,sub_sub_sub_comm]
  rfl

lemma crown_plus (ha : B.Has i a) (hb : B.Has i b) (x) :
    E.crown i x (a+b) = E.crown i x a - B.toll i b := by
  rw [crown,s.toll_add ha hb,← sub_sub]
  rfl

lemma crown_fee (i x d) : E.crown i x (B.fee i d) = E.H i x d := by
  unfold crown toll
  rw [s.rep_fee]
  rfl

lemma pull_crown {f} (hf : f ∈ B.moves i j) (ha : B.Has i a) (x) :
    EPicR.pull f.map (E.crown i x a) = E.crown j x a :=
  s.pull_rep hf ha x

lemma eventually_crown (h : E.weak x a) :
    ∀ᶠ i in B.skyfilter, B.Has i a ∧ E.crown i x a ∈ (B.M i).special.gd.weak :=
  s.eventually_weak h

lemma eventually_quiet (h : E.Quiet d x a) :
    ∀ᶠ i in B.skyfilter, B.Jamb i d ∧ B.Has i a ∧ Still (E.crown i x a) (B.side i d) := by
  obtain ⟨i,hd,ha,q⟩ := h
  refine (B.eventually_below i).mono fun j hj =>
    ⟨s.jamb_above hd hj,ha.above hj,?_⟩
  obtain ⟨f,hf⟩ := hj
  rw [s.side_move hd hf, ← s.pull_crown hf ha]
  exact q.pull f.map

lemma eventually_sheltered (h : E.Sheltered d x a) :
    ∀ᶠ i in B.skyfilter, B.Jamb i d ∧ B.Has i a ∧ B.Calm i d (E.crown i x a) := by
  obtain ⟨i,hd,ha,q⟩ := h
  refine (B.eventually_below i).mono fun j hj =>
    ⟨s.jamb_above hd hj,ha.above hj,?_⟩
  obtain ⟨f,hf⟩ := hj
  rw [← s.pull_crown hf ha]
  exact s.calm_pull hf hd q

lemma sheltered_add (h : E.Sheltered d x a) (g : E.weak y b) :
    E.Sheltered d (x+y) (a+b) := by
  have := s.neBot
  obtain ⟨i,⟨hd,ha,wa⟩,hb,wb⟩ :=
    ((s.eventually_sheltered h).and (s.eventually_crown g)).exists
  refine ⟨i,hd,ha.add hb,?_⟩
  rw [s.crown_add ha hb]
  exact fun z hz => add_mem (wa z hz) (GD.mem_weak_iff.mp wb z)

lemma sheltered_finish {k : ℝ} (h : E.Sheltered d x a) (g : E.weak x b)
    (l : a ≤ b) (u : b ≤ a + k • d) :
    E.weak x a := by
  have := s.neBot
  obtain ⟨i,⟨hd,ha,wa⟩,hb,wb⟩ :=
    ((s.eventually_sheltered h).and (s.eventually_crown g)).exists
  refine weak_crown ha (s.calm_discount hd ha hb wa wb l (fun z hz => (l z).antisymm ?_))
  simpa [hz] using u z

lemma rebate {c : ℝ} (hd : B.Latch d) (hc : B.Latch (fun _ => c))
    (h : E.weak x a) (g : E.weak x (a+d)) : E.weak x (a + (d ⊓ fun _ => c)) := by
  have := s.neBot
  obtain ⟨i,⟨hm,hd⟩,⟨ha,wa⟩,_,wd⟩ :=
    (((s.eventually_jamb (s.latch_inf hd hc)).and (s.eventually_jamb hd)).and
      ((s.eventually_crown h).and (s.eventually_crown g))).exists
  refine weak_crown (ha.add hm.has) ?_
  rw [s.crown_plus ha hm.has]
  rw [s.crown_plus ha hd.has] at wd
  exact s.inf_weak hd.has (s.has_const i c) hm.has wd (by rwa [s.toll_const,sub_zero])

lemma quiet_inf (ha : B.Latch a) (hb : B.Latch b) :
    E.Quiet (b - (a ⊓ b)) 0 ((a ⊓ b) - a) := by
  have := s.neBot
  obtain ⟨i,hm,ha,hb⟩ := ((s.eventually_jamb (s.latch_inf ha hb)).and
    ((s.eventually_jamb ha).and (s.eventually_jamb hb))).exists
  have ga := s.jamb_sub ha hm inf_le_left
  have gb := s.jamb_sub hb hm inf_le_right
  refine ⟨i,gb,hm.has.sub ha.has,?_⟩
  rw [crown,map_zero,zero_sub,s.toll_sub hm.has ha.has,neg_sub,← s.toll_sub ha.has hm.has]
  exact s.still_toll gb ga (fun z => by
    change 0 < b z - min (a z) (b z) → ¬0 < a z - min (a z) (b z)
    simp; exact le_of_lt)

variable {D : B.Ledger}

lemma loom_ready [Finite σ] (p : D.Paid)
    (polish : ∀ {d x a} {u ε : ℝ} {n}, E.Rich d x a → 0 < u → 0 < ε → B.dim < n →
      Nonempty ((E.loom D).Polish d x a u ε n))
    (collect : (E.loom D).Collects) :
    (E.loom D).Ready where
  toSound := s.sound p
  gate_mem := Latch.mem
  gate_nonneg := Latch.nonneg
  shade_add _ := s.sheltered_add
  shade_finish _ := s.sheltered_finish
  small h := by
    obtain ⟨c,g,pos,h⟩ := s.small_jamb s.inhabited.some h
    exact ⟨c,g.latch,pos,h.le⟩
  gap_gate ha hb := s.latch_sub hb (s.latch_inf ha hb) inf_le_right
  gap_quiet := s.quiet_inf
  rebate := s.rebate
  rich_of_hot h := by
    obtain ⟨i,d,rfl,h⟩ := h
    exact ⟨_,s.positive i,(s.jamb_depth i).latch,i,s.jamb_depth i,
      B.has_fee i d,by rwa [s.crown_fee]⟩
  polish _ := polish
  collect := collect

end Sound
end Estate
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
