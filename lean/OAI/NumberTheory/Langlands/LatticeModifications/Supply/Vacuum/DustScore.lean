module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Liftable

/-!
# Coupling peels against old dust
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


section bits
variable {α : Type} [DecidableEq α] {H G : Finset α}

def mix (s : Bits H) (t : Bits G) : Bits (H ∪ G) :=
  ⟨s.val ∪ t.val,mem_powerset.mpr (union_subset_union s.sub t.sub)⟩

lemma mix_res (u : Bits (H ∪ G)) : mix (u.res H) (u.res G) = u := by
  apply Subtype.ext; simp only [mix,Bits.res]
  rw [←inter_union_distrib_left,inter_eq_left.mpr u.sub]

def mixL (h : Disjoint H G) (p : Pair H) (t : Bits G) : Pair (H ∪ G) :=
  ⟨p.j,mix p.lo t,mix p.hi t, by
    constructor
    · intro m
      exact (mem_union.mp m).elim p.mates.notMem (fun y => disjoint_left.mp h p.mates.mem (t.sub y))
    · simp [mix,←p.mates.eq]⟩

def mixR (h : Disjoint H G) (s : Bits H) (p : Pair G) : Pair (H ∪ G) :=
  ⟨p.j,mix s p.lo,mix s p.hi, by
    constructor
    · intro m
      exact (mem_union.mp m).elim (fun y => disjoint_left.mp h (s.sub y) p.mates.mem) p.mates.notMem
    · simp [mix,←p.mates.eq]⟩

end bits


open scoped Ac

variable {N : Ac.{0}} [Tensor N] {F X Y X' Y' i : Badges} {H J : Finset Badges}
  {d : Cell Badge} {c : Cost N} {w : Weave N Badge}


abbrev dustBoard (X : Badges) (H : Finset Badges) (d : Cell Badge) : Scoreboard (Bits H) (Pair H) where
  X _ := X
  Y e := X ∪ e.j
  X' _ := X ∪ d.A
  Y' e := X ∪ d.A ∪ e.j
  src := Pair.src
  inc e _ := e.j
  idx _ b := b

lemma Liftable.plays (h : Liftable F X H d) : (dustBoard X H d).Plays F d H where
  x _ := h.start
  y e := h.vertex e.mates.mem
  cat e _ := ⟨h.dis_X e.mates.mem,rfl⟩
  inc e _ := e.mates.mem

lemma loss_reindex (m : c.Meter) {B S T : Type} [Finite B] [Finite S] [Finite T]
    (A : N) (k : S → T → B) (h : ∀ b, ∃ s t, k s t = b) :
    c.loss (bipro.lift fun s => bipro.lift fun t => bipro.proj (fun _ => A) (k s t)) = 0 := by
  choose s t e using h
  rw [Cost.loss,m.split_mono (g:=bipro.lift (fun b => bipro.proj _ (s b) ≫ₐ bipro.proj _ (t b)))]
  · simp
  · refine bipro.ext_in fun b => ?_
    rw [Mor.seq_assoc,bipro.lift_proj,←Mor.seq_assoc,bipro.lift_proj,bipro.lift_proj,e,Mor.aid_seq]

lemma Echo.dust (echo : Echo F c w) (st : Stock F c w)
    {a d b : Cell Badge} (h : Liftable F a.A a.G d) (j : Join a d b)
    (u : Spigot (w.v d)) (rank : c.rank u.carrier = 1) :
    null w c b - null w c a ≤
      Fintype.card (Bits a.G) * gain w c d a.A +
        ∑ e : Pair a.G, c.loss (w.gate (a.A ∪ e.j) d u) := by
  have e : b = ⟨a.A ∪ d.A,a.G ∪ d.G⟩ := by rw [j.base.eq,j.dust.eq]
  subst b
  let p := w.cell ⟨a.A ∪ d.A,a.G ∪ d.G⟩
  let Y := w.term (a.A ∪ d.A) (a.G ∪ d.G)
  have k := Scoreboard.coupled st echo h.compat h.plays u rank p.d
    (fun s t => bipro.proj (fun _ => Y) (mix s t))
    (fun s z => problem_via p (mixR h.grains s z))
    (fun e => problem_via p (mixL h.grains e (Bits.top d.G)))
  erw [loss_reindex st.workshop.toMeter _ mix (fun b => ⟨_,_,mix_res b⟩),add_zero] at k
  rw [sub_le_iff_le_add',←add_assoc]
  simpa only [dustBoard,sum_const,card_univ,nsmul_eq_mul] using! k


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
