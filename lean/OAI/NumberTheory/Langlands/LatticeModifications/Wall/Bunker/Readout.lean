module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.Loom
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.TrimFee

/-!
# Charging masks on a coarse model

A site cost need not be represented on a given model, but might
be readable there (determined by readings on represented fees).
In that case one can charge its positive set on the coarse model.
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
variable {R : Roster} {S : Shape R}
variable {B : Bunker S}
variable {i j : B.I} {f : (B.M i).Transplant (B.M j)}

def Readable (B : Bunker S) (i : B.I) (a : B.Site → ℝ) : Prop :=
  ∀ s t : B.Site, (∀ d, B.fee i d s = B.fee i d t) → a s = a t

variable {a b : B.Site → ℝ}

lemma Readable.above (h : B.Readable i a) (g : B.Below i j) : B.Readable j a :=
  fun s t e => h s t fun d => by
    obtain ⟨d',eq⟩ := g.fee d
    rw [← eq,e]

lemma Has.readable (h : B.Has i a) : B.Readable i a := fun s t e => by rw [← h,e]

lemma Readable.factor (h : B.Readable i a) :
    ∃ u : (B.Fee i → ℝ) → ℝ, ∀ s, u (fun d => B.fee i d s) = a s := by
  classical
  let f := (fun s d => B.fee i d s)
  refine ⟨fun y => if hy : y ∈ Set.range f then a hy.choose else 0,fun s => ?_⟩
  have hy : f s ∈ Set.range f := ⟨s,rfl⟩
  exact (dite_eq_left hy).trans (h _ _ (congrFun hy.choose_spec))

namespace Policy
variable (p : B.Policy) (D : B.Ledger)

def mic (i : B.I) (k : (D.crop i).ι) : B.Site :=
  (p.realize i ((D.crop i).row k)).choose


lemma mic_fee (i : B.I) (d) (k) :
    B.fee i d (p.mic D i k) = B.depth i * ((D.crop i).row k).eval d :=
  (p.realize i ((D.crop i).row k)).choose_spec d

def tolls (i : B.I) (L : B.Line i) (a : B.Site → ℝ) : ℝ :=
  ∑ k, if 0 < a (p.mic D i k) then (D.crop i).load L k else 0

lemma tolls_fee (i : B.I) (L : B.Line i) (d) :
    p.tolls D i L (B.fee i d) = Estate.overhead D i 0 d L := by
  simp only [tolls,p.mic_fee,mul_pos_iff_of_pos_left (p.positive i),
    Estate.overhead,Finset.sum_filter,map_zero]

lemma tolls_total (L : B.Line i) {α : Type} [Fintype α] (g : α → B.Site → ℝ)
    (h : ∀ k, ∃! j, 0 < g j (p.mic D i k)) :
    ∑ j, p.tolls D i L (g j) = (D.crop i).gross L := by
  unfold tolls
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨j,hj,h⟩ := h k
  rw [Finset.sum_eq_single j,ite_eq_left hj]
  · exact fun _ _ ne => ite_eq_right (fun r => ne (h _ r))
  · simp

variable {D}

lemma tolls_move (q : D.Paid) (hf : f ∈ B.moves i j) (L : B.Line i)
    (ha : B.Readable i a) :
    p.tolls D j (EPicR.pull f.map L) a = p.tolls D i L a := by
  obtain ⟨u,hu⟩ := ha.factor
  have h := q.load hf L (fun y => if 0 < u y then 1 else 0)
  simp only [← p.mic_fee,fee_move hf,hu,ite_mul,one_mul,zero_mul] at h
  exact h

lemma mild_still {k L} (ha : B.Jamb i a) (h : Still L (B.side i a))
    (pos : 0 < a (p.mic D i k)) : Farm.Mild ((D.crop i).row k) L := by
  intro x hx
  refine h.weakAt ?_
  have mem : ((D.crop i).row k).center ∈ VDivR.supp (B.rep i a) := by
    rw [← ha.has,p.mic_fee,mul_pos_iff_of_pos_left (p.positive i)] at pos
    exact (Parameter.Touch.center_mem _ (p.day i).good.toRegular ha.eff).mpr pos
  exact hx.mem_closed (ha.eff.closed (p.day i).good.toRegular) mem

lemma tolls_eq (q : D.Paid) (ha : B.Jamb i a) (cov : ∀ s, 0 < b s → 0 < a s)
    {L M : B.Line i} (h : Still (L-M) (B.side i a)) :
    p.tolls D i L b = p.tolls D i M b := by
  refine Finset.sum_congr rfl fun k _ => if_ctx_congr Iff.rfl (fun pos => ?_) (fun _ => rfl)
  have g : Still (M-L) (B.side i a) := neg_sub L M ▸ h.neg
  exact (q.honest i).load_congr (p.mild_still ha h (cov _ pos)) (p.mild_still ha g (cov _ pos))

end Policy


namespace Estate
variable {σ : Type} [Finite σ] {E : B.Estate σ} {D : B.Ledger}

lemma Sound.tolls_tail (s : E.Sound) (q : D.Paid) {x} (w : E.wide x)
    (ha : B.Has i a) (h : E.crown i x a ∈ (B.M i).special.gd.weak)
    (read : B.Readable i b) (mem : b ∈ B.costs) (lo : 0 ≤ b) (hi : b ≤ 1) :
    (E.orchard D).Tail x a b (s.tolls D i (E.crown i x a) b) := by
  have := s.neBot
  obtain ⟨j,⟨f,hf⟩,hb⟩ := ((B.eventually_below i).and (s.eventually_has mem)).exists
  have w' := GD.weak_pull f.map h
  change EPicR.pull f.map (E.crown i x a) ∈ (B.M j).special.gd.weak at w'
  rw [← s.tolls_move q hf _ read,← hb,s.tolls_fee, s.pull_crown hf ha]
  rw [s.pull_crown hf ha] at w'
  let t := s.tail q (d := B.rep j a) (f := B.rep j b) w w' (by rwa [hb]) (by rwa [hb])
  rw [ha.above ⟨f,hf⟩] at t
  exact t

end Estate
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
