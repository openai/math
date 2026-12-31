module

public import OAI.NumberTheory.Langlands.LatticeModifications.XPPost
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Illuminated
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ink
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CostGap
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.Length.EGap
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Minted maps from shadows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply

variable {I : Type} {M : Machine I}
  {s : Station I} {R : Region M}
  {b : Batch M.N} {x : Qty}

lemma preserves {K : Kit} {m : Marker} {A B}
    (h : K.Marked A m) (p : Principal A B) : K.Marked B m where
  subset := by
    intro t ht
    obtain ⟨i,-,rfl⟩ := Marker.mem_word.mp ht
    exact p.marks _ (h.subset ht) _ _ rfl
  before := h.before.mono (sdiff_le_sdiff p.subset le_rfl) (by rfl)

def Courses (R : Region M) (i : I) (p : Pkt (M.N i) Grade)
    (f : Mat (M.R i) (M.bench i).A p.shadow p) :=
  let X j := (p.term j).aux
  let B j := word (p.term j)
  let A (j : p.idx) := word (p.shadow.term j)
  let D j := B j \ A j
  ∃ (l : Dial M i p.shadow A X) (r : Dial M i p B X)
    (v : ∀ j, EntryCoin M i (D j)),
    l.Ink r v f ∧ ∀ j, Mint M i (D j) (v j) ∧ (M.bench i).s.Supports (R i) (v j)

lemma stamp_exists (w : Wealth M) (bank : BankZone s.U R) (a : Swarm s x b) :
    ∀ᶠ i in s.U.f, ∃ f, Courses R i (b i) f := by
  obtain ⟨_,_,old⟩ := a.width
  obtain ⟨_,_,new⟩ := a.shadow.width
  filter_upwards [bank, a.principal_shadow, old, new] with i bank pr old new
  let p := b i
  let X j := (p.term j).aux
  let B j := word (p.term j)
  let A (j : p.idx) := word (p.shadow.term j)
  let D j := B j \ A j
  let l : Dial M i p.shadow A X := ⟨Equiv.refl _,fun j => ⟨(new j).1,.refl _⟩⟩
  let r : Dial M i p B X := ⟨Equiv.refl _,fun j => ⟨(old j).1,.refl _⟩⟩
  choose v hv using fun j => mint_bank (M := M) (w i) bank (D j)
  have e (j) : deg (A j) + deg (D j) = deg (B j) := by
    have s : A j ⊆ B j := (pr j).subset
    dsimp only [D]
    rw [← deg_union disjoint_sdiff_self_right,Finset.union_sdiff_of_subset s]
  exact ⟨l.paint r v e,l,r,v,l.ink_paint r v e,hv⟩

lemma Swarm.courier (a : Swarm s x b) (w : Wealth M) (bank : BankZone s.U R)
    (k : ∀ i, M.Mask i) :
    ∃ f : MX M b.shadow b,
      (∀ᶠ i in s.U.f, (f.val i (k i)).Routed) ∧ f.Uses s.U R ∧ Illuminated s (f.tape k) := by
  let f : MX M b.shadow b := fun i _ => Classical.epsilon (Courses R i (b i))
  have hh : ∀ᶠ i in s.U.f, Courses R i (b i) (f.val i (k i)) :=
    (stamp_exists w bank a).mono fun _ => Classical.epsilon_spec
  refine ⟨f,?_,?_,?_⟩
  · filter_upwards [hh] with i h
    obtain ⟨l,r,v,hv,d⟩ := h
    intro j
    obtain ⟨j,rfl⟩ := l.idx.surjective j
    refine ⟨r.idx j,fun z => ?_⟩
    obtain ⟨z,rfl⟩ := r.idx.surjective z
    exact fun h => hv.off (fun e => h (congrArg _ e.symm))
  · filter_upwards [hh] with i h
    obtain ⟨_,_,_,hv,d⟩ := h
    exact fun _ => hv.supports (fun j => (d j).2)
  · obtain ⟨c,hc⟩ := a.markers
    refine ⟨c,?_⟩
    filter_upwards [hc,hh,a.principal_shadow] with i h r p
    obtain ⟨m,j,z⟩ := h
    obtain ⟨l,r,v,hv,d⟩ := r
    exact ⟨(b i).idx, inferInstance, _,_,_,m,_,l,r,v,hv,
      fun n => ⟨(d n).1,(p n).width,preserves (j n).1 (p n), j n⟩, z⟩

namespace Viewer

open Filter
open scoped Topology

variable [Serre.Available.{0}] {v : Viewer M}
    (bal : ∀ i, (v.lamp i).Balanced)
include bal

local notation "Ω" => v.stockpile s

omit [Serre.Available] in
lemma light {X : ∀ i, (v.lamp i).C}
    (h : Thin s v.lamp X) :
    Tendsto (fun i => (Ω).weight i (X i)) s.U.f (𝓝 0) := by
  have t : Tendsto (fun i => len _ (X i)) s.U.f (𝓝 0) :=
    h.congr (fun i => (bal i).value _)
  exact ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal t

lemma vanishes {c} {f : MX M b c} (hp hq)
    (h : (f.tape v.mask).Neutral s v.lamp) :
    (v.counts s hp hq f).IsIso := by
  rw [Mor.isIso_iff, Mor.monic_iff_ker, Mor.epic_iff_range,
    counts, ← (Ω).sub_ker, ← (Ω).sub_range,
    ← (Ω).sub_bot, ← (Ω).sub_top]
  constructor
  · apply le_antisymm
    · rw [ULPlan.sub_le_iff]
      simp only [Length.eGap_bot]
      exact light bal h.1
    · rw [ULPlan.sub_bot]; exact bot_le
  · apply le_antisymm
    · rw [ULPlan.sub_top]; exact le_top
    · rw [ULPlan.sub_le_iff]
      simp only [Length.eGap_top_left]
      exact light bal h.2

open scoped Ac

lemma low (X : (Ω).cat) (S T : ∀ i, Sb (X.rep i))
    (h : Subtle s v.lamp S T) :
    (Ω).sub X S ≤ (Ω).sub X T := by
  rw [ULPlan.sub_le_iff]
  refine (light bal h).congr fun i => ?_
  change (Ω).weight i ((T i).proj.push (S i)).obj =
    (Ω).weight i ((S i).incl ≫ₐ (T i).proj).range.obj
  rw [Mor.range_seq,Sb.range_incl]

lemma posts [Illumination] {B : Kite.Provider M} {P : Plate v.lamp}
    (bank : BankZone s.U R)
    (a : Anchor s v.lamp B)
    (ok : ∀ {b : Batch M.N}, Swarm s x b → (Ω).ok (v.obj b))
    (g : Protected s B x P) :
    v.Posts s R x P := by
  refine ⟨ok,fun sw => ⟨_,sw.forms a.wealth⟩,?_,?_⟩
  · intro p q hp hq f r t hr ht
    rw [counts,parcelCut,← ULPlan.sub_push]
    exact low bal _ _ _ (g.tight hp hq (f.tape v.mask) r t hr ht)
  · intro p hp r hr
    obtain ⟨f,routed,uses,ill⟩ := hp.courier a.wealth bank v.mask
    obtain ⟨n,fills⟩ := Illumination.gild a hp.shadow hp ill
    refine ⟨f,routed,uses,vanishes bal _ _ n,?_⟩
    rw [counts,parcelCut,← ULPlan.sub_push]
    exact le_antisymm
      (low bal _ _ _ (g.tight hp.shadow hp (f.tape v.mask) _ r hp.straight_shadow hr))
      (low bal _ _ _ (fills _ g _ r hp.straight_shadow hr))

end Viewer
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
