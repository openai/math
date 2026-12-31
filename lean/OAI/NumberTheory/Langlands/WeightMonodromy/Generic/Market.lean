module

public import OAI.NumberTheory.Langlands.Panel.Access
public import OAI.NumberTheory.Langlands.Represent
import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Assign
import OAI.NumberTheory.Langlands.LayoutBipro
import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.Split.SplitLength

/-!
# From rank bounds to campaigns

Each low has a market of edges to a disjoint union of partners, each
partner alone covering the low. Applying the mixer law for arbitrary
collections of edges, we may also repartition into new mixtures to
form campaign options. Edges in this proof are actual subobjects,
packing via a morphism.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open Panel Incidence Finset
open scoped Ac Classical

variable {C : Ac.{0}} [Abel C] [Measured C] {X : C}

private theorem blocks {ι : Type} [Fintype ι] (V : ι → Sb X) :
    ∃ L : Layout X ι, L.Offers V ∧ L.Supported V ∧
      (∀ i, (len C).sb (L.split.block i) = (len C).sb (V i)) ∧
      L.defect (len C) = (∑ i, (len C).sb (V i)) + (len C) X -
        2 * (len C).sb (univ.sup V) := by
  let A (i) := (V i).obj
  let f : Mor (bipro A) X := bipro.desc fun i => (V i).incl
  let L : Layout X ι := ⟨_, bipro.split A, f.asRel⟩
  have b (i) : L.split.block i = (bipro.incl A i).range := bipro.split_block ..
  have push (i) : f.push (L.split.block i) = V i := by
    rw [b,← Mor.range_seq,bipro.incl_desc,Sb.range_incl]
  have rep : L.Represents V := by
    refine ⟨fun i x hx => ⟨f x, ?_, rfl⟩, ?_⟩
    · rw [← push]
      exact ⟨x,hx,rfl⟩
    · intro i x hx
      rw [← push] at hx
      exact hx
  have lenEq (i) : (len C).sb (L.split.block i) = (len C).sb (V i) := by
    rw [b, ← Length.rk, (len C).rk_monic (bipro.incl_monic ..)]
    rfl
  refine ⟨L,⟨f,rfl,push⟩,rep.supported,lenEq,?_⟩
  have noise : L.pack.mulVal = ⊥ := by simp [L]
  have mass := Split.len_part_finset (len C) L.split univ
  simp only [coe_univ, Split.part_univ, Length.sb_top,lenEq] at mass
  rw [Layout.defect,RelA.defect,RelA.rank,rep.range,noise,mass]
  simp

variable {J H I : Type} [Fintype J] [Fintype H] [Fintype I]

@[expose] public section

/-- Data shared by the markets at each of several lows. -/
structure Partners (X : C) (J H : Type) where
  ε : ℝ
  slice : H → J
  high : J → H → Sb X

structure Partners.Sound (s : Partners X J H) : Prop where
  pos : 0 ≤ s.ε
  balance (j) : ∃ m, Balanced (len C).sb (s.high j) m s.ε

structure Market (s : Partners X J H) (I : Type) where
  low : I → Sb X
  goods : I → H → Sb X
  quota : I → ℝ
  weight : I → H → ℝ

variable {s : Partners X J H}

namespace Market

variable (r : Market s I)

def stock (i : I) (B : Finset H) := ∑ h ∈ B, r.weight i h

structure Good : Prop extends s.Sound where
  low : Balanced (len C).sb r.low r.quota s.ε
  total : ∑ i, r.quota i = 1
  share (i j) : |r.stock i (univ.filter (s.slice · = j)) - r.quota i| ≤ s.ε * r.quota i
  tiny (i h) : r.weight i h ≤ s.ε * r.quota i
  left (i h) : r.goods i h ≤ r.low i
  right (i h) : r.goods i h ≤ s.high (s.slice h) h
  cap (i h) : (len C).sb (r.goods i h) ≤ r.weight i h
  mixer (B : I → Finset H) :
    |(len C).sb (univ.sup fun i => (B i).sup (r.goods i)) -
      ∑ i, min (r.quota i) (r.stock i (B i))| ≤ s.ε

/-- Sufficient supply of edges with requested property at each low vertex. -/
def Rich (P : I → H → Prop) : Prop :=
  ∀ i, ∃ B, (∀ h ∈ B, P i h) ∧ r.quota i ≤ r.stock i B

def val (B : I → Finset H) (e : I × H) :=
  if e.2 ∈ B e.1 then r.goods e.1 e.2 else ⊥

structure Lot (B : I → Finset H) (L : Layout X (I × H)) : Prop where
  offers : L.Offers (r.val B)
  supported : L.Supported (r.val B)
  size (e) : (len C).sb (L.split.block e) = (len C).sb (r.val B e)
  defect : L.defect (len C) ≤ 20*s.ε

abbrev own (s : Partners X J H) (I : Type) (j : J) (_ : I) :=
  univ.filter (s.slice · = j)

structure Factory where
  good : r.Good
  target : Layout X I
  presents : Presents (len C) target r.low r.quota s.ε
  src : J → Layout X (I × H)
  lot (j) : r.Lot (own s I j) (src j)

variable {r} in
def Factory.campaign [LinearOrder I] (f : r.Factory) : Campaign X :=
  ⟨I,H,J,f.target,f.src,200*s.ε⟩

end Market

end

namespace Market

variable {s : Partners X J H} {r : Market s I}

namespace Good

variable (g : r.Good)
include g
section
omit [Fintype J]

public theorem length : |len C X - 1| ≤ s.ε := by
  simpa [g.total,abs_sub_comm] using g.low.total

private theorem nonneg (i h) : 0 ≤ r.weight i h :=
  le_trans ((len C).nonneg _) (g.cap i h)

private theorem install {B : I → Finset H}
    (hb : ∀ i, |r.stock i (B i) - r.quota i| ≤ 4*(s.ε*r.quota i)) :
    ∃ L, r.Lot B L := by
  obtain ⟨L,o,sup,siz,d⟩ := blocks (r.val B)
  refine ⟨L,o,sup,siz,?_⟩
  rw [d]
  have upper : ∑ e, (len C).sb (r.val B e) ≤ 1 + 4*s.ε := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ i, r.stock i (B i) := by
        apply sum_le_sum
        intro i _
        rw [stock, ← univ_inter (B i), ← filter_mem_eq_inter, sum_filter]
        apply sum_le_sum
        intro h _
        by_cases hh : h ∈ B i
        · simpa [val,hh] using g.cap i h
        · simp [val,hh]
      _ ≤ ∑ i, (r.quota i + 4*(s.ε*r.quota i)) :=
        sum_le_sum fun i _ => by linarith [(abs_le.mp (hb i)).2]
      _ = _ := by simp [sum_add_distrib, ←mul_sum,g.total]
  have lower : 1 - 4*s.ε ≤ ∑ i, min (r.quota i) (r.stock i (B i)) := by
    calc
      _ = ∑ i, (r.quota i - 4*(s.ε*r.quota i)) := by simp [sum_sub_distrib, ←mul_sum,g.total]
      _ ≤ _ := sum_le_sum fun i _ =>
        le_min (by have := g.pos; have := g.low.nonneg i; apply sub_le_self; positivity)
          (by linarith [(abs_le.mp (hb i)).1])
  have le : (univ.sup fun i => (B i).sup (r.goods i)) ≤ univ.sup (r.val B) := by
    refine Finset.sup_le fun i _ => Finset.sup_le fun h hh => ?_
    simpa [val,hh] using le_sup (f:=r.val B) (mem_univ (i,h))
  linarith [(len C).sb_mono le, (abs_le.mp g.length).2, (abs_le.mp (g.mixer B)).1,g.pos]

public theorem factory : Nonempty r.Factory := by
  obtain ⟨L,hL⟩ := g.low.exists_layout
  have lots (j : J) : ∃ X, r.Lot (own s I j) X := g.install (fun i => (g.share i j).trans
    (by linarith [mul_nonneg g.pos (g.low.nonneg i)]))
  choose src hs using lots
  exact ⟨⟨g,L,hL,src,hs⟩⟩

end

private theorem total_stock (i : I) :
    |∑ h, r.weight i h - (Fintype.card J : ℝ)*r.quota i| ≤
      Fintype.card J * (s.ε*r.quota i) := by
  have add : ∑ j, r.stock i (own s I j i) = ∑ h, r.weight i h := by
    simp only [stock,own,sum_filter]
    rw [sum_comm]
    simp
  rw [← add, ← card_univ, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun j _ => g.share i j

end Good

namespace Factory

variable (f : r.Factory)

section
omit [Fintype J]

include f in
private theorem used {L : Layout X (I × H)} {B : I → Finset H} (l : r.Lot B L)
    (i h) (pos : 0 < len C (L.split.block (i,h)).obj) :
    h ∈ B i ∧ 0 < r.weight i h := by
  change 0 < (len C).sb _ at pos
  rw [l.size] at pos
  by_cases hh : h ∈ B i
  · exact ⟨hh, lt_of_lt_of_le (by simpa [val,hh] using pos) (f.good.cap i h)⟩
  · simp [val,hh] at pos

private theorem refineLot {L : Layout X (I × H)} {B : I → Finset H}
    (l : r.Lot B L) :
    L.Refines (len C) f.target Prod.fst (200*s.ε) := by
  refine l.supported.refines f.presents.represents ?_
    (by linarith [l.defect,f.presents.defect,f.good.pos])
  rintro ⟨i,h⟩
  rw [val]
  split
  · exact f.good.left ..
  · exact bot_le

private theorem def_src (j) : (f.src j).defect (len C) ≤ 200*s.ε :=
  (f.lot j).defect.trans (by linarith [f.good.pos])

private theorem support (j) : ((f.src j).map Prod.snd).Supported (s.high j) := by
  refine (f.lot j).supported.map _ ?_
  rintro ⟨i,h⟩
  rw [val]
  split
  · rename_i hv
    rw [← (mem_filter.mp hv).2]
    exact f.good.right ..
  · exact bot_le

end

variable [LinearOrder I]

public theorem valid : f.campaign.Good :=
  ⟨mul_nonneg (by norm_num) f.good.pos,
    f.presents.defect.trans (show _ ≤ 200*s.ε by linarith [f.good.pos]),
    f.def_src, fun j => f.refineLot (f.lot j)⟩

/-- A different low gives access through the same partners. -/
public theorem access {I' : Type} [Fintype I'] {r' : Market s I'} (g : r'.Factory)
    {P : I' → H → Prop} (h : ∀ i h, 0 < r'.weight i h → P i h) :
    f.campaign.Access g.target P := by
  refine ⟨g.presents.defect.trans (show _ ≤ 200*s.ε by linarith [f.good.pos]),fun j =>
    ⟨I' × H, inferInstance,g.src j,Prod.fst,Prod.snd,g.def_src j,g.refineLot (g.lot j),?_,?_⟩⟩
  · obtain ⟨m,b⟩ := f.good.balance j
    apply b.aligns (g.support j) (f.support j)
    change 2 * ((g.src j).defect _ + (f.src j).defect _) + 56*s.ε ≤ 200*s.ε
    linarith [(g.lot j).defect,(f.lot j).defect,f.good.pos]
  · rintro ⟨i,k⟩ pos
    exact h i k (g.used (g.lot j) i k pos).2

public theorem option (hj : Nontrivial J)
    {P : I → H → Prop} (h : r.Rich P) :
    ∃ L : Layout X (I × H), f.campaign.Option L ∧
      ∀ i h, 0 < len C (L.split.block (i,h)).obj → P i h := by
  obtain ⟨z⟩ := (inferInstance : Nonempty J)
  choose B bh bw using h
  choose w win bill using fun i =>
    assign z (exists_ne z) (f.good.nonneg i) (f.good.tiny i)
      (mul_nonneg f.good.pos (f.good.low.nonneg i)) (f.good.low.nonneg i) (bw i)
      (f.good.total_stock i)
  let D (j : J) (i : I) := univ.filter (w i · = j)
  choose N lot using fun j => f.good.install (B:=D j) (fun i => bill i j)
  refine ⟨N z, ⟨?_,f.refineLot (lot z)⟩, ?_⟩
  · let V (j) := r.val (own s I j)
    let σ (e : I × H) := Equiv.swap (w e.1 e.2) (s.slice e.2)
    refine ⟨V,σ,N,z,rfl,fun j => (f.lot j).offers,?_,fun j =>
      (lot j).defect.trans (show _ ≤ 200*s.ε by linarith [f.good.pos])⟩
    intro j
    have eq : (fun e => V (σ e j) e) = r.val (D j) := by
      funext ⟨i,k⟩
      have ei : (s.slice k = σ (i,k) j) ↔ (w i k = j) := by
        rw [← (σ (i,k)).injective.eq_iff (a:=w i k) (b:=j)]
        simp [σ]
      simp [V,D,val,own,ei]
    exact eq.symm ▸ (lot j).offers
  · intro i k pos
    exact bh i k (win i k (mem_filter.mp (f.used (lot z) i k pos).1).2)

end Factory
end Market
end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
