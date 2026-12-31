module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Pulse

/-! # The row expansion of a correspondence

Cutting the relative expansion to a source fixed point yields the actual expansion
on the endpoint fiber, not just the one in the target chain set.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fix
open AG Space Step

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {K : Type 1} [Field K]
  [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]
  {u v w : List (Step n E)}

open Corr

namespace Rail


def Row (a : Idxs u) (v : List (Step n E)) :=
  {b : Idxs v // a.wt = b.wt}

instance (a : Idxs u) : Fintype (Row a v) := by classical unfold Row; infer_instance

def Row.embed (a : Idxs u) : Row a v ↪ Matches u v :=
  ⟨fun b => ⟨(a,b.val),b.property⟩,
    fun _ _ e => Subtype.ext (congrArg (fun z => z.val.2) e)⟩

variable (p k) in
abbrev windowSeat (a : Idxs u) (b : Row a v) := pairSeat p k (Row.embed a b)

variable [CorrMatrix p k n E] (H : Rail p k n E K)

/-- Coefficients for row expansion as opposed to pair expansion. -/
def code (α : Corr p k u v) (a : Idxs u) (b : Idxs v) :=
  H.rates α a b * H.price a

omit [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E] [CorrMatrix p k n E] in
lemma west_square : IsPullback (foyer p k u v) (west ..) (pair.fst ..)
    (pb.fst (chain.src ..) (input ..)) := by
  exact .of_bot (pb.isPullback ..) rfl (pb.isPullback ..)

variable [ProperCancel (Space k)] [ChainOrientationLaws p k n E] [PairProper p k n E] [H.Pulse]

variable {α : Corr p k u v}

lemma row (ha : α ∈ Op.finiteSpan _) (a : Idxs u) :
    Op.Ticket H.φ α (fixedChain p k a) (windowSeat p k a) (fun b => H.code α a b.val) := by
  let r := pb.isPullback (pair.fst p k u v ≫ chain.src ..) (input ..)
  have t := (H.master ha).expansion r (s := duo p k) (e := fun _ => rfl) (fun _ => rfl)
  have w := west_square (p := p) (k := k) (u := u) (v := v)
  have rf := (pair.fst_proper p k u v).rep
  change Op.Expansion _ (((chain.orient ..).thenAs α rfl).base _) .. at t
  rw [Op.thenAs_base _ _ (chain.src_proper ..).rep rf (pb.isPullback ..) w (by rfl) r] at t
  have he (i : Matches u v) : duo p k i ≫ west .. = site p k i.val.1 :=
    pb.hom_ext rfl rfl
  have c := t.carve (carpet_strong ..) (rf.base w)
    (s := site p k a) rfl (Row.embed a) (fun _ => he _) (by
      rintro ⟨⟨x,y⟩,h⟩ hn
      erw [he]
      apply H.apart
      intro e
      change x = a at e
      subst x
      exact hn ⟨⟨y,h⟩,rfl⟩)
  rw [H.stalk_self] at c
  exact Op.Ticket.of_base rf w c

lemma code_zero (ha : α ∈ Op.finiteSpan _) (a) (b) (hne : a.wt ≠ b.wt) :
    H.code α a b = 0 := by rw [code,rates,H.zeros ha _ _ hne,map_zero,zero_div,zero_mul]

lemma code_sum (ha : α ∈ Op.finiteSpan _) (a : Idxs u) (f : Idxs v → K) :
    ∑ b : Row a v, H.code α a b.val * f b.val = ∑ b, H.code α a b * f b := by
  refine Fintype.sum_of_injective (fun b : Row a v => b.val)
    (fun _ _ => Subtype.ext) _ _ (fun b h => ?_) (fun _ => rfl)
  rw [H.code_zero ha _ _ (fun e => h ⟨⟨b,e⟩,rfl⟩),zero_mul]

lemma read_code (ha : α ∈ Op.finiteSpan _) {a : Idxs u}
    {I : Type} [Fintype I] {z : I → _} {c : I → K}
    (h : Op.Ticket H.φ α (fixedChain p k a) z c) (y : I → Idxs v)
    (hy : ∀ i, z i ≫ pair.snd .. = fixedChain p k (y i)) (b : Idxs v) :
    H.code α a b = ∑ i, if b = y i then c i else 0 := by
  obtain ⟨_,j,s,r⟩ := obtain_pb (pair.fst p k u v) (fixedChain p k a)
  have ps := (pair.fst_proper ..).base r
  let t := pb.lift (f := chain.src ..) (g := input ..) (j ≫ pair.snd ..) s
    (by rw [Category.assoc,← pair.condition_src,← Category.assoc,r.w,
      Category.assoc,fixedChain_src])

  let m (z : Idxs v) := if b = z then H.price b else 0
  let val := H.φ (((α.base r).thenAs (A.pull t (mark p k b)) (Category.id_comp _)).post s
    (Category.comp_id _))
  have read {J : Type} [Fintype J] {z : J → _} {c : J → K}
      (d : Op.Ticket H.φ α (fixedChain p k a) z c) (y : J → Idxs v)
      (e : ∀ i, z i ≫ pair.snd .. = fixedChain p k (y i)) :
      val = ∑ i, c i * m (y i) := by
    obtain ⟨u,l,w,ex⟩ := d.chart r
    refine ((ex.cap ps.rep (A.pull t (mark p k b))).integral ps).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    have ui : u i ≫ t = site p k (y i) :=
      pb.hom_ext (show u i ≫ j ≫ pair.snd .. = _ by rw [← Category.assoc,w]; exact e i) (l i)
    rw [← A.pull_comp,ui,H.mark_site]
  have vm : val = H.code α a b * H.price b :=
    (read (H.row ha a) _ (fun _ => rfl)).trans ((H.code_sum ha a m).trans (by simp [m]))
  apply mul_right_cancel₀ (H.price_ne b)
  rw [← vm,read h y hy,Finset.sum_mul]
  simp [m]


lemma formula : ClassFormula H.φ H.ι where
  inj := H.inj
  detect := H.detect
  support ha := H.zeros ha.fin
  by_expansion {u v α m} ha {Y j g P I _ s e c} hex x y hx hy :=
    H.fare ha.fin (z := fun i => s i ≫ j) ⟨
      (pair.fst_proper ..).rep.comp (chain.src_proper ..).rep,
      _,_,_,P,s,e,(fun _ => rfl),hex⟩ x y
      (fun i => (Category.assoc ..).trans (hx i))
      (fun i => (Category.assoc ..).trans (hy i))
  trace {u v α m} ha a r ρ hr := by
    rw [(H.row ha.fin a).trace (pair.fst_proper ..)]
    calc
      _ = ∑ b : Row a v, H.code α a b.val * ρ b.val :=
        Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (hr _ _ rfl rfl)
      _ = ∑ b, H.code α a b * ρ b := H.code_sum ha.fin a ρ
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ =>
          (mul_assoc ..).trans (mul_left_comm ..)
  chern := H.chern_image


section
omit [Finite E] [ChainOrientation p k n E] [ChainOrientationLaws p k n E] [Orientation k]
  [CorrMatrix p k n E] [H.Pulse]

omit [ProperCancel (Space k)] [PairProper p k n E] in
lemma then_fin {β : Corr p k v w} (ha : α ∈ Op.finiteSpan _) (hb : β ∈ Op.finiteSpan _) :
    thenCorr α β ∈ Op.finiteSpan _ := by
  refine Op.span_map (l := thenCorr α) ?_ hb
  intro b _ h
  exact Op.span_map (l := thenCorr.flip b) (fun _ _ g => (thenCorr_degree g h).fin) ha

lemma outer_proper : BProper (outer p k u v w) := by
  refine .of_comp ?_ (pair.fst_proper p k u w).rep
  exact ((pair.fst_proper p k v w).base (pb.isPullback _ (pair.snd p k u v))).comp
    (pair.fst_proper ..)

end

set_option backward.isDefEq.respectTransparency.types false in
lemma code_then {β : Corr p k v w} (ha : α ∈ Op.finiteSpan _) (hb : β ∈ Op.finiteSpan _)
    (a) (c) :
    H.code (thenCorr α β) a c = ∑ b, H.code α a b * H.code β b c := by
  have t := (H.row ha a).bind (a := pair.snd p k u v)
    (pair.fst_proper p k v w).rep (pair.fst_proper p k u w).rep
    (fun b => H.row hb b.val) outer_proper rfl
  rw [H.read_code (then_fin ha hb) t (fun j => j.2.val) (fun _ => rfl)]
  rw [Fintype.sum_sigma]
  refine Eq.trans ?_ (H.code_sum ha a (fun b => H.code β b c))
  refine Finset.sum_congr rfl fun b _ => ?_
  have d := H.read_code hb (H.row hb b.val) (fun j => j.val) (fun _ => rfl) c
  rw [d,Finset.mul_sum]
  simp only [mul_ite,mul_zero]


omit [ProperCancel (Space k)] [ChainOrientationLaws p k n E] [PairProper p k n E] [H.Pulse] in
lemma loc_of_code {a} {b} (z : Frac n E ℚ)
    (e : H.code α a b = H.ι z / H.price b * H.price a) :
    loc α b a = z :=
  H.ι.injective (div_left_inj' (H.price_ne b) |>.mp (mul_right_cancel₀ (H.price_ne a) e))

include H

lemma composition {β : Corr p k v w} (ha : α ∈ Op.finiteSpan _) (hb : β ∈ Op.finiteSpan _) :
    loc (thenCorr α β) = loc β * loc α := by
  ext c a
  apply H.loc_of_code
  rw [H.code_then ha hb, Matrix.mul_apply,map_sum,div_eq_mul_inv,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [code,code,rates,rates,map_mul,mul_comm _ (H.price b),← mul_assoc,
    mul_right_comm _ (H.price a), div_mul_cancel₀ _ (H.price_ne b)]
  simp only [div_eq_mul_inv]
  ac_rfl


lemma identity (u : List (Step n E)) : loc (Corr.id p k u) = 1 := by
  ext b a
  have rf := (pair.fst_proper p k u u).rep
  let f := graphMap (𝟙 (chain p k u)) (Category.id_comp _)
  have e : f ≫ pair.fst .. = 𝟙 _ := rfl
  have t := (Op.Ticket.unit H.φ (fixedChain p k a)).post (rf.sec e) rf e
  apply H.loc_of_code
  rw [H.read_code id_degree.fin t (fun _ => a) (fun _ => rfl),Matrix.one_apply]
  by_cases h : b = a
  · subst b; simp [H.price_ne]
  · simp [h]

end OAI.NumberTheory.Langlands.LatticeModifications.Fix.Rail
