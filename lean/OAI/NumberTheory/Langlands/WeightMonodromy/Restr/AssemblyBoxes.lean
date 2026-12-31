module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Assembly
public import OAI.NumberTheory.Langlands.AR.Boxes
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.PlaceDiagram.PlaceMapBasic
import OAI.NumberTheory.Langlands.AR.Boxes.BoxesBasic
import OAI.NumberTheory.Langlands.AR.Boxes.BoxesPrice
import OAI.NumberTheory.Langlands.AFBasic

/-!
# From boxes to assembly

In box prices use the marker capacity at depth zero. For translation,
group the list of tests into stacks; clock motion carries the stacks
themselves (no translation law on actual jet objects required).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

open scoped Ac
open AR

namespace Assemble

variable {V A G I : Type} {n : I → ℝ} {e : V → I}

@[implicit_reducible]
def diagram {R : AR n} (K : Kit R e A G) (M : Boxes e R) : Diagram M.C V A G where
  loc v := (K.loc v).map (M.base v)
  box x := M.box (K.row x)
  shrink x a y b := M.shrink (K.shrink x y) a b
  read v x := M.read v (K.row x)

def testCut {R : AR n} (K : Kit R e A G) (x : A → ℝ)
    (v : V) (r w : ℝ) (J : Band G) (a t : ℝ) : Sb (R.win (e v) (K.row x) a t) :=
  (((K.loc v).emit r w J x).seg a t).range

def upperCut {R : AR n} (K : Kit R e A G) (x : A → ℝ)
    (v : V) (r w : ℝ) (J : Band G) (a b u : ℝ) : Sb (R.win (e v) (K.row x) a b) :=
  ((R.win (e v) (K.row x)).ch a u a b).push (testCut K x v r w J a u)

open Classical in
def pack {R : AR n} (K : Kit R e A G) (x : A → ℝ)
    {ι : Type} [Fintype ι] (v : ι → V) (r w : ι → ℝ) (J : ι → Band G) (t : ι → ℝ)
    (a b : V → ℝ) : Boxes.Stack e R (K.row x) a b :=
  fun u => ({i | v i = u} : Finset ι).sup fun i =>
    upperCut K x u (r i) (w i) (J i) (a u) (b u) (a u + t i)

variable {Ω : Type} [Fintype V] {Z : Ladder n Ω} {L : Panel.Law Ω} (h : Z.Good L)
    {W : World V A G} {K : Kit (Z.R 0) e A G}
    {M : Boxes e (Z.R 0)} (hm : M.Proper Z 0)

include hm in
theorem test_range x v r w J a t :
    ((diagram K M).test v x a r w J (a v) t).range =
      (M.read v (K.row x) a (a v) t).push ((M.base v).sub (testCut K x v r w J (a v) t)) := by
  rw [Diagram.test, Mor.range_seq, testCut, (hm.scales v).exact.sub_range]
  rfl

include hm in
theorem rank_pack x {ι : Type} [Fintype ι] (v : ι → V) (r w : ι → ℝ) (J : ι → Band G) (t : ι → ℝ)
    (a b : V → ℝ) (ht : ∀ i, a (v i) + t i ≤ b (v i)) :
    (diagram K M).rank x a v r w J t = rk (M.span (pack K x v r w J t a b)) := by
  classical
  rw [Diagram.rank, Boxes.span]
  apply congrArg ((len _).sb)
  simp only [pack, Boxes.sub_sup (hm.scales _).exact, Boxes.push_sup]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => Finset.le_sup_of_le (Finset.mem_univ (v i))
      (Finset.le_sup_of_le (b := i) (by simp) ?_)
    rw [upperCut, (hm.scales _).exact.sub_push, ← Mor.seq_push, hm.ch _ _ le_rfl (ht i) le_rfl,
      test_range hm]
  · refine Finset.sup_le fun u _ => Finset.sup_le fun i hi => ?_
    have : v i = u := (Finset.mem_filter.mp hi).2
    subst u
    rw [upperCut, (hm.scales _).exact.sub_push, ← Mor.seq_push, hm.ch _ _ le_rfl (ht i) le_rfl,
      ← test_range hm]
    apply Finset.le_sup (Finset.mem_univ i)

variable [Fintype A] (hk : K.Valid W (Z.clock 0)) {x : A → ℝ}

include hk

theorem dot (a : V → ℝ) : W.dot a = Boxes.dot n e a := by
  simp only [World.dot, Boxes.dot, hk.weights]

theorem degree (a : V → ℝ) : W.degree a = Boxes.degree n e a :=
  congrArg Neg.neg (dot hk a)

include h hm in
theorem translate (hx : 0 ≤ width x) (a s : V → ℝ) (hs : W.degree a = W.degree (a+s))
    {ι : Type} [Fintype ι] (v : ι → V) (r w : ι → ℝ) (J : ι → Band G) (t : ι → ℝ)
    (hr : ∀ i, W.hub (v i) x ≤ r i) (hw : 0 ≤ w) (hJ : ∀ i, W.Short (J i)) :
    (diagram K M).rank x a v r w J t = (diagram K M).rank x (a+s) v r w J t := by
  obtain ⟨d, hd⟩ := (Set.finite_range t).bddAbove
  let b (u : V) := a u + max d 0
  have hab : a ≤ b := fun u => le_add_of_nonneg_right (le_max_right _ _)
  have ht i : a (v i) + t i ≤ b (v i) :=
    add_le_add_right ((hd (Set.mem_range_self i)).trans (le_max_left _ _)) _
  have ht' i : (a+s) (v i) + t i ≤ (b+s) (v i) := by
    rw [Pi.add_apply, Pi.add_apply, add_right_comm]
    exact add_le_add_left (ht i) _
  have mv : Boxes.move (Z := Z) (i := 0) s (pack K x v r w J t a b) =
      pack K x v r w J t (a+s) (b+s) := by
    funext u
    rw [Boxes.move, pack, pack, Boxes.move_sup]
    refine Finset.sup_congr rfl fun i hi => ?_
    classical
    have : v i = u := (Finset.mem_filter.mp hi).2
    subst u
    have e' : ((Z.clock 0).clock (e (v i)) (K.row x)).move (s (v i))
        (testCut K x (v i) (r i) (w i) (J i) (a (v i)) (a (v i) + t i)) =
        testCut K x (v i) (r i) (w i) (J i) ((a+s) (v i)) (a (v i) + t i + s (v i)) :=
      hk.move _ hx (hr i) (hw i) (hJ i) _ _ _
    rw [upperCut, Win.Clock.move_push _ _ le_rfl (ht i), e']
    change upperCut _ _ _ _ _ _ _ _ (a (v i) + t i + s (v i)) = _
    exact congrArg _ (add_right_comm _ _ _)
  rw [degree hk, degree hk] at hs
  rw [rank_pack hm _ _ _ _ _ _ _ b ht, rank_pack hm _ _ _ _ _ _ _ (b+s) ht', ← mv,
    Boxes.span_move hm h s _ hab hs.symm]

include h hm in
theorem valid : (diagram K M).Valid W where
  basic v := by
    rw [hk.weights, ← mul_one (n _)]
    exact (hk.basic v).map (hm.scales v)
  ordinary {v} hv := by
    rw [hk.weights, ← mul_one (n _)]
    exact (hk.ordinary hv).map (hm.scales v)
  len_box {x} hx a := (hm.len (K.row x) a).trans (by rw [degree hk, hk.len_row hx, mul_comm])
  shrink_self {x} hx a := by
    simp only [diagram]
    apply Boxes.read_ext hm h
    intro v t
    have hv : ((Z.R 0).win (e v)).map (K.shrink x x) = aid _ :=
      (hk.basic v).shrink_self hx
    rw [hm.natural v _ le_rfl le_rfl, hv, Mor.seq_aid]
    change (M.base v).map (aid _) ≫ₐ _ = _
    rw [AF.map_aid, Mor.aid_seq]
  shrink_trans {x y z a b c} hyx hzy hz hab hbc := by
    simp only [diagram]
    apply Boxes.read_ext hm h
    intro v t
    rw [← Mor.seq_assoc, hm.natural v _ hab le_rfl, Mor.seq_assoc, hm.natural v _ hbc (hab v),
      ← Mor.seq_assoc, ← AF.map_seq, hm.natural v _ (hab.trans hbc) le_rfl]
    exact congrArg (fun f : Mor ((K.loc v).slab x) ((K.loc v).slab z) =>
      (M.base v).map (f.seg (a v) t) ≫ₐ M.read v (K.row z) c _ _)
        ((hk.basic v).shrink_trans hyx hzy hz)
  shrink_epi hyx hy hab := Boxes.shrink_epi hm h _ hab (fun v => (hk.basic v).shrink_epi hyx hy)
  crt hy hw a := Boxes.shrink_crt hm h _ _ a (fun v => (hk.basic v).crt hy hw)
  ch_read v _ _ _ _ _ _ _ hl ht hla := hm.ch v _ hl ht hla
  read_shrink v _ _ _ _ _ _ _ hab hla t := hm.natural v _ hab hla t
  floor_kernel hx _ _ hab := Boxes.floor_kernel hm h _ hab
    (Boxes.shrink_epi hm h _ hab (fun v => (hk.basic v).shrink_epi le_rfl hx))
  translate hx a b hab _ _ v r w J t hr hw hJ := by
    have eq : a + (b-a) = b := by abel
    rw [← eq] at hab ⊢
    exact translate h hm hk hx a (b-a) hab v r w J t hr hw hJ

include hm in
theorem bounded (B : Budget G) (hb : K.Bounded W B) : (diagram K M).Bounded W B := by
  intro x hx a ha t ht w hw J hJ err he
  let R := Z.R 0
  let D : Boxes.Stack e R (K.row x) a (a+t) :=
    fun v => testCut K x v (W.hub v x) w J (a v) _
  let V₀ := K.mark x w J
  have ht' : 0 ≤ W.dot t := by
    rw [dot hk, Boxes.dot]
    exact Finset.sum_nonneg fun v _ => mul_nonneg (R.n_pos _).le (ht v)
  have span : (diagram K M).rank x a id (fun v => W.hub v x) (fun _ => w) (fun _ => J) t =
      rk (M.span D) := by
    simp only [Diagram.rank, test_range hm]
    rfl
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨U, hu⟩ := hb hx ha ht' hw hJ he hε
  rw [degree hk] at ha
  rw [span, ← EReal.coe_le_coe_iff, hm.span D ha (le_add_of_nonneg_right ht)]
  refine (Boxes.price_le_score 0 D U).trans (le_trans ?_ hu)
  rw [Boxes.score, degree hk, dot hk, ← Boxes.dot_mul]
  apply add_le_add le_rfl
  apply EReal.coe_le_coe
  apply add_le_add le_rfl
  refine Boxes.dot_mono (R := R) (fun v => ?_)
  have hle : D v ⊔ R.sp (e v) U (a v) ((a+t) v) ≤ R.sp (e v) (U ⊔ V₀) (a v) ((a+t) v) :=
    sup_le ((hk.marker v hx hw hJ _ _).trans (R.sp_mono _ le_sup_right _ _))
      (R.sp_mono _ le_sup_left _ _)
  rw [Boxes.residue, gap_eq]
  calc
    _ ≤ rk (R.sp _ (U ⊔ V₀) _ _) - rk (R.sp _ U _ _) := sub_le_sub (rk_mono hle) le_rfl
    _ = _ := by
      rw [R.rk_sp, R.rk_sp, ← mul_sub, Pi.add_apply, add_sub_cancel_left, max_eq_left (show 0 ≤ t v from ht v)]
      rfl

end Assemble

public theorem assembly_of_boxes (proof : BoxesThm) : AssemblyThm := by
  intro V A G I Ω _ _ n e R c P L W K hR hP hk
  let Z : Ladder n Ω := ⟨R, c, P⟩
  have h : Z.Good L := ⟨hR, hP⟩
  obtain ⟨M, _, D, _, _, _, p, s, b, hm, hp, hs, hb⟩ := proof hk.injective Z L h
  exact ⟨⟨M.C, D, p, M.base, s, b, (Assemble.diagram K M).box,
            (Assemble.diagram K M).shrink, (Assemble.diagram K M).read⟩,
    Assemble.valid h hm hk, Assemble.bounded hm hk, hp,
    fun v => by rw [hk.weights]; exact hm.scales v,
    fun v => by rw [hk.weights]; exact hs v, hb⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
