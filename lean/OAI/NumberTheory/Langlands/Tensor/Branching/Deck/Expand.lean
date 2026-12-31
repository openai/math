module

public import OAI.NumberTheory.Langlands.Tensor.Branching.TwistBounds
public import OAI.NumberTheory.Langlands.Tensor.Branching.Deck.Shuffle
import OAI.NumberTheory.Langlands.Tensor.Hidden

/-!
# Expanding a sum in a twisted power

The slice cost consists of shorter twisted powers of summands times
a spectator and transmitting interleaving patterns, independently
of the spectator.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Branching.Deck

open Finset Classical

variable {ι X Y K α β : Type} [Field K]
variable (d : Deck ι) (f : Fold ι X Y)

/-- Letter and preimage pattern for the positions. -/
public abbrev State (s : d.Slice) :=
  {i : d.Letter × (d.P → Bool) // d.slice i.1 i.2 = s}

private abbrev Frame (s : d.Slice) (α β : Type) :=
  d.State s × (d.P → α × β)

private def term (s : d.Slice) (t : Bool → α → K) (v : β → K)
    (i : d.Frame s α β) : K :=
  ∏ p, t (i.1.val.2 p) (i.2 p).1 * v (i.2 p).2

private def row (s : d.Slice) (i : d.Frame s α β) : d.Row (α × β) :=
  (i.1.val.1,i.2)

/-- The expanded group. -/
public def part (t : Bool → α → K) (v : β → K) (s : d.Slice) :=
  pushArray (d.row s) (d.term s t v)

set_option backward.isDefEq.respectTransparency.types false in
public theorem sum_part (t : Bool → α → K) (v : β → K) (a) :
    ∑ s, d.part t v s a = d.entries (outer (t true + t false) v) a := by
  let g x := d.slice a.1 x
  have eq (s) : d.part t v s a =
      ∑ x : {x // g x = s}, ∏ p, t (x.val p) (a.2 p).1 * v (a.2 p).2 := by
    rw [←finsum_eq_sum_of_fintype]
    exact Eq.symm <| finsum_eq_of_bijective
      (fun x => ⟨(⟨(a.1,x.val),x.property⟩,a.2),rfl⟩) (by
        constructor
        · rintro ⟨_,_⟩ ⟨_,_⟩ e; cases e; rfl
        · rintro ⟨⟨⟨⟨l,x⟩,h⟩,_⟩,e⟩
          cases e; exact ⟨⟨_,h⟩,rfl⟩) (fun _ => rfl)
  simp_rw [eq]
  rw [Fintype.sum_fiberwise g
    (fun x => ∏ p, t (x p) (a.2 p).1 * v (a.2 p).2)]
  simpa [entries,outer,add_mul] using
    (Fintype.prod_sum (fun p b => t b (a.2 p).1 * v (a.2 p).2)).symm

public theorem part_empty (t : Bool → α → K) (v : β → K) (s : d.Slice)
    (h : ¬∃ l, d.Valid s l) : d.part t v s = 0 := by
  funext a
  exact pushArray_of_notMem _ (fun ⟨i,_⟩ => h ⟨_,_,i.1.property⟩)

private def control (S : Finset X) (s : d.Slice) : Format Y (d.State s) :=
  ((Format.single f.origin).prod
    (.legs (fun px : d.P × S => d.site f px.1 px.2))).pull
      ⟨(fun i => (i, fun px => i.val.2 (d.pre i.val.1 (f.page px.2) px.1))),
        fun _ _ h => congrArg Prod.fst h⟩

set_option backward.isDefEq.respectTransparency.types false in
private theorem control_price {q : Price Y K} {τ}
    (hq : q.Law τ) (hna : τ.side = 0) (S : Finset X) (s : d.Slice) :
    q.eval (d.control f S s) (fun _ => 1) ≤
      ↑(∑ p, ∑ x ∈ S, q.gap τ f.origin (d.site f p x) * Real.log 2) := by
  have h := send_more hq f.origin (d.control f S s) (fun _ => 1)
    f.origin id (fun px : d.P × S => d.site f px.1 px.2)
    (D := fun _ => Bool)
    (fun i px => i.val.2 (d.pre i.val.1 (f.page px.2) px.1))
    (by intro y j k; simp [control,Format.legs_eqAt,eq_comm])
  have v : τ.vec (fun _ : d.State s => 1) ≤ 0 :=
    (τ.vec_le_nonarch hna).mpr (fun _ => τ.charge_one.le)
  rw [hq.gap_self,zero_mul,zero_add,Fintype.sum_prod_type] at h
  simp_rw [←sum_attach S]
  simpa only [Nat.card_eq_fintype_card,Fintype.card_bool,Nat.cast_ofNat] using!
    h.trans (add_le_of_nonpos_left v)

variable {d} {s : d.Slice} (r : {l // d.Valid s l})

private def slotsEquiv (m : d.P → Bool) :
    (d.P → α × β) ≃ (∀ b, (cut r b).P → α × β) :=
  let e : (d.P → α × β) ≃ (d.P → α × β) :=
    ⟨fun i p => ((i ((d.shuffle m).symm p)).1,(i p).2),
     fun i p => ((i (d.shuffle m p)).1,(i p).2),
     by intro; simp,by intro; simp⟩
  let g : (Σ b, (cut r b).P) ≃ d.P := Equiv.sigmaFiberEquiv (d.mask s.1)
  (e.trans (Equiv.arrowCongr g.symm (Equiv.refl _))).trans (Equiv.piCurry (fun b (_ : (cut r b).P) => α × β))

private def valid (j : d.State s) : {l // d.Valid s l} :=
  ⟨j.val.1,_,j.property⟩

private def route :
    d.Frame s α β ↪ d.State s × (∀ b, (cut r b).Row (α × β)) :=
  ⟨fun i => (i.1,fun b => (valid i.1, slotsEquiv r i.1.val.2 i.2 b)),
   by
    rintro ⟨j,i⟩ ⟨k,a⟩ e
    obtain rfl : j = k := congrArg Prod.fst e
    congr 1
    exact (slotsEquiv r j.val.2).injective
      (funext fun b => congrArg Prod.snd (congrFun (congrArg Prod.snd e) b))⟩

variable (S : Finset X) (A : Format X α) (B : Format X β)

private def source :=
  (d.control f S s).prod
    (.pi fun b => (cut r b).twistFormat f (A.prod B))

private theorem box : (source f r S A B).IsBox (Set.range (route r)) := by
  rintro ⟨j,c⟩ h
  obtain ⟨_,⟨⟨k,i⟩,rfl⟩,state,terms⟩ := h f.origin
  obtain rfl : j = k := state.1 (mem_singleton_self _)
  obtain ⟨a,ha⟩ := (slotsEquiv r j.val.2).surjective (fun b => (c b).2)
  refine ⟨⟨j,a⟩,Prod.ext rfl (funext fun b => Prod.ext ?_ (congrFun ha b))⟩
  exact ((terms b).1 rfl).symm

private theorem reads (ha : A.On S) :
    ((source f r S A B).pull (route r)).Reads
      (d.twistFormat f (A.prod B)) (d.row s) := by
  rintro y ⟨j,a⟩ ⟨k,c⟩ ⟨state,terms⟩
  refine ⟨fun e => congrArg (fun j : d.State s => j.val.1) ?_, ?_⟩
  · exact ((Format.single_eqAt ..).mp state.1 e.symm)
  rintro p x rfl
  let pre (j : d.State s) := d.pre (valid j) (f.page x)
  let pick (j : d.State s) := (d.shuffle j.val.2).symm
  have g p' (h : d.site f p' x = d.site f p x) :
      A.eqAt x (a (pick j (pre j p'))).1 (c (pick k (pre k p'))).1 ∧
      B.eqAt x (a (pre j p')).2 (c (pre k p')).2 := by
    obtain ⟨b,q,hq,rp⟩ := cut_cover r f x p'
    unfold pre
    rw [←rp (valid j),←rp (valid k)]
    exact (terms b).2 q x (hq.trans h)
  refine ⟨?_,(g p rfl).2⟩
  change A.eqAt x (a (pre j p)).1 (c (pre k p)).1
  by_cases hx : x ∈ S
  swap; · exact ha hx ..
  let atPost (j : d.State s) := d.shuffle (j.val.2 ∘ pre j) p
  have eq : atPost j = atPost k := by
    apply d.shuffle_local
    intro q hq
    have : d.site f q x = d.site f p x := by simp [site,hq]
    exact ((Format.legs_eqAt ..).mp state.2 (q,⟨x,hx⟩) this)
  have pick_at (j) : pick j (pre j (atPost j)) = pre j p := by
    unfold atPost pick pre
    rw [←shuffle_pre, Equiv.symm_apply_apply]
  have u := (g (atPost j) (by simp [atPost,site,bundle_shuffle])).1
  rwa [pick_at,eq,pick_at] at u

variable (t : Bool → α → K) (v : β → K)

private theorem routed :
    outer (fun _ => 1) (tpi fun b => (cut r b).entries (outer (t b) v))
      ∘ route r = d.term s t v := by
  funext ⟨j,a⟩
  let m := j.val.2
  let w (p) := t (m p) (a p).1
  let pick := (d.shuffle m).symm
  have color (b : Bool) (q : (cut r b).P) : m (pick (pos r q)) = b := by
    rw [←d.mask_shuffle m (pick _),Equiv.apply_symm_apply]
    rw [show d.counts m = s.1 from congrArg Prod.fst j.property]
    exact (q : {p // d.mask s.1 p = b}).property
  have prod : (∏ p, w (pick p) * v (a p).2) = d.term s t v (j,a) := by
    change _ = ∏ p, w p * v (a p).2
    rw [prod_mul_distrib,prod_mul_distrib,Equiv.prod_comp pick w]
  simp only [Function.comp_apply,outer,tpi,finprod_eq_prod_of_fintype,one_mul]
  rw [←prod,←cut_prod r (fun p => w (pick p) * v (a p).2)]
  refine prod_congr rfl fun b _ => prod_congr rfl fun q _ => ?_
  dsimp only [w]
  rw [color]
  rfl

variable [Finite α] [Finite β]

public theorem part_le {q : Price Y K} {τ} (hq : q.Law τ) (hna : τ.side = 0)
    (ha : A.On S) :
    q.eval (d.twistFormat f (A.prod B)) (d.part t v s) ≤
    ↑(∑ p, ∑ x ∈ S, q.gap τ f.origin (d.site f p x) * Real.log 2) +
      ∑ b, q ((cut r b).twist f (Test.mk A (t b) * Test.mk B v)) := by
  refine (hq.pushArray hna (reads f r S A B ha) _).trans ?_
  rw [←routed r]
  refine (hq.box_pull _ (box f r S A B) _).trans ?_
  refine le_trans (le_of_eq (hq.prod (d.control f S s) (.pi fun b => (cut r b).twistFormat f (A.prod B))
    (fun _ => 1) (tpi fun b => (cut r b).entries (outer (t b) v)))) ?_
  rw [hq.pi]
  simp_rw [Test.mk_mul,twist_mk]
  exact add_le_add (control_price d f hq hna S s) le_rfl

public theorem expand_le [Fintype ι] {q : Price Y K} {τ} (hq : q.Law τ) (hna : τ.side = 0)
    (ha : A.On S) {T} (hT : (A.prod B).On T)
    {c : WithBot ℝ} (hc : ∀ s : d.Slice, ∀ r : {l // d.Valid s l},
      ∑ b, q ((cut r b).twist f (Test.mk A (t b) * Test.mk B v)) ≤ c) :
    q (d.twist f (Test.mk A (t true + t false) * Test.mk B v)) ≤
      ↑(∑ p, ∑ x ∈ S, q.gap τ f.origin (d.site f p x) * Real.log 2) + c +
      ↑(q.width τ (folded f T) * Real.log (Nat.card d.Slice)) := by
  have e := hq.sum_le _ (insert_nonempty _ _) (d.on_twist f hT) (d.part t v)
  simp only [hna,mul_zero,add_zero,finsum_eq_sum_of_fintype,sum_part] at e
  rw [Test.mk_mul,twist_mk]
  refine e.trans <| soft_le (hq.width_nonneg _) (fun s => ?_)
  by_cases h : ∃ l, d.Valid s l
  · obtain ⟨l,hl⟩ := h
    exact (part_le f (s:=s) ⟨l,hl⟩ S A B t v hq hna ha).trans
      (add_le_add le_rfl (hc _ _))
  rw [d.part_empty t v s h, hq.bot_iff.mpr rfl]
  exact bot_le

end OAI.NumberTheory.Langlands.Tensor.Branching.Deck
