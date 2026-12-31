module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Duet
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Maximum

/-!
# Bidding and greediness via density
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet Filter
open scoped Topology
variable {L : ℝ} {f : Fixture L} {v w : Venue f}
variable {t : Terrain} {σ τ : Roster} {s : League f t} {D E : Desk t}

variable {I : Type} [Fintype I]

namespace Desk

lemma bid_le {c : I → ℝ} (h : ∀ i, 0 ≤ c i) (x y : I → D.F.Single) (r : ℝ)
    (z : D.H.Single) :
    D.bid x c r z ≤ D.bid y c r z + ∑ i, c i * dist (x i) (y i) := by
  rw [bid,bid,sub_add_eq_add_sub, ← Finset.sum_add_distrib]
  refine sub_le_sub_right (Finset.sum_le_sum fun i _ => ?_) _
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (h i)
  rw [add_comm, ← sub_le_iff_le_add]
  apply (abs_le.mp (abs_rk_sub_le_rdist ..)).2.trans
  rw [← dist_eq_rdist]
  have d := dist_sup_add_dist_inf (x i) (D.hf z) (y i) (D.hf z)
  rw [dist_self, add_zero] at d
  exact le_trans (le_add_of_nonneg_left dist_nonneg) d

lemma best {c : I → ℝ} (h : ∀ i, 0 ≤ c i) (x : I → D.F.Single) (r : ℝ) :
    ∃ z, ∀ y, D.bid x c r y ≤ D.bid x c r z := by
  have cont : Continuous (D.bid x c r) := by
    have iso : Isometry (fun z : D.H.Single => D.hf z) :=
      Isometry.of_dist_eq fun _ _ => D.hf.dist_app ..
    exact (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (continuous_rk.comp (lipschitz_rk_inf.continuous.comp (continuous_const.prodMk iso.continuous)))).sub
      (continuous_const.mul continuous_rk)
  have md (u v) :
      D.bid x c r u + D.bid x c r v ≤ D.bid x c r (u ⊔ v) + D.bid x c r (u ⊓ v) := by
    unfold bid
    rw [sub_add_sub_comm, sub_add_sub_comm _ (r * rk (u ⊔ v)), ← mul_add, ← mul_add,
      Ranked.rk_sup_add_rk_inf, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine sub_le_sub_right (Finset.sum_le_sum fun i _ => ?_) _
    rw [← mul_add, ← mul_add,D.hf.app_sup,D.hf.app_inf]
    refine mul_le_mul_of_nonneg_left ?_ (h i)
    rw [← Ranked.rk_sup_add_rk_inf]
    exact add_le_add
      (rk_mono (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)))
      (rk_mono (le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))))
  obtain ⟨m,_,mx,_⟩ := Fwd.Delta.exists_maximum (g := D.bid x c r)
    Set.univ_nonempty (fun _ => isClosed_univ.inter (isClosed_le continuous_const cont))
    (by simp) (by simp) (fun _ _ _ _ => md _ _)
  exact ⟨m, fun y => mx y trivial⟩

end Desk

namespace League.Stop

variable (p : Stop s)

lemma dense {J : Type} (g : J → p.D.F.Single) (hg : DenseRange g)
    {c : I → ℝ} (h : ∀ i, 0 ≤ c i) (r : ℝ) (le : t.L ≤ L)
    (wins : ∀ f : I → J, ∃ z, p.Wins (g ∘ f) c r z)
    (x : I → p.D.F.Single) : ∃ z, p.Wins x c r z := by
  obtain ⟨z,mx⟩ := Desk.best h x r
  refine ⟨z, fun q d sub y => ?_⟩
  obtain ⟨j,jd⟩ := sub.decode le
  let err (a : I → p.D.F.Single) := ∑ i, c i * dist (x i) (a i)
  have cont : Continuous err := by unfold err; fun_prop
  suffices ∀ a, q.D.bid (fun i => d.v (x i)) c r y ≤ p.D.bid x c r z + err a + err a by
    simpa [err] using this x
  intro a
  refine (DenseRange.piMap fun _ : I => hg).induction_on a
    (isClosed_le continuous_const ((continuous_const.add cont).add cont)) ?_
  intro f
  obtain ⟨u,win⟩ := wins f
  let a' := g ∘ f
  calc
    _ ≤ q.D.bid (fun i => d.v (a' i)) c r y + err a' := by
      apply (Desk.bid_le h _ (fun i => d.v (a' i)) r y).trans_eq
      simp_rw [← jd.v,j.f.dist_app]
      rfl
    _ ≤ p.D.bid a' c r u + err a' := add_le_add (win q d sub y) le_rfl
    _ ≤ p.D.bid x c r u + err a' + err a' := by
      refine add_le_add ((Desk.bid_le h _ x r u).trans_eq ?_) le_rfl
      unfold err
      simp_rw [dist_comm _ (x _)]
    _ ≤ _ := add_le_add (add_le_add (mx _) le_rfl) le_rfl

lemma greedy_fin
    (h : ∀ n (x : Fin n → p.D.F.Single) (c : Fin n → ℝ) (_ : ∀ i, 0 ≤ c i) (r : ℝ),
      ∃ z, p.Wins x c r z) : p.Greedy := by
  intro I _ x c hc r
  let e := (Fintype.equivFin I).symm
  obtain ⟨z,w⟩ := h _ (x ∘ e) (c ∘ e) (fun i => hc _) r
  refine ⟨z,fun q d sub y => ?_⟩
  unfold Desk.bid
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp e (fun i => c i * rk (x i ⊓ p.D.hf z))]
  exact w q d sub y

end League.Stop

end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Minting Skolem witnesses
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Mint
open ArithmeticIntersections Packet Filter
open scoped Topology
variable {L : ℝ} {f : Fixture L} {v w : Venue f}
variable {t : Terrain} {σ τ : Roster} {s : League f t} {D E : Desk t}

/-- One horizontal coin per bid on terms over the old roster and finitely
many other coins. Children are coins mentioned by the term. -/
inductive Coin (σ : Roster) : Type
  | issue {m n : ℕ} (e : Fin n → PPTerm (σ.duet (Fin m)).V Mat.one)
      (c : Fin n → ℝ) (r : ℝ) (u : Fin m → Coin σ)

def Coin.level : Coin σ → ℕ
  | issue _ _ _ u => Finset.univ.sup (fun i => (u i).level) + 1

abbrev roll (σ : Roster) := σ.duet (Coin σ)

variable {m n : ℕ} {X Y : Type}

def plug (u : X → Y) : ∀ {k}, (σ.duet X).V k → (σ.duet Y).V k
  | _, .inl x => .inl x
  | _, .inr (.one x) => .inr (.one (u x))

def score (d : Spell (roll σ) D) : Coin σ → ℝ
  | .issue e c r u =>
    D.bid (fun i => d.gen ((e i).rename (plug u))) c r (d.h (Roster.extra (.issue e c r u)))

def reset (d : Spell (roll σ) D) (a : Coin σ) (z : D.H.Single) : Spell (roll σ) D := by
  classical
  exact (d.pull Roster.inl).duet fun b => if b = a then z else d.h (Roster.extra b)

lemma reset_eq (d : Spell (roll σ) D) (a : Coin σ) (z : D.H.Single) :
    (reset d a z).h (Roster.extra a) = z := by
  classical
  exact ite_eq_left rfl

lemma reset_ne (d : Spell (roll σ) D) {a b : Coin σ} (h : b ≠ a) (z : D.H.Single) :
    (reset d a z).h (Roster.extra b) = d.h (Roster.extra b) := by
  classical
  exact ite_eq_right h

lemma reset_input (d : Spell (roll σ) D) {e : Fin n → PPTerm (σ.duet (Fin m)).V Mat.one}
    {c : Fin n → ℝ} {r : ℝ} {u : Fin m → Coin σ}
    {a} (h : (Coin.issue e c r u).level ≤ Coin.level a) (z : D.H.Single) (i : Fin n) :
    (reset d a z).gen ((e i).rename (plug u)) = d.gen ((e i).rename (plug u)) := by
  unfold Spell.gen
  rw [PPTerm.eval_rename,PPTerm.eval_rename]
  congr 1
  funext k x
  match x with
  | .inl _ => rfl
  | .inr (.one j) =>
    have ne : u j ≠ a := ne_of_apply_ne Coin.level (by
      rw [Coin.level] at h
      exact ne_of_lt (lt_of_le_of_lt (Finset.le_sup (f := fun j => (u j).level)
        (Finset.mem_univ j)) h))
    change (reset d a z).v ((roll σ).hv (Roster.extra (u j))) = d.v ((roll σ).hv (Roster.extra (u j)))
    rw [Spell.hv,Spell.hv,reset_ne d ne]

lemma reset_score (d : Spell (roll σ) D) {a b : Coin σ} (le : b.level ≤ a.level) (ne : b ≠ a)
    (z : D.H.Single) : score (reset d a z) b = score d b := by
  cases b
  rw [score,score, reset_ne d ne]
  simp_rw [reset_input d le]

lemma finite [Nonempty X] (e : Fin n → PPTerm (σ.duet X).V Mat.one) :
    ∃ (m : ℕ) (e' : Fin n → PPTerm (σ.duet (Fin m)).V Mat.one) (u : Fin m → X),
      ∀ i, (e' i).rename (plug u) = e i := by
  classical
  have aux (s : Finset X) :
      ∃ (m : ℕ) (f : X → Fin m) (g : Fin m → X), ∀ x ∈ s, g (f x) = x := by
    let p := Fintype.equivFin (Option s)
    refine ⟨_,fun x => p (if h : x ∈ s then some ⟨x,h⟩ else none),
      fun i => ((p.symm i).map Subtype.val).getD (Classical.ofNonempty), ?_⟩
    intro x h
    simp [h]
  choose m f g h using aux
  have fix {k} (q : PPTerm (σ.duet X).V k) : ∀ᶠ s in atTop,
      (q.rename (plug (f s))).rename (plug (g s)) = q := by
    induction q with
    | top | bot => simp
    | sup _ _ ih jh | inf _ _ ih jh => filter_upwards [ih,jh]; simp +contextual
    | map _ _ ih | pre _ _ ih => filter_upwards [ih]; simp +contextual
    | var x =>
      match x with
      | .inl _ => exact Eventually.of_forall fun _ => rfl
      | .inr (.one x) =>
        filter_upwards [eventually_finset_mem_atTop x] with s hs
        exact congrArg (fun y =>
          (.var (.inr (.one y)) : PPTerm (σ.duet X).V Mat.one)) (h _ x hs)
  obtain ⟨s,hs⟩ := (eventually_all.mpr (fun i => fix (e i))).exists
  exact ⟨_, fun i => (e i).rename (plug (f s)), _, hs⟩

instance : Nonempty (Coin σ) :=
  ⟨.issue (n := 0) (m := 0) Fin.elim0 Fin.elim0 0 Fin.elim0⟩

open League

lemma next_gen (le : t.L ≤ L) {p q : s.Stop} {j} (h : p.next q j)
    (d : Spell (roll σ) p.D) {k} (e : PPTerm (roll σ).V k) :
    j.v (d.gen e) = (j.pull d.map).gen e := by
  obtain ⟨z,hz⟩ := h.decode le
  rw [← hz.v]
  have eq : z.f (d.gen e) = e.eval (fun x => z.f (d.v x)) := z.f.toHom.app_eval_term ..
  simp_rw [hz.v] at eq
  exact (hz.v _).trans eq

lemma next_score (le : t.L ≤ L) {p q : s.Stop} {j} (h : p.next q j)
    (d : Spell (roll σ) p.D) (a : Coin σ) :
    score (j.pull d.map) a = score d a := by
  obtain ⟨z,hz⟩ := h.decode le
  cases a with
  | issue e c r u =>
    let a := Coin.issue e c r u
    have zz : (j.pull d.map).h (Roster.extra a) = z.h (d.h (Roster.extra a)) := (hz.h _).symm
    have hf (x : p.D.H.Single) : q.D.hf (z.h x) = z.f (p.D.hf x) := by
      change q.D.sf (q.D.hs _) = z.f (p.D.sf _)
      rw [z.f_sf,z.s_hs]
    rw [score,score, zz]
    simp_rw [Desk.bid, ← next_gen le h, ← hz.v, hf, ← z.f.app_inf,z.f.rk_app,z.h.rk_app]
    rfl

lemma score_limit {I : Type} {l : Filter I} {D : I → Desk t}
    {d : ∀ i, Spell (roll σ) (D i)} {r : Spell (roll σ) E}
    (h : ∀ e : PPTerm (roll σ).V Mat.one, Tendsto (fun i => rk ((d i).gen e)) l (𝓝 (rk (r.gen e)))) :
    Tendsto (fun i => score (d i)) l (𝓝 (score r)) := by
  rw [tendsto_pi_nhds]
  rintro ⟨e,c,v,u⟩
  let a := Roster.extra (Coin.issue e c v u) (σ := σ)
  let z : PPTerm (roll σ).V Mat.one := .var ((roll σ).hv a)
  have eq {D : Desk t} (d : Spell (roll σ) D) : d.gen z = D.hf (d.h a) := d.hv _
  unfold a at eq
  simp only [score,Desk.bid]
  refine Tendsto.sub (tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_) ?_
  · simp_rw [← eq]
    exact h (.inf ((e j).rename (plug u)) z)
  · have lim := h z
    simp_rw [eq,RankPP.Emb.rk_app] at lim
    exact lim.const_mul _


open Set

/-- Coherent share-out of scores. Choose a feasible score sheet so no
coordinate can improve while preserving other scores up through its level.
Use only compactness. -/
lemma lex {I : Type*} (level : I → ℕ) {K : Set (I → ℝ)} (c : IsCompact K)
    (n : K.Nonempty) :
    ∃ x ∈ K, ∀ i, ∀ y ∈ K, (∀ j, level j ≤ level i → j ≠ i → y j = x j) → y i ≤ x i := by
  let A (S : Set (I × ℝ)) := K ∩ {x | ∀ p ∈ S, x p.1 = p.2}
  have mono {S T} (h : S ⊆ T) : A T ⊆ A S :=
    fun _ hx => ⟨hx.1, fun p hp => hx.2 p (h hp)⟩
  have cmp (S) : IsCompact (A S) := by
    apply c.inter_right
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply _) continuous_const
  let Ok (S : Set (I × ℝ)) :=
    (A S).Nonempty ∧
    (∀ p ∈ S, ∀ j, level j < level p.1 → ∃ a, (j,a) ∈ S) ∧
    (∀ p ∈ S, ∀ y ∈ K, (∀ q ∈ S, level q.1 ≤ level p.1 → q.1 ≠ p.1 → y q.1 = q.2) →
      y p.1 ≤ p.2)
  have ub {C} (ho : ∀ S ∈ C, Ok S) (hc : IsChain (· ⊆ ·) C) (ne : C.Nonempty) :
      Ok (⋃₀ C) := by
    have : Nonempty C := ne.coe_sort
    have d : Directed (· ⊇ ·) (fun i : C => A i) := by
      intro i j
      rcases hc.total i.property j.property with h|h
      · exact ⟨j,mono h,le_rfl⟩
      · exact ⟨i,le_rfl,mono h⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      _ d (fun i => (ho _ i.property).1) (fun _ => cmp _) (fun _ => (cmp _).isClosed)
    refine ⟨⟨x,(mem_iInter.mp hx (Classical.ofNonempty)).1,?_⟩,?_,?_⟩
    · rintro p ⟨S,hs,hp⟩
      exact (mem_iInter.mp hx ⟨S,hs⟩).2 p hp
    · rintro p ⟨S,hs,hp⟩ j lt
      obtain ⟨a,ha⟩ := (ho _ hs).2.1 p hp j lt
      exact ⟨a,S,hs,ha⟩
    · rintro p ⟨S,hs,hp⟩ y hy e
      exact (ho _ hs).2.2 p hp y hy fun q hq => e q ⟨S,hs,hq⟩
  obtain ⟨S,_,hs,max⟩ := zorn_subset_nonempty {S | Ok S}
    (fun _ ho hc n => ⟨_,ub (fun _ h => ho h) hc n, fun _ h => subset_sUnion_of_mem h⟩)
    ∅ (by simpa [Ok,A])
  change Ok S at hs
  have full (i) : ∃ t, (i,t) ∈ S := by
    induction e : level i using Nat.strong_induction_on generalizing i with
    | h n ih =>
    by_contra absent
    obtain ⟨x,hx,mx⟩ := (cmp S).exists_isMaxOn hs.1 (continuous_apply i).continuousOn
    have ok : Ok (insert (i,x i) S) := by
      refine ⟨⟨x,hx.1,?_⟩,?_,?_⟩
      · rintro p (rfl|hp)
        · rfl
        · exact hx.2 p hp
      · rintro p (rfl|hp) j lt
        · obtain ⟨t,ht⟩ := ih _ (lt.trans_eq e) j rfl
          exact ⟨t,.inr ht⟩
        · obtain ⟨t,ht⟩ := hs.2.1 p hp j lt
          exact ⟨t,.inr ht⟩
      · rintro p (rfl|hp) y hy eq
        · apply mx
          refine ⟨hy,fun q hq => eq q (.inr hq) ?_ ?_⟩
          · exact le_of_not_gt fun gt => absent (hs.2.1 q hq i gt)
          · change q.1 ≠ i
            exact fun e => absent ⟨q.2,by rw [← e]; exact hq⟩
        · exact hs.2.2 p hp y hy fun q hq => eq q (.inr hq)
    exact absent ⟨x i, max ok (subset_insert ..) (mem_insert ..)⟩
  obtain ⟨x,hx⟩ := hs.1
  refine ⟨x,hx.1,fun i y hy eq => ?_⟩
  obtain ⟨t,ht⟩ := full i
  exact (hs.2.2 (i,t) ht y hy (fun q hq le ne =>
    (eq q.1 le ne).trans (hx.2 q hq))).trans_eq (hx.2 (i,t) ht).symm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Mint

/-!
# Greedy kiosks by Skolem score optimization
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Packet Filter
open scoped Topology
variable {L : ℝ} {f : Fixture L} {v w : Venue f}
variable {t : Terrain} {σ τ : Roster} {s : League f t} {D E : Desk t}

open League

namespace Mint

variable (p : Stop s)

abbrev book := roll p.D.roster

def Plays (q : Stop s) (d : Spell (book p) q.D) : Prop :=
  p.next q (d.pull Roster.inl)

def possible : Set (Coin p.D.roster → ℝ) :=
  {x | ∃ (q : Stop s) (d : Spell (book p) q.D), Plays p q d ∧ score d = x}

lemma possible_nonempty : (possible p).Nonempty :=
  ⟨_, p, (Spell.self p.D).duet (fun _ => ⊥), p.self, rfl⟩

variable (h : s.OnAir) (r : s.campus.Regular)

include h r

lemma gather {I : Type} (l : Ultrafilter I) {q : I → s.Stop}
    (d : ∀ i, Spell (book p) (q i).D) (g : ∀ i, Plays p (q i) (d i)) :
    ∃ w, ∃ c : Cast s w (book p), Plays p c.stop c.d ∧
      Tendsto (fun i => score (d i)) l (𝓝 (score c.d)) := by
  let x i := (q i).b.film (d i)
  have sub (i) :
      p.b.full.Record ⊆ ((x i).pull Roster.inl).Record := g i
  have fund : Roster.Funded {m | ∀ᶠ i in (l : Filter I), m ∈ (x i).Record} := by
    intro a v ε he
    match v with
    | .inl v =>
      obtain ⟨b,hb⟩ := p.b.full.funded (p.b.hot _) v ε he
      refine ⟨b,Eventually.of_forall fun i => ?_⟩
      have e := sub i hb
      rw [Film.record_pull] at e
      exact e
    | .inr (.one a) =>
      obtain ⟨c,hc⟩ := r.horiz
      refine ⟨c,Eventually.of_forall fun i => ?_⟩
      change (q i).b.apx ε c ((d i).v ((book p).hv (Roster.extra a)))
      rw [← (q i).native, Spell.hv]
      exact r.relax _ (hc _ ((d i).h (Roster.extra a))) (by simpa using he.le) le_rfl
  obtain ⟨w,c,rc⟩ := h.gather (l : Filter I) (fun i => (q i).member) x
    (fun i => (q i).b.hot _) fund
  refine ⟨_,c,?_,score_limit (fun _ => Broadcast.gen_lim h.le rc _)⟩
  change p.b.full.Record ⊆ (c.film.pull Roster.inl).Record
  rw [Film.record_pull]
  intro m hm
  refine rc (a := Roster.inl.check m) (Eventually.of_forall fun i => ?_)
  have e := sub i hm
  rw [Film.record_pull] at e
  exact e

lemma compact : IsCompact (possible p) := by
  have aux (x : Coin p.D.roster → ℝ) :
      ∃ (q : s.Stop) (d : Spell (book p) q.D), Plays p q d ∧
        (x ∈ possible p → score d = x) := by
    by_cases hx : x ∈ possible p
    · obtain ⟨q,d,g,k⟩ := hx
      exact ⟨q,d,g,fun _ => k⟩
    · obtain ⟨_,q,d,g,_⟩ := possible_nonempty p
      exact ⟨q,d,g,fun h => (hx h).elim⟩
  choose q d g k using aux
  rw [isCompact_iff_ultrafilter_le_nhds']
  intro l hl
  obtain ⟨_,c,hc,lim⟩ := gather p h r l d g
  refine ⟨_,⟨c.stop,c.d,hc,rfl⟩, tendsto_id'.mp ?_⟩
  exact lim.congr' (mem_of_superset hl k)

lemma cast_of_possible {x} (hx : x ∈ possible p) :
    ∃ w, ∃ c : Cast s w (book p), Plays p c.stop c.d ∧ score c.d = x := by
  obtain ⟨q,d,g,rfl⟩ := hx
  obtain ⟨_,c,hc,lim⟩ := gather p h r (pure ()) (fun _ => d) (fun _ => g)
  exact ⟨_, c, hc, tendsto_nhds_unique lim tendsto_const_nhds⟩

lemma greedy :
    ∃ w, ∃ c : Cast s w (book p), Plays p c.stop c.d ∧ c.stop.Greedy := by
  obtain ⟨x,hx,mx⟩ := lex Coin.level (compact p h r) (possible_nonempty p)
  obtain ⟨w,c,g,rfl⟩ := cast_of_possible p h r hx
  refine ⟨_,c,g,c.stop.greedy_fin ?_⟩
  intro n X costs hc v
  have dense : DenseRange (fun e : PPTerm (book p).V Mat.one => c.d.gen e) :=
    c.fills.v _
  refine c.stop.dense _ dense hc v h.le ?_ X
  intro e
  obtain ⟨_,e',u,eq⟩ := finite e
  let a : Coin p.D.roster := Coin.issue e' costs v u
  refine ⟨c.d.h (Roster.extra a),fun q j sub z => ?_⟩
  let d := j.pull c.d.map
  have played : Plays p q d := by
    let d₀ := c.d.pull Roster.inl
    exact Set.Subset.trans (show p.next c.stop d₀ from g) (sub.pull d₀)
  have ha : score (reset d a z) ∈ possible p :=
    ⟨q, reset d a z, played, rfl⟩
  have lb := mx a _ ha (fun b le ne =>
    (reset_score d le ne z).trans (next_score h.le sub _ _))
  have inp := reset_input d (show (Coin.issue e' costs v u).level ≤ a.level from le_rfl) z
  rw [score,score,reset_eq] at lb
  simp_rw [inp,eq] at lb
  change q.D.bid (fun i => (j.pull c.d.map).gen (e i)) costs v z ≤ _ at lb
  have xin : (fun i => j.v (c.d.gen (e i))) = fun i => (j.pull c.d.map).gen (e i) :=
    funext fun i => next_gen h.le sub c.d _
  rw [← xin] at lb
  exact lb

end Mint

lemma League.OnAir.hasGreedy (h : s.OnAir) (r : s.campus.Regular) : s.HasGreedy := by
  intro K
  obtain ⟨v,m,b,firm,n⟩ := Broadcast.exists_firm K
  let p : s.Stop := ⟨K,v,b,m,firm,n⟩
  obtain ⟨_,c,hc,g⟩ := Mint.greedy p h r
  obtain ⟨j,_,save⟩ := cast_decode h.le K (b.plays_native n) c Roster.inl hc
  exact ⟨c.stop,j,save,g⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
