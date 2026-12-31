module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon.Sample
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon.Blade
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon.Reach

/-!
# Weaving unary samples

Part of the grid construction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

open Supply Filter
open scoped Ac Topology

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {e : Edict M D ι} {n : ℕ}

open Probe

variable {σ : Type} {d : σ → ℕ}

open Cube

/-- Convoy consequence (from `PIT.Candidate` at assembly). -/
def Ember (e : Edict M D ι) : Prop :=
  ∀ {n} {c : Convoy M D n}, e.loom.Candidate c →
    e.program.Runs c.board ∧ e.program.Tile c.board

namespace Blade

variable {k : σ} (b : Blade e (d k))

@[instance_reducible]
def sample : Sample M D d where
  obj x := b.sheet (x k)
  map {x y} m := b.g.path (x k) (y k) (m.pow k)

private lemma step {x y : σ → ℚ} (m : Monom d x y) (k) :
    x k + ∑ j, m.pow k j = y k := by
  rw [m.degree, add_comm, sub_add_cancel]

private lemma idle_aux (t : ℚ) (u : Vtx n → ℚ) (hu : u = fun _ => t)
    (v : ∀ {s r : Vtx n}, s ≤ r → Fin (d k+1) → ℚ)
    (hv : ∀ {s r} (h : s ≤ r), v h = 0) :
    Idle e ⟨fun s => b.sheet (u s), fun {s r} h => b.g.path (u s) (u r) (v h)⟩ := by
  subst u
  refine .stop (b.sheet t) (fun h => b.g.path t t (v h)) ?_
  intro s r h
  rw [hv]
  exact b.path_zero t

private lemma idle (x a) (ha : k ≠ a) {h : ℚ} (hh : 0 ≤ h) :
    Idle e (b.sample.ks x a hh) :=
  b.idle_aux (x k) (fun s => Koszul.level d x a h s k)
    (funext fun _ => by simp [Koszul.level, axis_away ha])
    (fun le => (Koszul.edge d x a hh le).pow k)
    (fun le => Koszul.edge_pow_away d x a hh le ha)

private lemma burn (a : e.Basic) (z : Ember e) (x) {h : ℚ} (hh : 0 < h) :
    Burn e (b.sample.ks x k hh.le) := by
  let t := x k
  let u (s) := Koszul.level d x k h s k
  have cand := z (b.candidate t hh a)
  have hu (s) : t + ∑ j, sprout h s j = u s := by
    simp only [t, u, Koszul.level, Pi.add_apply, axis_here]
    rfl
  choose f hf using fun s => b.reaches hh.le (hu s)
  refine .via cand.1 (.tile cand.2) (fun s => (f s).push)
    (fun s => (f s).trim a (b.ok (u s)) (b.tends t h s) (b.weight_one _)) ?_
  intro s r le
  change MX.Same _ _ ((f s).push.seq
    (b.g.path (u s) (u r) ((Koszul.edge d x k hh.le le).pow k)))
  rw [Koszul.edge_pow_here]
  exact b.natural (hf s) (hf r) le

theorem lit (a : e.Basic) (z : Ember e) :
    Lit e b.sample {k} b.g.whole b.r where
  ok _ := b.ok _
  foot _ := Eventually.of_forall (b.footprint _)
  one _ := b.rank_one _
  go m := b.go a (m.nonneg k) (step m k)
  uses _ := b.uses ..
  id _ := b.path_zero _
  seq m n := b.path_seq (m.nonneg k) (n.nonneg k) (step m k) (step n k)
  burn := by
    intro x j h hh hj
    obtain rfl : k = j := (Set.mem_singleton_iff.mp hj).symm
    exact b.burn a z x hh
  idle := by
    intro x j h hh hj
    exact b.idle x j (by simpa [ne_comm] using hj) _

end Blade

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

open Supply Filter
open scoped Ac Topology

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {e : Edict M D ι} {n : ℕ}

open Probe

variable {σ : Type} {d : σ → ℕ}

variable (A : Atlas M d) (o : Entry I D) (θ : σ → ℚ →+ Entry I D)
  (r : σ → Region M)

def weftTag (x : σ → ℚ) (l : List σ) :=
  l.foldr (fun k t => t + θ k (x k)) o

@[instance_reducible]
def weft (l : List σ) : Sample M D d where
  obj x := ⟨A.boxList l x, weftTag o θ x l⟩
  map m := A.crossList m l

def used (l : List σ) (i : I) :=
  l.foldr (fun k W => W ∪ (A.axis k).whole i) (A.origin.use i)

def zone (l : List σ) (i : I) :=
  l.foldr (fun k Z => Z ⊔ r k i) ⊥

variable {A o θ r} (lic : A.Licit e o θ r)
include lic

@[instance_reducible]
def blade (k : σ) : Blade e (d k) :=
  ⟨A.axis k, θ k, r k, lic.axis k, lic.fee k⟩

omit lic in
lemma empty_eq :
    weft A o θ [] = Sample.const ⟨A.origin, o⟩ := by rfl

lemma cons_eq (k : σ) (l : List σ) :
    weft A o θ (k :: l) = (weft A o θ l).mul (blade lic k).sample := by rfl

private lemma apart (k : σ) (l : List σ) (hk : k ∉ l) :
    (∀ᶠ i in e.st.U.f, Disjoint (used A l i) ((A.axis k).whole i)) ∧
    (∀ᶠ i in e.st.U.f, Disjoint (zone r l i) (r k i)) := by
  induction l with
  | nil => exact ⟨lic.fresh k, Eventually.of_forall fun _ => disjoint_bot_left⟩
  | cons j l ih =>
    simp only [List.mem_cons, not_or] at hk
    obtain ⟨w,z⟩ := ih hk.2
    constructor
    · filter_upwards [w, lic.disj (Ne.symm hk.1)] with i d d'
      exact Finset.disjoint_union_left.mpr ⟨d,d'⟩
    · filter_upwards [z, lic.regions (Ne.symm hk.1)] with i d d'
      exact disjoint_sup_left.mpr ⟨d,d'⟩

private lemma weft_lit (b : e.Basic) (z : Ember e) (l : List σ) (h : l.Nodup) :
    Lit e (weft A o θ l) {x | x ∈ l} (used A l) (zone r l) := by
  induction l with
  | nil =>
    rw [empty_eq, show {x : σ | x ∈ ([] : List σ)} = ∅ by ext; simp]
    exact .const ⟨lic.origin,trivial⟩ lic.rank
  | cons k l ih =>
    obtain ⟨hk,hl⟩ := List.nodup_cons.mp h
    obtain ⟨w,r⟩ := apart lic k l hk
    rw [cons_eq lic, show {x | x ∈ k :: l} = {x | x ∈ l} ∪ {k} by ext; simp]
    exact (ih hl).mul b ((blade lic k).lit b z) (by simpa) w r

omit lic

variable [Finite σ]

private lemma tallies (o : Entry I D) (x : σ → ℚ) :
    weftTag o θ x (Atlas.order σ) = Atlas.tag o θ x := by
  classical
  have aux (l : List σ) (h : l.Nodup) :
      weftTag o θ x l = o + ∑ k ∈ l.toFinset, θ k (x k) := by
    induction l with
    | nil => simp [weftTag]
    | cons k l ih =>
      obtain ⟨hk,hl⟩ := List.nodup_cons.mp h
      rw [List.toFinset_cons, Finset.sum_insert (by simpa)]
      change weftTag o θ x l + _ = _
      rw [ih hl, add_assoc, add_comm _ (θ k (x k))]
  let := Fintype.ofFinite σ
  simpa [Atlas.order, Atlas.tag] using aux _ Finset.univ.nodup_toList

variable (A o θ)

@[instance_reducible]
def cloth : Sample M D d where
  obj := A.sheet o θ
  map m := A.cross m

lemma cloth_eq : weft A o θ (Atlas.order σ) = cloth A o θ := by
  exact congrArg (fun f : (σ → ℚ) → Entry I D =>
    Sample.mk (fun x => ⟨A.box x, f x⟩) (fun m => A.cross m)) (funext (tallies o))

variable {A o θ}

include lic in
lemma cloth_lit (b : e.Basic) (z : Ember e) :
    Lit e (cloth A o θ) Set.univ (used A (Atlas.order σ)) (zone r (Atlas.order σ)) := by
  rw [← cloth_eq, ← show {x | x ∈ Atlas.order σ} = Set.univ by simp [Atlas.order]]
  exact weft_lit lic b z _ (by unfold Atlas.order; exact Finset.nodup_toList _)

lemma used_sub (A : Atlas M d) (l : List σ) (i : I) :
    used A l i ⊆ A.whole i := by
  let := Fintype.ofFinite σ
  induction l with
  | nil => exact Finset.subset_union_left
  | cons k l ih =>
    exact Finset.union_subset ih
      ((Finset.subset_biUnion_of_mem (fun a => (A.axis a).whole i)
        (Finset.mem_univ k)).trans Finset.subset_union_right)

omit [Finite σ] in
lemma zone_sub {U : UFrame I} {s : Region M}
    (h : ∀ a, ∀ᶠ i in U.f, r a i ≤ s i) (l : List σ) :
    ∀ᶠ i in U.f, zone r l i ≤ s i := by
  induction l with
  | nil => exact Eventually.of_forall fun _ => bot_le
  | cons k _ ih => filter_upwards [ih, h k] with i p q using sup_le p q

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon
