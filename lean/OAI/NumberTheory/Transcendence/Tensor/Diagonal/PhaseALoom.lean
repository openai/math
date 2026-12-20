module
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Flavor

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.MesoSpec
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SocketCharge
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bound

/-!
# From map sums to a multiset format

We use an intermediate between the host evaluated by compressed slabs
and the phase-A sparse soup to which we'll reduce it. It keeps the
structure of the maps but is still evaluated entirely on multisets. It
will let us handle all of the mechanics around mesoscopic separators
and certifying them independently of the host.

* A loom specifies a sum over multisets of vertex labels which *can be*
  woven into a map passing radius-one checks. There are some additional
  additive constraints: in particular some of the vertices are marked
  to represent inputs and all inputs must be represented once.
* Regularity condition: each valid multiset can in fact be woven uniquely,
  all vertex labels distinct and a minor sparsity bound holds on the map.
* Then we can add partition certificates (labeling each vertex also with
  peer environment), and re-express in soup format. This file handles
  semantics, using essential uniqueness to preserve the sum exactly.
  We also deduce sparsity; complexity is handled separately.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]

open Classical

abbrev Scale.loomCap (s : Scale) := s.N * s.B (peak + 10^20)

structure Loom (s : Scale) where
  /-- Vertex label alphabet. -/
  R : Type
  [finite : Finite R]
  test : Env R → Prop
  mark : R → Bool
  label : R → s.pid × Bool
  /-- Charge dimensions (a small type). -/
  D : Type
  [finiteD : Finite D]
  charge : R → D → ℤ
  exp : R → ℤ
  weight : R → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1

namespace Loom

attribute [instance] finite finiteD

variable {s : Scale} (L : Loom s) {V : Type}

def Woven (G : Map V) (f : V → L.R) : Prop :=
  ∀ v, L.test (G.env f v)

def Weavable (m : Multiset L.R) : Prop :=
  ∃ (V : Type) (_ : Finite V) (f : V → L.R) (G : Map V),
    Multiset.tab f = m ∧ L.Woven G f

def Inputs (x : s.Input) (m : Multiset L.R) : Prop :=
  ((m.filter fun r => L.mark r).map L.label) = Multiset.tab fun p => (p, x p)

structure Checks (x : s.Input) (m : Multiset L.R) : Prop where
  inputs : L.Inputs x m
  charges : ∀ d, (m.map L.charge).sum d ≤ 0
  size : m.card ≤ s.loomCap
  lo : -(s.D : ℤ) ≤ (m.map L.exp).sum
  hi : (m.map L.exp).sum ≤ 0

structure Valid (x : s.Input) (m : Multiset L.R) : Prop extends L.Checks x m where
  weavable : L.Weavable m

abbrev Config (x : s.Input) := {m // L.Valid x m}

instance (x : s.Input) : Finite (L.Config x) :=
  Multiset.finite_of_cardBound s.loomCap (fun _ h => h.size)

def term (m : Multiset L.R) : ℝ :=
  cash (m.map L.exp).sum * (m.map L.weight).prod

def val (x : s.Input) : ℝ := ∑ᶠ m : L.Config x, L.term m.val

structure Neat (G : Map V) (f : V → L.R) : Prop where
  woven : L.Woven G f
  inj : Function.Injective f
  unique : ∀ H, L.Woven H f → H = G
  preconn : G.Preconn
  sparse : G.Sparse (s.N * s.L)

def Regular : Prop :=
  ∀ x m, L.Valid x m →
    ∃ (V : Type) (_ : Finite V) (f : V → L.R) (G : Map V),
      Multiset.tab f = m ∧ L.Neat G f

/-! ## The corresponding soup

This soup is parameterized by the specific separator scheme and
the encoding of vertex labels as bounded names. -/

structure CutParams where
  sep : MesoScheme s
  name : L.R ↪ Fin s.mesoNames

namespace CutParams

variable {L} (P : CutParams L)

abbrev Alphabet := P.sep.alphabet

abbrev Color := L.R × P.Alphabet

def good (e : Env P.Color) : Prop :=
  L.test (e.map Prod.fst) ∧
    P.sep.test (e.map fun a => (P.name a.1, a.2))

abbrev Row := {e : Env P.Color // P.good e}

def base (r : P.Row) : L.R := r.val.self.1

def key (r : P.Row) : Fin s.mesoNames :=
  P.sep.key r.val.self.2

def sock (r : P.Row) := r.val.sock

end CutParams
abbrev Receipt (s : Scale) := Bool × (s.pid × Bool)

/-- One charge in each direction to enforce equality. -/
def ticket (j : ℤ) (a : s.pid × Bool) : Receipt s → ℤ :=
  postAt (true,a) j + postAt (false,a) (-j)

def money (r : L.R) : Receipt s → ℤ :=
  ticket (if L.mark r then 1 else 0) (L.label r)

namespace CutParams

variable {L} (P : CutParams L)

abbrev soup : Soup s where
  Row := P.Row
  Coord := Receipt s ⊕ (L.D ⊕ Socket (Dart P.Color))
  Key := Fin s.mesoNames
  charge r := Sum.elim (L.money (P.base r)) (Sum.elim (L.charge (P.base r)) (socketCharge P.sock r))
  extCharge p b := Sum.elim (ticket (-1) (p,b)) 0
  threshold _ := false
  exp := L.exp ∘ P.base
  weight := L.weight ∘ P.base
  weight_bound _ := L.weight_bound _
  cap := s.loomCap
  key := P.key

end CutParams

/-! ## Charges -/

theorem sum_money (m : Multiset L.R) :
    (m.map L.money).sum = ((((m.filter fun r => L.mark r).map L.label).map (ticket 1)).sum) := by
  rw [Multiset.map_map, sum_filter_post]
  congr 2
  funext r
  simp only [money, Function.comp_apply]
  split
  · rfl
  · simp [ticket]

theorem sum_ticket (m : Multiset (s.pid × Bool)) (j : ℤ) (b : Bool) (a : s.pid × Bool) :
    (m.map (ticket j)).sum (b,a) = (m.count a : ℤ) * (if b then j else -j) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, Multiset.count_cons,
      Nat.cast_add, add_mul]
    cases b <;> by_cases e : a = t <;> simp [ticket, postAt, e, add_comm]

theorem money_le_iff (x : s.Input) (m : Multiset L.R) :
    (∀ r, (m.map L.money).sum r + ∑ p, ticket (-1) (p,x p) r ≤ 0) ↔ L.Inputs x m := by
  have ext (r : Receipt s) :
      ∑ p, ticket (-1) (p,x p) r =
        ((Multiset.tab fun p => (p,x p)).map (ticket (-1))).sum r := by
    rw [Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  simp only [sum_money, ext, Receipt, Prod.forall, sum_ticket, Inputs]
  constructor
  · intro h
    exact Multiset.ext.mpr fun a => by
      have h₁ := h true a.1 a.2
      have h₂ := h false a.1 a.2
      simp at h₁ h₂
      omega
  · rintro h (_|_) a <;> rw [h] <;> simp

namespace CutParams

variable {L} (P : CutParams L)

theorem soup_charges (m : Multiset P.Row) :
    P.soup.charges m =
      Sum.elim ((m.map P.base).map L.money).sum
        (Sum.elim ((m.map P.base).map L.charge).sum (m.map (socketCharge P.sock)).sum) := by
  rw [Soup.charges, Multiset.map_map, Multiset.map_map]
  induction m using Multiset.induction_on with
  | empty => funext c; rcases c with _ | _ | _ <;> rfl
  | cons r m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    funext c; rcases c with _ | _ | _ <;> rfl

theorem soup_exponent (m : Multiset P.Row) :
    P.soup.exponent m = ((m.map P.base).map L.exp).sum := by
  rw [Multiset.map_map]
  rfl

theorem soup_term (m : Multiset P.Row) :
    P.soup.term m = L.term (m.map P.base) := by
  rw [term, Multiset.map_map, Multiset.map_map]
  rfl

theorem soup_valid_iff (x : s.Input) (m : Multiset P.Row) :
    P.soup.Valid x m ↔ L.Checks x (m.map P.base) ∧ Bal P.sock m := by
  have c :
      (∀ a, P.soup.charges m a + ∑ p, P.soup.extCharge p (x p) a ≤
        (P.soup.threshold a).toNat) ↔
      L.Inputs x (m.map P.base) ∧
        (∀ d, ((m.map P.base).map L.charge).sum d ≤ 0) ∧ Bal P.sock m := by
    rw [P.soup_charges]
    simp only [soup, Sum.forall, Sum.elim_inl, Sum.elim_inr, Bool.toNat_false,
      Nat.cast_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero, money_le_iff,
      socketCharge_le_iff]
  constructor
  · rintro ⟨size, lo, hi, charge⟩
    rw [P.soup_exponent] at lo hi
    obtain ⟨i,u,b⟩ := c.mp charge
    exact ⟨⟨i, u, by rw [Multiset.card_map]; exact size, lo, hi⟩, b⟩
  · rintro ⟨⟨i,u,size,lo,hi⟩,b⟩
    rw [Multiset.card_map] at size
    rw [← P.soup_exponent] at lo hi
    exact ⟨size, lo, hi, c.mpr ⟨i,u,b⟩⟩

/-! ## Correspondence of configurations -/

def label (r : P.Row) : P.Alphabet := r.val.self.2

def Certified (G : Map V) (f : V → L.R) (c : V → P.Alphabet) : Prop :=
  ∀ v, P.sep.test (G.env (fun u => (P.name (f u), c u)) v)

variable {P} {r : V → P.Row} {G : Map V} {f : V → L.R}

theorem of_match (hg : G.Match (onPorts P.sock r))
    (hf : ∀ v, P.base (r v) = f v) :
    (∀ v, (r v).val = G.env (fun u => (f u, P.label (r u))) v) ∧
      L.Woven G f ∧ P.Certified G f (P.label ∘ r) := by
  have he (v : V) : (r v).val = G.env (fun u => (f u, P.label (r u))) v := by
    simpa only [← hf] using! (Map.match_env (e := fun u => (r u).val)).mp hg v
  have hb (v : V) : P.good (G.env (fun u => (f u, P.label (r u))) v) := by
    rw [← he]
    exact (r v).property
  exact ⟨he, fun v => (hb v).1, fun v => (hb v).2⟩

variable {x : s.Input}

theorem flatten_valid {m : Multiset P.Row} (h : P.soup.Valid x m) :
    L.Valid x (m.map P.base) := by
  obtain ⟨W,_,g,rfl⟩ := Multiset.exists_tab m
  obtain ⟨checks,bal⟩ := (P.soup_valid_iff ..).mp h
  obtain ⟨H,hH⟩ := bal_tab.mp bal
  exact ⟨checks, W, _, _, H, (Multiset.map_tab ..).symm, (of_match hH (fun _ => rfl)).2.1⟩

def flatten (P : CutParams L) (m : P.soup.Config x) : L.Config x :=
  ⟨m.val.map P.base, flatten_valid m.property⟩

theorem lift_neat (P : CutParams L) [Finite V]
    (h : L.Neat G f) (hchecks : L.Checks x (Multiset.tab f)) :
    ∃ r : V → P.Row,
      ((Multiset.tab r).map P.base = Multiset.tab f) ∧
      P.soup.Valid x (Multiset.tab r) ∧ G.Match (onPorts P.sock r) ∧
      Cut G (P.name ∘ f) (P.key ∘ r) s.mesoShrink s.mesoSize ∧
      ∀ m, P.soup.Valid x m → m.map P.base = Multiset.tab f → m = Multiset.tab r := by
  have hn : Function.Injective (P.name ∘ f) := P.name.injective.comp h.inj
  obtain ⟨c,hc,huniq⟩ := P.sep.valid G _ hn
  let r (v : V) : P.Row :=
    ⟨G.env (fun u => (f u, c u)) v, h.woven v, hc v⟩
  have hr : G.Match (onPorts P.sock r) := Map.match_env_of G (fun u => (f u, c u))
  have hb : (Multiset.tab r).map P.base = Multiset.tab f := Multiset.map_tab ..
  refine ⟨r, hb, ?_, hr, P.sep.cut G _ hn c hc, ?_⟩
  · rw [P.soup_valid_iff, hb]
    exact ⟨hchecks, bal_tab.mpr ⟨G, hr⟩⟩
  intro m hm hm'
  obtain ⟨g,rfl,hg⟩ := Multiset.exists_tab_of_map_eq hm'
  obtain ⟨H,hH⟩ := bal_tab.mp ((P.soup_valid_iff ..).mp hm).2
  obtain ⟨he, hw, hc'⟩ := of_match hH hg
  have := h.unique H hw
  subst H
  have hgc (v : V) : P.label (g v) = c v := congrFun (huniq _ hc') v
  congr 1
  funext v
  exact Subtype.ext (by simp only [he, hgc]; rfl)

variable (P)

theorem bijective_flatten (hL : L.Regular) (x : s.Input) :
    Function.Bijective (P.flatten (x := x)) := by
  rw [Function.bijective_iff_existsUnique]
  rintro ⟨m,hm⟩
  obtain ⟨W,_,g,H,rfl,h⟩ := hL _ _ hm
  obtain ⟨r,hb,hv,_,_,hu⟩ := P.lift_neat h hm.toChecks
  exact ⟨⟨_,hv⟩, Subtype.ext hb, fun m' hm' =>
    Subtype.ext (hu _ m'.property (congrArg Subtype.val hm'))⟩

theorem soup_val (hL : L.Regular) (x : s.Input) :
    P.soup.val x = L.val x := by
  simp only [Soup.val, val, P.soup_term]
  exact finsum_comp_equiv (Equiv.ofBijective _ (P.bijective_flatten hL x))
    (f := fun m => L.term m.val)

end CutParams

/-! ## Sparsity -/

theorem sum_key_load_le {Y K C : Type} [Finite C] [Fintype K] (m : Multiset Y)
    (key : Y → K) (q : Y → C → ℤ) :
    (∑ k, load (((m.filter fun y => key y = k).map q).sum)) ≤ (m.map (load ∘ q)).sum := by
  refine (Finset.sum_le_sum (fun k _ => load_multiset_sum_le ..)).trans ?_
  simp_rw [sum_filter_post]
  rw [← Multiset.sum_map_sum]
  simp

theorem money_sparse {x : s.Input} {m : Multiset L.R} (hm : L.Inputs x m) :
    (m.map (load ∘ L.money)).sum ≤ s.N * 2 := by
  calc
    _ ≤ (m.map (fun r => if L.mark r then 2 else 0)).sum := by
      apply Multiset.sum_map_le_sum_map
      intro r _
      rw [Function.comp_apply, money]
      split
      · exact (load_add_le ..).trans (Nat.add_le_add (load_postAt_le ..) (load_postAt_le ..))
      · simp [ticket, load_zero]
    _ = (m.filter fun r => L.mark r).card * 2 := by
      rw [← sum_filter_post]
      simp
    _ = _ := by
      rw [← Multiset.card_map L.label, hm, Multiset.card_tab]
      simp [Scale.pid, Scale.N]

namespace CutParams

variable {L} (P : CutParams L) [Finite V] {x : s.Input}

theorem sparsity_le {G : Map V} {r : V → P.Row}
    (hg : G.Match (onPorts P.sock r)) (hconn : G.Preconn)
    (hv : P.soup.Valid x (Multiset.tab r)) :
    P.soup.sparsity (Multiset.tab r) ≤
      (G.cross (P.key ∘ r) + 1) * (1 + Nat.card L.D) +
        (s.N * 2 + G.cross (P.key ∘ r) * 2) := by
  let m := Multiset.tab r
  let g := P.soup.group m
  let q := P.key ∘ r
  let money k := load (((g k).map (L.money ∘ P.base)).sum)
  let socket k := load (((g k).map (socketCharge P.sock)).sum)
  let active (k : P.soup.Key) := if k ∈ Set.range q then 1 + Nat.card L.D else 0
  have hmoney : ∑ k, money k ≤ s.N * 2 := by
    have h := L.money_sparse (flatten_valid hv).inputs
    rw [Multiset.map_map] at h
    exact (sum_key_load_le m P.key (L.money ∘ P.base)).trans h
  have hsocket : ∑ k, socket k ≤ _ := socketCharge_sparse P.key hg
  have hactive : ∑ k, active k ≤ (G.cross q + 1) * (1 + Nat.card L.D) := by
    calc
      _ = Nat.card (Set.range q) * (1 + Nat.card L.D) := by
        unfold active
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        congr 1
        change _ = Nat.card {k // k ∈ Set.range q}
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      _ ≤ _ := Nat.mul_le_mul_right _ (G.card_range_le_cross_add_one hconn _)
  refine le_trans ?_ (Nat.add_le_add hactive (Nat.add_le_add hmoney hsocket))
  rw [Soup.sparsity, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun k _ => ?_)
  change @ite _ (g k = 0) ?_ 0 1 + load (P.soup.charges (g k)) ≤ _
  split
  next h =>
    rw [h]
    simp [Soup.charges, load_zero]
  next h =>
    obtain ⟨z,hz⟩ := Multiset.exists_mem_of_ne_zero h
    unfold g Soup.group at hz
    simp only [Multiset.mem_filter] at hz
    obtain ⟨hz,hk⟩ := hz
    obtain ⟨v,rfl⟩ := Multiset.mem_tab.mp hz
    have he : active k = 1 + Nat.card L.D := ite_eq_left ⟨v,hk⟩
    rw [he, P.soup_charges, load_sum_elim, load_sum_elim, Multiset.map_map]
    change 1 + (money k + (?_ + socket k)) ≤ _
    calc
      _ ≤ 1 + (money k + (Nat.card L.D + socket k)) :=
        Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (Nat.add_le_add (load_le_card _) le_rfl))
      _ = _ := by ac_rfl

set_option exponentiation.threshold 6000

theorem sparse_result (hL : L.Regular) (hd : Nat.card L.D ≤ s.B 1)
    {m : Multiset P.Row} (hv : P.soup.Valid x m) :
    P.soup.sparsity m ≤ s.N * s.B (peak-gap) ∧
    ∀ k, (P.soup.group m k).card ≤ s.mesoSize := by
  have raw := flatten_valid hv
  obtain ⟨W, _, f, G, he, h⟩ := hL _ _ raw
  rw [← he] at raw
  obtain ⟨r, _, _, hg, cut, hu⟩ := P.lift_neat h raw.toChecks
  have := hu m hv he.symm
  subst m
  constructor
  · have hsize : Nat.card W ≤ s.loomCap := (Multiset.card_tab f ▸ raw.size)
    have hc : G.cross (P.key ∘ r) ≤ s.N * s.B (peak - 3*gap/2) := by
      apply (Nat.mul_le_mul_left_iff (show 0 < s.mesoShrink from s.B_pos _)).mp
      refine (cut.bound _ h.sparse).trans ?_
      diag_bound s [hsize]
    refine (P.sparsity_le hg h.preconn hv).trans ?_
    diag_bound s [hc, hd]
  · intro k
    simp only [Soup.group, Multiset.filter_tab, Multiset.card_tab]
    exact cut.small k

theorem smallA (hL : L.Regular) (hd : Nat.card L.D ≤ s.B 1) : P.soup.SmallA where
  cap := le_rfl
  sparse _ _ h := (P.sparse_result hL hd h).1
  group _ _ h := (P.sparse_result hL hd h).2

end CutParams
end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
