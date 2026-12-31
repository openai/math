module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon.Burn
public import OAI.NumberTheory.Langlands.Probe.Koszul
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Packet
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Partial atlases: samples and multiplication
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

open Supply Filter
open scoped Ac Topology

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {e : Edict M D ι} {n : ℕ}

open Probe

variable {σ : Type} {d : σ → ℕ}

/-- A raw packet family and its proposed monomial actions. -/
structure Sample (M : Machine I) (D : Type) (d : σ → ℕ) where
  obj : (σ → ℚ) → Sheet M.N D
  map {x y} : Monom d x y → MX M (obj x).box (obj y).box

/-- The Koszul board. -/
@[instance_reducible]
def Sample.ks (S : Sample M D d) (x : σ → ℚ) (a : σ) {t : ℚ} (ht : 0 ≤ t) :
    Board M D (d a + 1) where
  obj s := S.obj (Koszul.level d x a t s)
  map le := S.map (Koszul.edge d x a ht le)

/-- Well-formed, supported on specific regions and axes, with
a vanishing certificate in each active axis. -/
structure Lit (e : Edict M D ι) (S : Sample M D d)
    (A : Set σ) (W : I → Tokens) (r : Region M) : Prop where
  ok (x) : e.program.ok (S.obj x)
  foot (x) : ∀ᶠ i in e.st.U.f, (S.obj x).box.use i ⊆ W i
  one (x) : rank M e.st.U (S.obj x).box = 1
  go {x y} (m : Monom d x y) : e.program.Go false (S.obj x) (S.obj y) (S.map m)
  uses {x y} (m : Monom d x y) : (S.map m).Uses e.st.U r
  id (x) : (S.map (.id d x)).Same e.st.U (.id _ _)
  seq {x y z} (m : Monom d x y) (n : Monom d y z) :
    (S.map (m.comp n)).Same e.st.U ((S.map m).seq (S.map n))
  burn (x a) {t : ℚ} (ht : 0 < t) : a ∈ A → Burn e (S.ks x a ht.le)
  idle (x a) {t : ℚ} (ht : 0 < t) : a ∉ A → Idle e (S.ks x a ht.le)

@[instance_reducible]
def Sample.const (p : Sheet M.N D) : Sample M D d :=
  ⟨fun _ => p, fun _ => .id _ _⟩

@[instance_reducible]
def Sample.mul (S T : Sample M D d) : Sample M D d where
  obj x := S.obj x * T.obj x
  map m := pair (S.map m) (T.map m)

variable {S T : Sample M D d} {A B : Set σ} {W Z : I → Tokens} {r s : Region M}

namespace Lit

theorem runs (h : Lit e S A W r) (x a) {t : ℚ} (ht : 0 ≤ t) :
    e.program.Runs (S.ks x a ht) where
  ok _ := h.ok _
  go _ := h.go _
  comm := {
    id v := by
      change (S.map (Koszul.edge d x a ht _)).Same _ _
      rw [Subsingleton.elim (Koszul.edge d x a ht (le_refl v)) (.id ..)]
      exact h.id _
    seq le le' := by
      have q := h.seq (Koszul.edge d x a ht le) (Koszul.edge d x a ht le')
      rw [Koszul.edge_comp] at q
      exact q.symm
  }

theorem const {p} (ok : e.program.ok p) (one : rank M e.st.U p.box = 1) :
    Lit e (Sample.const (d := d) p) ∅ p.box.use (fun _ => ⊥) where
  ok _ := ok
  foot _ := Eventually.of_forall fun _ => Finset.Subset.refl _
  one _ := one
  go _ := .id p
  uses _ := MX.uses_id
  id _ := MX.Same.refl (.id _ _)
  seq _ _ := by
    change (MX.id _ _).Same _ ((MX.id _ _).seq (.id _ _))
    rw [MX.id_seq]
  burn := fun _ _ _ _ h => False.elim h
  idle := fun _ _ _ _ _ => .stop p (fun _ => .id _ _) (fun _ => .refl _)

omit [AddCommGroup D] in
private lemma law
    {p q z p' q' z' : Batch M.N} {f : MX M p q} {g : MX M q z}
    {f' : MX M p' q'} {g' : MX M q' z'} {U : UFrame I}
    (h : g.Uses U r) (k : f'.Uses U s) (d : ∀ᶠ i in U.f, Disjoint (r i) (s i)) :
    (pair (f.seq g) (f'.seq g')).Same U ((pair f f').seq (pair g g')) := by
  unfold pair
  rw [MX.wr_seq, MX.wl_seq, MX.assoc, MX.assoc]
  apply (MX.Same.refl _).seq
  rw [← MX.assoc, ← MX.assoc]
  exact (h.interchange k d).seq (.refl _)

theorem mul (b : e.Basic) (h : Lit e S A W r) (k : Lit e T B Z s)
    (d : Disjoint A B) (apart : ∀ᶠ i in e.st.U.f, Disjoint (W i) (Z i))
    (zones : ∀ᶠ i in e.st.U.f, Disjoint (r i) (s i)) :
    Lit e (S.mul T) (A ∪ B) (fun i => W i ∪ Z i) (fun i => r i ⊔ s i) := by
  have fr (x y) : Fresh e.st.U (S.obj x).box (T.obj y).box := by
    filter_upwards [apart, h.foot x, k.foot y] with i a w z using a.mono w z
  have flip (x y) := ok_mul (k.ok y) (h.ok x) (fresh_symm (fr x y))
  exact {
    ok x := ok_mul (h.ok x) (k.ok x) (fr x x)
    foot x := by
      have u := (parcel (h.ok x)).clean.use_mul (parcel (k.ok x)).clean
      filter_upwards [u, h.foot x, k.foot x] with i a w z using
        a.trans (Finset.union_subset_union w z)
    one x := (rank_mul (h.ok x) (k.ok x)).trans (by rw [h.one, k.one, mul_one])
    go := fun {x y} m =>
      .seq (ok_mul (h.ok y) (k.ok x) (fr y x))
        (Loom.wr b.good (h.go m) (h.ok x) (h.ok y) (k.ok x) (flip x x) (flip y x))
        ((k.go m).wl (k.ok x) (k.ok y) (h.ok y))
    uses m := MX.Uses.seq
      (((h.uses m).wr _).mono (Eventually.of_forall fun _ => le_sup_left))
      (((k.uses m).wl _).mono (Eventually.of_forall fun _ => le_sup_right))
    id x := by
      have q := pair_same (h.id x) (k.id x)
      rwa [pair_id] at q
    seq m n := (pair_same (h.seq m n) (k.seq m n)).trans
      (law (h.uses n) (k.uses m) zones)
    burn := by
      intro x a t ht ha
      have xr := h.runs x a ht.le
      have yr := k.runs x a ht.le
      rcases ha with l|r
      · exact burn_join_left b (h.burn x a ht l) (k.idle x a ht
          (Set.disjoint_left.mp d l)) xr yr (fun _ => fr _ _)
      · exact burn_join_right (h.idle x a ht (Set.disjoint_left.mp d.symm r))
          (k.burn x a ht r) xr yr (fun _ => fr _ _)
    idle := fun x a _ ht ha => (h.idle x a ht (fun m => ha (.inl m))).join
      (k.idle x a ht (fun m => ha (.inr m)))
  }

end Lit

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon
